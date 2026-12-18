#!/usr/bin/env python3
"""Replay the proof sources for Zenodo v4 in a new, empty output directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from datetime import datetime, timezone
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time
import sys
sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent
SRC = ROOT / 'src'
AUDIT = ROOT / 'audit'
FORBIDDEN = re.compile(
    r'\b(sorry|admit|sorryAx|axiom|constant|unsafe|implemented_by|extern|partial|'
    r'native_decide|run_tac|run_cmd|opaque|builtin_initialize|initialize)\b')
LEAN = '797c613eb9b6d4ec95db23e3e00af9ac6657f24b'


def sha(p):
    h = hashlib.sha256()
    with p.open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            h.update(block)
    return h.hexdigest()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def check_sources():
    manifest = ROOT / 'SOURCE.sha256'
    names = set()
    for entry in manifest.read_text().splitlines():
        digest, rel = entry.split('  ', 1)
        path = ROOT / rel
        require(path.is_file() and ROOT in path.resolve().parents, rel)
        require(rel not in names and sha(path) == digest, 'source mismatch ' + rel)
        names.add(rel)
    modules = {f.stem: f for f in sorted(SRC.glob('*.lean'))}
    require({str(f.relative_to(ROOT)) for f in modules.values()} ==
            {p for p in names if p.startswith('src/')}, 'source set mismatch')
    require(len(modules) == len({m.lower() for m in modules}), 'case collision')
    grouped = json.loads((AUDIT/'groups.json').read_text())
    grouped_names = [m for group in grouped.values() for m in group]
    require(sorted(grouped_names) == sorted(modules), 'module group inventory')
    required = {'verify.py','readback.py','lean-toolchain','audit/claims.json',
                'audit/KernelReplay.lean','audit/AuditPaper.lean','audit/Readback.lean',
                'audit/library-modules.txt','audit/Libraries.lean','audit/table.json'}
    require(required <= names, 'missing audit file')
    listed = (AUDIT / 'modules.txt').read_text().splitlines()
    require(listed == sorted(modules), 'inventory mismatch')
    audit = (AUDIT / 'AuditPaper.lean').read_text()
    require(('expected := ("' + ' '.join(listed) + '"') in audit,
            'audit module set mismatch')
    require(set(re.findall(r'^import (\S+)', audit, re.M)) ==
            set(modules) | {'Lean.Util.CollectAxioms'}, 'audit imports mismatch')
    deps = {}
    libs = set()
    for m, p in modules.items():
        require(re.fullmatch(r'[a-zA-Z][a-zA-Z0-9_]*', m), m)
        body = p.read_text()
        bad = FORBIDDEN.search(body)
        require(bad is None, f'forbidden token {m}: {bad}')
        imports = set()
        for line in body.splitlines():
            if re.match(r'^\s*(?:public\s+)?(?:meta\s+)?import\s', line):
                match = re.fullmatch(r'import\s+([a-zA-Z0-9_.]+)\s*', line)
                require(match, m + ' unexpected import ' + line)
                imports.add(match[1])
        deps[m] = imports & modules.keys()
        libs.update(imports - modules.keys())
    require(all(n.startswith(('Lean.', 'Mathlib.')) for n in libs), str(libs))
    require(sorted(libs) == (AUDIT / 'imports.txt').read_text().splitlines(),
            'library set mismatch')
    return modules, deps, libs


def environment(math, out, modules, libs, threads):
    require((math / 'lean-toolchain').read_text().strip() ==
            (ROOT / 'lean-toolchain').read_text().strip(), 'wrong Lean toolchain pin')
    lock = math / 'lake-manifest.json'
    require(sha(lock) == sha(AUDIT / 'mathlib-manifest.json'), 'mathlib lock mismatch')
    pkgs = [p['name'] for p in json.loads(lock.read_text())['packages']]
    roots = [math] + [math / '.lake' / 'packages' / name for name in pkgs]
    paths = [p / '.lake' / 'build' / 'lib' / 'lean' for p in roots]
    require(all(':' not in str(p) for p in [out] + paths), 'colon in path')
    for name in libs:
        if name.startswith('Mathlib.'):
            rel = Path(*name.split('.'))
            require((paths[0] / rel.with_suffix('.olean')).is_file(),
                    'Please build ' + name + ' in the pinned mathlib checkout')
            require((math / rel.with_suffix('.lean')).is_file(), 'missing source ' + name)
    for root in paths:
        if root.is_dir():
            require(not (set(p.stem for p in root.glob('*.olean')) & modules.keys()),
                    'project module in dependency directory ' + str(root))
    env = os.environ.copy()
    for key in ['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LEAN_GITHASH',
                'LEAN_OPTS', 'LEAN_SERVER_OPTS']:
        env.pop(key, None)
    env['LEAN_PATH'] = os.pathsep.join(map(str, [out] + paths))
    env['LEAN_NUM_THREADS'] = str(threads)
    env['ELAN_TOOLCHAIN'] = (ROOT / 'lean-toolchain').read_text().strip()
    lean = shutil.which('lean')
    require(lean is not None, 'lean not on PATH')
    version = subprocess.check_output([lean, '--version'], env=env, cwd=out,
                                      text=True).strip()
    require('version 4.24.0,' in version and LEAN in version, version)
    print(version, flush=True)
    print('INPUT modules', len(modules), 'library imports', len(libs),
          'source manifest', sha(ROOT / 'SOURCE.sha256'), flush=True)
    return lean, env, version



def clean_log(log):
    raw = log.read_text()
    require('PANIC' not in raw and 'uncaught exception' not in raw and 'error:' not in raw,
            'failed checks in ' + str(log))
    return raw


def libraries(lean, env, math, out):
    toolchain = Path(subprocess.check_output([lean, '--print-prefix'], text=True,
                                             cwd=out, env=env).strip()) / 'src/lean'
    comp = subprocess.run([lean, '--run', str(AUDIT/'Libraries.lean'), str(AUDIT/'imports.txt')],
                         cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True, check=True)
    names = sorted(comp.stdout.splitlines())
    locked = (AUDIT/'library-modules.txt').read_text().splitlines()
    require(names == locked, 'dependency closure differs')
    seen = set()
    for line in (AUDIT/'library-sources.sha256').read_text().splitlines():
        h, path = line.split('  ', 1)
        prefix, sub = path.split('/', 1)
        base = {'mathlib': math, 'toolchain': toolchain}[prefix]
        require(path not in seen and sha(base / sub) == h, 'different library source ' + path)
        seen.add(path)
    require(len(seen) == len(locked), 'incomplete dependency manifest')
    print('LIBRARY_SOURCES_OK', len(seen), flush=True)


def replay(lean, env, out, audit):
    print(stamp(), 'Kernel replay, preserving module boundaries', flush=True)
    log = out/'KernelReplay.log'
    command = [lean, '--run', str(AUDIT/'KernelReplay.lean'),
               str(AUDIT/'imports.txt'), str(AUDIT/'modules.txt')]
    with log.open('x') as stream:
        status = subprocess.run(command, env=env, cwd=out, stdout=stream,
                                stderr=subprocess.STDOUT)
    raw = clean_log(log)
    ok = re.search(r'(?m)^REPLAY_OK modules=(\d+) constants=(\d+) theorem_constants=(\d+) '
                   r'duplicates=(\d+) compiler=(\d+)$', raw)
    require(status.returncode == 0 and ok, 'kernel replay failed ' + str(log))
    m, n, t, repeat, helper = map(int, ok.groups())
    expected = f'PAPER_CHECK modules={m} constants={n+repeat+helper} theorem_constants={t+repeat} '
    require(expected in audit, 'counts disagree with axiom audit ' + expected)
    print(stamp(), ok.group(), flush=True)
    return ok.group()


def run_one(lean, env, out, path):
    name = path.stem
    obj = out / (name + '.olean')
    log = out / (name + '.log')
    require(not obj.exists() and not log.exists(), 'duplicate job ' + name)
    start = time.monotonic()
    with log.open('x') as stream:
        r = subprocess.run([lean, '--root=' + str(path.parent), '-o', str(obj),
                            str(path)], env=env, cwd=out, stdout=stream,
                           stderr=subprocess.STDOUT)
    msg = clean_log(log)
    require(r.returncode == 0 and obj.is_file() and 'sorry' not in msg,
            name + ' failed\n' + msg[:2000])
    return round(time.monotonic() - start, 2), msg.count('warning:')


def schedule(deps, run, workers, out):
    # Prioritize the longest chains. A successor is queued only after
    # every predecessor has returned successfully and produced its object.
    nexts = {m: set() for m in deps}
    for m, ds in deps.items():
        for d in ds:
            nexts[d].add(m)
    distance = {}
    pending = set(deps)
    while pending:
        done = {m for m in pending if not nexts[m] & pending}
        require(done, 'dependency cycle ' + repr(sorted(pending)[:6]))
        for m in done:
            distance[m] = 1 + max((distance[x] for x in nexts[m]), default=0)
        pending -= done
    ready = [(-distance[m], m) for m in deps if not deps[m]]
    heapq.heapify(ready)
    print('LONGEST CHAIN', max(distance.values()), 'WORKERS', workers, flush=True)
    running = {}
    checked = 0
    warnings = 0
    with ThreadPoolExecutor(max_workers=workers) as pool, (out / 'modules.tsv').open('x') as log:
        print('module\tseconds\twarnings', file=log)
        while ready or running:
            while ready and len(running) < workers:
                _, m = heapq.heappop(ready)
                running[pool.submit(run, m)] = m
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in finished:
                m = running.pop(task)
                sec, nw = task.result()
                print(m, sec, nw, sep='\t', file=log, flush=True)
                checked += 1
                warnings += nw
                if checked % 20 == 0 or checked == len(deps) or checked == 1:
                    print(stamp(), 'CHECKED', checked, '/', len(deps), m, flush=True)
                for nxt in nexts[m]:
                    deps[nxt].remove(m)
                    if not deps[nxt]:
                        heapq.heappush(ready, (-distance[nxt], nxt))
    require(checked == len(deps), 'module count mismatch')
    return warnings


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mathlib', type=Path, help='built mathlib v4.24.0 directory')
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--threads', type=int, default=2)
    ap.add_argument('--output-root', type=Path, default=ROOT.parent)
    ap.add_argument('--preflight', action='store_true')
    args = ap.parse_args()
    require(args.jobs > 0 and args.threads > 0, 'use positive counts')
    modules, deps, libs = check_sources()
    out = Path(tempfile.mkdtemp(dir=args.output_root.resolve(), prefix='p23081-build-'))
    print(stamp(), 'OUTPUT', out, flush=True)
    math = args.mathlib.resolve()
    lean, env, version = environment(math, out, modules, libs, args.threads)
    import readback
    readback.audit_source(ROOT)
    libraries(lean, env, math, out)
    if args.preflight:
        print('PREFLIGHT OK')
        return
    warnings = schedule(deps, lambda m: run_one(lean, env, out, modules[m]), args.jobs, out)
    print('PROJECT LINTER WARNINGS', warnings, flush=True)
    run_one(lean, env, out, AUDIT / 'AuditPaper.lean')
    result = (out / 'AuditPaper.log').read_text().strip()
    print(result, flush=True)
    require(f'PAPER_CHECK modules={len(modules)} ' in result, 'axiom audit missing')
    require(set(p.stem for p in out.glob('*.olean')) ==
            set(modules) | {'AuditPaper'}, 'unexpected output modules')
    kernel = replay(lean, env, out, result)
    print(stamp(), 'Checking statements, definitions and source links', flush=True)
    statements = readback.run(lean, env, ROOT, out)
    check_sources()
    meta = {'utc': stamp(), 'source': sha(ROOT / 'SOURCE.sha256'),
            'lean': version, 'mathlib_manifest': sha(math / 'lake-manifest.json'),
            'modules': len(modules), 'jobs': args.jobs, 'threads': args.threads,
            'kernel': kernel, 'readback': statements,
            'linter_warnings': warnings, 'audit': result}
    (out / 'result.json').write_text(json.dumps(meta, indent=2) + '\n')
    with (out / 'BUILD.sha256').open('x') as stream:
        for p in sorted(out.iterdir()):
            if p.name != 'BUILD.sha256' and p.is_file():
                print(sha(p), p.name, sep='  ', file=stream)
    subprocess.run(['sha256sum', '--check', '--quiet', 'BUILD.sha256'], cwd=out, check=True)
    (out / 'MODULES_VERIFIED').write_text(stamp() + '\n' + sha(out / 'BUILD.sha256') + '\n')
    print('VERIFIED', out, flush=True)


if __name__ == '__main__':
    main()
