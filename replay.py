"""Build the six companion modules and replay the complete Zenodo v4 proof collection.

Use a new writable directory for --output-root. Inputs are opened read-only.
The base is the successful output directory printed by lean/verify.py.
"""
from pathlib import Path
import argparse, graphlib, json, os, re, subprocess, sys, tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT, EXTRA, EVIDENCE = (HERE / k for k in ('lean', 'extra', 'evidence'))
sys.path.insert(0, str(ROOT))
import verify, review, readback
from verify import require, sha, stamp

BASE_MANIFEST = 'd29cc75c2d56d4e79038d728d1f54c9650f7f5c37ec373ff13b2dc793acc4d93'
EXTRA_MANIFEST = '54cd04cf52439b597ed1c4eee2dc62b68d5417b367889bb2d5a205e2c3b46d51'
REPORT = '4010d59cbec7266aefc517e59d3dc4ca582fb1ab45044a30f02da317ca0ef14f'
EXPECTED = 'REPLAY_OK modules=1364 constants=9775 theorem_constants=7607 duplicates=13 compiler=8'
ALLOWED = {'Quot.sound', 'Classical.choice', 'propext'}


class Sources:
    def __init__(self, module_paths):
        self.paths = module_paths

    def __truediv__(self, name):
        require(name.endswith('.lean') and name[:-5] in self.paths, 'unmapped source ' + name)
        return self.paths[name[:-5]]


def inputs():
    require(sha(ROOT / 'SOURCE.sha256') == BASE_MANIFEST, 'base source identity')
    require(sha(EXTRA / 'SOURCE.sha256') == EXTRA_MANIFEST, 'supplement identity')
    modules, deps, libs = verify.check_sources()
    table, orig, _ = readback.audit_source(ROOT)
    extra = review.recorded(EXTRA / 'table.json')
    files = {p.stem: p for p in EXTRA.glob('*.lean')}
    require(len(files) == len(extra) == 6 and set(files) == {r['label'] for r in extra}, 'extra list')
    manifest = review.manifest(EXTRA, 'SOURCE.sha256')
    require(set(manifest) == {p.name for p in files.values()} | {'table.json'}, 'extra inventory')
    for rel, digest in manifest.items():
        require(sha(EXTRA / rel) == digest, 'source mismatch ' + rel)
    for row in extra:
        name = row['label']
        body = files[name].read_text()
        require(not verify.FORBIDDEN.search(body), 'unapproved form in ' + name)
        imports = set(re.findall(r'^import (\w+)$', body, re.M))
        require(imports and imports <= modules.keys(), 'unresolved imports in ' + name)
        for pattern, key in [('theorem','proofs'), ('(?:abbrev|def)','definitions')]:
            actual = ['@Alignment.'+x for x in re.findall('^'+pattern+r' (\w+)',body,re.M)]
            require(actual == row[key], 'declarations for ' + name)
        deps[name] = imports
    paths = dict(modules, **files)
    require(len({m.casefold() for m in paths}) == len(paths) == 1364, 'module collision')
    require(set(graphlib.TopologicalSorter(deps).static_order()) == paths.keys(), 'dependency closure')
    names = sorted(paths)
    require(names == (EVIDENCE/'modules.txt').read_text().splitlines(), 'module inventory')
    audit = (ROOT/'audit/AuditPaper.lean').read_text()
    old = '"' + ' '.join(sorted(modules)) + '"'
    require(audit.count(old) == 1, 'base audit format')
    audit = 'import AuthorAlgebra\n' + ''.join(
        'import ' + name + '\n' for name in sorted(files.keys() - {'AuthorAlgebra'})) + audit
    audit = audit.replace(old, '"'+' '.join(names)+'"')
    require(audit == (EVIDENCE/'AuditFinal.lean').read_text(), 'global checker')
    require(readback.source(table+extra, names) == (EVIDENCE/'ReadFinal.lean').read_text(), 'type reader')
    return modules, libs, files, table, extra, Sources(paths)


def read_types(report, table, extra, paths):
    require(sha(report) == REPORT, 'declaration locations or types changed')
    loc, blocks = readback.decode(report.read_text(), table+extra, paths)
    proofs = {readback.full(n) for row in table+extra for n in row['proofs']}
    defs = {readback.full(n) for row in table+extra for n in row['definitions']}
    require((len(proofs), len(defs), len(loc)) == (284,197,481), 'declaration counts')
    require(set(loc) == proofs | defs and not proofs & defs, 'declaration inventory')
    require(all(loc[n][2] == 'definition' for n in defs), 'definition expected')
    return loc, blocks


def axiom_check(msg):
    match = re.fullmatch(r'PAPER_CHECK modules=1364 constants=9796 theorem_constants=7620 axioms=\[([^\]]+)\]', msg)
    require(match and set(match[1].split(', ')) == ALLOWED, 'global axiom audit')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mathlib', type=Path)
    parser.add_argument('base_build', type=Path)
    parser.add_argument('--output-root', type=Path, required=True)
    parser.add_argument('--preflight',action='store_true')
    args = parser.parse_args()
    math, base, root = [p.resolve() for p in (args.mathlib, args.base_build, args.output_root)]
    modules, libs, files, table, extra, paths = inputs()
    read_types(EVIDENCE/'ReadFinal.log', table, extra, paths)
    review.audit(base, modules, table)
    for name, h in review.manifest(base, 'BUILD.sha256').items():
        require(sha(base/name) == h, 'base object or evidence changed ' + name)
    require({p.stem for p in base.glob('*.olean')} == set(modules)|{'AuditPaper'}, 'base objects')
    lean, env, version = verify.environment(math, base, modules, libs, 2)
    folders = [Path(p) for p in env['LEAN_PATH'].split(os.pathsep)]
    for name in paths.paths:
        found = [p for p in folders if (p/(name+'.olean')).exists()]
        require(found == ([] if name in files else [base]), 'shadowed module ' + name)
    require(root.is_dir() and ':' not in str(root), 'invalid output root')
    print(stamp(), 'PREFLIGHT OK', len(modules), len(files), version, flush=True)
    if args.preflight:
        return
    out = Path(tempfile.mkdtemp(prefix='cercignani-full-',dir=root))
    print(stamp(), 'OUTPUT', out, flush=True)
    env['LEAN_PATH'] = str(out) + os.pathsep + env['LEAN_PATH']
    verify.libraries(lean,env,math,out)

    def run(args, name):
        path = out/(name+'.log')
        with path.open('xb') as log:
            command = [str(lean), *map(str,args)]
            status = subprocess.run(command, cwd=out, env=env, stdout=log, stderr=subprocess.STDOUT)
        body = path.read_text()
        require(status.returncode == 0 and not re.search(r'error:|warning:|sorryAx|PANIC', body), str(path))
        return body

    for row in extra:
        name = row['label']
        target = out / (name+'.olean')
        body = run(['--root='+str(EXTRA),'-j2','-DElab.async=false','-o',target,files[name]],name)
        require(target.is_file(), 'missing object ' + name)
        for thm in row['proofs']:
            pattern = "'" + re.escape(readback.full(thm)) + r"' depends on axioms: \[([^\]]*)\]"
            found = re.findall(pattern,body)
            require(len(found) == 1 and set(found[0].split(', ')) <= ALLOWED, 'axioms for ' + thm)
        print(stamp(), 'EXTRA', name, len(row['proofs']), flush=True)
    require({p.stem for p in out.glob('*.olean')} == set(files), 'extra objects')
    for name in ('AuditFinal', 'ReadFinal'):
        log = run(['--root='+str(EVIDENCE), EVIDENCE/(name+'.lean')],name)
        if name == 'AuditFinal':
            audit = log.strip()
            axiom_check(audit)
            print(stamp(),audit,flush=True)
        else:
            loc, _ = read_types(out/'ReadFinal.log',table,extra,paths)
            print(stamp(), 'TYPE_READ',len(loc),flush=True)
    replay = run(['--run',ROOT/'audit/KernelReplay.lean',ROOT/'audit/imports.txt',
                  EVIDENCE/'modules.txt'],'KernelReplay').splitlines()[-1]
    require(replay == EXPECTED, 'unexpected kernel replay count')
    inputs()
    meta = dict(utc=stamp(), lean=version, kernel=replay, audit=audit,
                base_build=sha(base/'BUILD.sha256'), base=BASE_MANIFEST, extra=EXTRA_MANIFEST,
                readback=sha(out/'ReadFinal.log'), script=sha(Path(__file__)))
    (out/'result.json').write_text(json.dumps(meta,indent=2)+'\n')
    with (out/'BUILD.sha256').open('x') as h:
        for p in sorted(out.iterdir()):
            if p.is_file() and p.name != 'BUILD.sha256':
                print(sha(p),p.name,sep='  ',file=h)
    for name, h in review.manifest(out,'BUILD.sha256').items():
        require(h == sha(out/name), 'proof build digest ' + name)
    (out/'ALL_VERIFIED').write_text(stamp()+'\n'+sha(out/'BUILD.sha256')+'\n')
    print(stamp(),replay,'VERIFIED',out,flush=True)


if __name__ == '__main__':
    main()
