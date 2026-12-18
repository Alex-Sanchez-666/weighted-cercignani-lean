#!/usr/bin/env python3
"""Check the Zenodo v4 statement inventory, Lean declaration types and source links."""
import hashlib
import json
import re
import subprocess


def require(ok, what):
    if not ok:
        raise ValueError(what)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def full(raw):
    return 'P23081.' + raw[1:] if raw.startswith('@') else 'P23081.V3.' + raw


def inventory(folder):
    main = (folder/'main.tex').read_text()
    result = []
    for name in re.findall(r'\\input\{(.*?)\}', main):
        filename = name + '.tex'
        tex = (folder / filename).read_text()
        regex = r'\\begin\{(theorem|lemma|corollary|proposition)\}.*?\\end\{\1\}'
        for m in re.finditer(regex, tex, re.S):
            tag = re.search(r'\\label\{(.*?)\}', m[0])[1]
            first = 1 + tex.count('\n', 0, m.start())
            result.append(dict(label=tag, kind=m[1], source=filename, line=first,
                               last=first + m[0].count('\n'), tex=m[0],
                               sha256=digest(m[0].encode())))
    return result


def source(table, modules):
    commands = ['import ' + m for m in sorted(modules)]
    commands.extend(['import Lean.Util.CollectAxioms', 'set_option pp.universes false',
                     'set_option pp.maxSteps 100000', 'set_option pp.proofs false',
                     'set_option maxHeartbeats 8000000', ''])
    names = sorted({full(n) for s in table for k in ('proofs', 'definitions') for n in s[k]})
    commands += ['open Lean in', 'run_cmd do', '  let env ← getEnv', '  let names := #[']
    commands += ['    "' + x + '",' for x in names]
    commands += ['  ]', '''
  for txt in names do
    let n := txt.toName
    let some info := env.find? n | throwError "Unresolved {n}"
    let some idx := env.getModuleIdxFor? n | throwError "No module for {n}"
    let some loc ← findDeclarationRanges? n | throwError "No source range for {n}"
    let src := env.header.moduleNames[idx.toNat]!
    let kind := match info with
      | .thmInfo _ => "theorem"
      | _ => "definition"
    logInfo m!"SOURCE_LINK {n} {src} {loc.selectionRange.pos.line} {kind}"
''']
    for row in table:
        commands.append('#eval IO.println "STATEMENT ' + row['label'] + '"')
        for k, command in [('proofs', '#check '), ('definitions', '#print ')]:
            for n in row[k]:
                commands += ['#eval IO.println "ITEM ' + full(n) + '"', command + full(n)]
    return '\n'.join(commands) + '\n'

def decode(report, table, src):
    lines = report.splitlines()
    blocks, places = {}, {}
    current, key = None, None
    for line in lines:
        if line.startswith("SOURCE_LINK "):
            _, name, mod, n, kind = line.split()
            p = src/(mod+'.lean')
            require(p.is_file(), 'unknown project file ' + mod)
            number = int(n)
            require(0 < number <= len(p.read_text().splitlines()), name+' invalid line')
            require(name.rsplit('.', 1)[-1] in p.read_text().splitlines()[number-1],
                    'declaration label not found '+name)
            require(name not in places, name+' repeated link')
            places[name] = (mod, number, kind)
        elif line.startswith('STATEMENT '):
            current = line.split()[1]
            require(current not in blocks, current)
            blocks[current] = {}
            key = None
        elif line.startswith('ITEM '):
            key = line.split()[1]
            require(key not in blocks[current], current + ' ' + key)
            blocks[current][key] = []
        elif key is not None:
            blocks[current][key].append(line)
        elif line.strip():
            raise ValueError('unexpected Lean output ' + line[:120])
    require(list(blocks) == [row['label'] for row in table], 'order of sections')
    for row in table:
        section = blocks[row['label']]
        expected = [full(x) for k in ('proofs','definitions') for x in row[k]]
        require(list(section) == expected, row['label']+' wrong set of declarations')
        for n, data in section.items():
            require(n in places and data and n in data[0], n+' missing header')
            if n in [full(x) for x in row['proofs']]:
                require(places[n][-1] == 'theorem', 'theorem expected ' + n)
    return places, blocks

def aux_labels(file):
    """Only read the TeX pass as text. Do not execute it."""
    text = file.read_text()
    pairs = re.findall(r'(?m)^\\newlabel\{([^}]+)\}\{\{([^{}]+)\}\{(\d+)\}', text)
    require(len(pairs) == len(set(x[0] for x in pairs)), 'duplicate LaTeX label')
    return {k: (n, int(p)) for k, n, p in pairs}


def audit_source(root):
    """Check the archived statement inventory in this code-only distribution."""
    audit = root/'audit'
    table = json.loads((audit/'table.json').read_text())
    printed = json.loads((audit/'claims.json').read_text())
    numbered = [r for r in table if not r.get('extra')]
    require(len(table)==47 and len(printed)==27, 'inventory')
    require([r['label'] for r in numbered]==[r['label'] for r in printed], 'paper order')
    require(len(set(r['label'] for r in table))==47, 'labels')
    for row in printed:
        require(digest(row['tex'].encode())==row['sha256'],row['label'])
    modules = (audit/'modules.txt').read_text().splitlines()
    require((audit/'Readback.lean').read_text()==source(table,modules),'type reader')
    return table,printed,None


def run(lean, env, root, out):
    """Run after compiling the project. Use the same object search path."""
    table, _, _ = audit_source(root)
    data = root / 'audit'
    log = out / 'Readback.log'
    with log.open('x') as stream:
        status = subprocess.run([lean, '--root=' + str(data), str(data/'Readback.lean')],
                                cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT)
    raw = log.read_text()
    require(status.returncode == 0 and 'PANIC' not in raw and 'error:' not in raw, log)
    places, blocks = decode(raw, table, root/'src')
    keys = [full(x) for r in table for x in r['proofs']]
    number = sum(not bool(r.get('extra')) for r in table)
    result = {'numbered': number, 'additional_groups': len(blocks) - number,
              'declarations': len(places), 'proofs': len(set(keys)),
              'readback_sha256': digest(log.read_bytes())}
    (out/'readback.json').write_text(json.dumps(result,indent=2)+'\n')
    print('READBACK_OK', json.dumps(result), flush=True)
    return result
