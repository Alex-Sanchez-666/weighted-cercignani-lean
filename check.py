"""Validate the recorded evidence and guide without starting Lean."""
import re, sys
sys.dont_write_bytecode = True
import replay as r
from replay import HERE, EVIDENCE, review, require, sha

for rel, h in review.manifest(HERE, 'SHA256SUMS').items():
    require(sha(HERE / rel) == h, rel)
_, _, _, table, extra, sources = r.inputs()
locations, blocks = r.read_types(EVIDENCE/'ReadFinal.log', table, extra, sources)
index = review.recorded(HERE/'correspondence.json')
require(len(index['groups']) == len(table) == 47, 'group count')
require(len(index['locations']) == len(locations) == 481, 'index size')
for name, (module, line, kind) in locations.items():
    item = index['locations'][name]
    require((module,line,kind)==(item['module'],item['line'],item['kind']), name)
    require(HERE/item['source']==sources/(module+'.lean'), name)
for g, t in zip(index['groups'], table):
    require(g['label']==t['label'] and all(name in locations for name in g['entries']),g['id'])
for name in ('README.md','Proof-Guide.md'):
    for url in re.findall(r'\]\(([^)]+)\)',(HERE/name).read_text()):
        if url.startswith('https://'):
            continue
        path, _, n = url.partition('#L')
        require((HERE/path).is_file(),path)
        if n:
            require(0<int(n)<=len((HERE/path).read_text().splitlines()),url)
r.axiom_check((EVIDENCE/'AuditFinal.log').read_text().strip())
require((EVIDENCE/'KernelReplay.log').read_text().splitlines()[-1]==r.EXPECTED,'kernel result')
print('CHECK_OK numbered=27 supplementary=20 terms=481 modules=1364')
