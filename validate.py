from pathlib import Path
import hashlib, json, re
root=Path(__file__).resolve().parent
def check(test, context):
    if not test:
        raise ValueError(context)
def digest(data):
    return hashlib.sha256(data).hexdigest()
for manifest in ['SHA256SUMS','proofs/FULL-MANIFEST.sha256']:
    p=root/manifest
    for row in p.read_text().splitlines():
        sha,name=row.split(maxsplit=1)
        check(digest((p.parent/name).read_bytes())==sha,name)
claims=json.loads((root/'docs/claims.json').read_text())
check(len(claims)==15,'claim count')
log=(root/'checks/Statements.log').read_text()
for i,c in enumerate(claims,1):
    name=c['label']
    page=root/'docs/claims'/f'{i:02d}-{name}.md'
    s=page.read_text()
    tex=s.split('```tex\n')[1].split('\n```')[0]
    check(digest(tex.encode())==c['sha256'],name)
    lean=s.split('```lean\n')[1].split('\n```')[0]
    check('SECTION '+name+'\n'+lean in log,name)
    for th in c['theorems']:
        check('P23081.'+th in lean,th)
    for n,src,line in re.findall(r'^- \[(.*?)\]\((.*?)#L(\d+)\)',s,re.M):
        check('theorem '+n+' ' in (page.parent/src).read_text().splitlines()[int(line)-1]+' ',n)
for path in re.findall(r'\]\(([^)]+)\)',(root/'README.md').read_text()):
    check((root/path).exists(),path)
audit=(root/'checks/ReviewAudit.log').read_text()
check('modules=731 constants=5237' in audit and 'axioms=[Quot.sound, propext, Classical.choice]' in audit,'audit')
check(len(list((root/'review').glob('*.lean')))==11,'review modules')
print('OK · 15 statements, text hashes, Lean output, source links and audit')
