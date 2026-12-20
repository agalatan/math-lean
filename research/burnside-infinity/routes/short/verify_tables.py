"""Cross-check the embedded tables and all saved representatives in the JS collector."""
import json,re,subprocess
from pathlib import Path
assert __debug__
table=json.loads(Path('hww.json').read_text())
for name in ['two/Syllables.cpp','Parallel.cpp','Letters.cpp']:
    data=Path(name).read_text().split('R"hww(')[1].split(')hww"')[0]
    assert json.loads(data)==table
a=Path('two/representatives.txt').read_text().splitlines()
for k in (28,32):
    b=Path('long/rep%d.txt'%k).read_text().splitlines()
    assert [s for s in a if len(s)==k]==b
for k in (34,36,38,40,42):
    path=Path('long/'+('rep' if k<38 else 'letters')+str(k)+'.txt')
    if not path.exists():continue
    for s in path.read_text().splitlines():
        assert len(s)==k and re.fullmatch('[1234]+',s)
        if k>=38:assert k+sum(x in '23' for x in s)<=42
        a.append(s)
assert len(set(a))==len(a)
subprocess.run(['node','--input-type=module','-e',"""
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {basis,one,mul,pow} from './collect.mjs'
let p=[1,2].map(n=>[0,1,2,3,4].map(t=>pow(basis(n),t)))
let a=JSON.parse(readFileSync(0,'utf-8'))
for(let s of a)assert.deepEqual(mul(one,...[...s].map((x,i)=>p[i%2][+x])),one,s)
console.log(a.length,'distinct representatives all recollected to the identity')
"""], input=json.dumps(a),text=True,check=True)
