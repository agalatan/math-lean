# codex-2f29. Adapt the two-conjugator metric search at 0b7f2aa to a common prefix.
from pathlib import Path
from sys import argv
from subprocess import run
from hashlib import sha256
repo=Path(argv[1]).resolve()
src=repo/'research/burnside-5/code/shear'
js=(src/'twoInputs.mjs').read_text()
js=js[:js.index('const m=')]+"""
const Wj=j=>{
  let t='b'
  for(let i=0;i<3;i++)t=by('a',t)
  const A=cm('a',by('aa',t)), q=prod(iv(prod('a'.repeat(j),t)).repeat(2),'a')
  return cm(A,q)
}
const W=Wj(0),T=Wj(1)
assert.equal(W.length,134)
assert.equal(T.length,162)
assert.equal(W.slice(0,58),T.slice(0,58))
assert.deepEqual(ev(W),unit())
assert.deepEqual(ev(T),unit())
"""+js[js.index('assert.equal(process.argv'):]
js=js.replace("'../../tools/hww.mjs'",repr((src/'../../tools/hww.mjs').resolve().as_uri())).replace("'./alternatingRows.mjs'",repr((src/'alternatingRows.mjs').as_uri()))
Path('words.mjs').write_text(js)
run(['node','words.mjs','words.in'],check=True)
cpp=(src/'TwoPath.cpp').read_text()
cpp=cpp.replace("int addr=0;", "assert(1<=i && i<=10); int addr=0;").replace("for(int j=i+1;j<=10;j++)v[j]=h[j];","for(unsigned j=1;j<=10;++j) if(int(j)>i) v.at(j)=h.at(j);")
cpp=cpp.replace('124','134').replace('int main(){','int main(int argc, char **argv){\n    assert(argc==4);')
cpp=cpp.replace('constexpr int ix=62, r=16, bits=25, m=27;', 'int ix=stoi(argv[1]), r=stoi(argv[2]), bits=r==16?25:r==17?26:28, m=stoi(argv[3]); assert(1<=ix&&ix<=58); assert(16<=r&&r<=18);')
cpp=cpp.replace('assert(ball.count==17447853);','if(r==16)assert(ball.count==17447853);').replace('assert(!hit);','if(hit)return 2;').replace('assert(!ok&&tries==3526395);','return ok ? 3 : 0;')
Path('depth.cpp').write_text(cpp)
for f in ['words.in','depth.cpp']:print(f,sha256(Path(f).read_bytes()).hexdigest())
