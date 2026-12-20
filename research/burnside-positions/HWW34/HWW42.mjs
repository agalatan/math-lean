// codex-2f29. One changed input in the reversal that defines the 42-letter word.
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'

const {a:x,h:y,bracket:cm,mul,pow,inv,extend,one,basis} = await import(
  pathToFileURL(resolve(process.argv[2], "research/burnside-pentagon/collect.mjs")))
const g=extend(x,y)
for(let i=1;i<=34;i++)assert.deepEqual(g[i],basis(i))
const p=cm(y,x), d=cm(p,x)
const r=(a,b)=>mul(a,inv(b),inv(a),inv(b),inv(a),b,inv(a),b,a,b,a,inv(b))
function mulFree(...s) {
  const t=[]
  for(const a of s.join('')){
    if(t.length && t.at(-1)===swap(a)) t.pop()
    else t.push(a)
  }
  return t.join('')
}
const swap=a=>a.toUpperCase()===a?a.toLowerCase():a.toUpperCase()
const invFree=s=>[...s].reverse().map(swap).join('')
const cmFree=(a,b)=>mulFree(invFree(a),invFree(b),a,b)
const P=cmFree('y','x'), D=cmFree(P,'x')
const rFree=(a,b)=>mulFree(a,invFree(b),invFree(a),invFree(b),invFree(a),b,invFree(a),b,a,b,a,invFree(b))
const val=s=>[...s].reduce((v,a)=>mul(v,{x,y,X:inv(x),Y:inv(y)}[a]),one)
const target='YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx'
assert.equal(rFree(P,mulFree(P,D)),target)
assert.equal(target.length,42)
assert.deepEqual(val(target),one)
const display=v=>[...v].flatMap((t,i)=>t?['g'+i+'^'+t]:[]).join(' ')||'1'
for(let i=0;i<5;i++){
  const R=rFree(P,mulFree(P.repeat(i),D))
  const z=r(p,mul(pow(p,i),d))
  assert.deepEqual(val(R),z)
  const E=cmFree(cmFree(R,'y'),'y')
  const e=cm(cm(z,y),y)
  assert.deepEqual(val(E),e)
  assert.deepEqual(z,pow(mul(g[29],pow(g[34],2)),[1,0,1,4,4][i]))
  assert.deepEqual(e,pow(g[34],[3,0,3,2,2][i]))
  console.log('i',i, 'r(p,p^i d)', R, display(z), 'double bracket', display(e),'length',E.length)
}
