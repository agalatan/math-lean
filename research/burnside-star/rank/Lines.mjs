// research/burnside-star/rank/Lines.mjs
// codex-2127 · research only, task #195
// Exact arithmetic on k[s,t]/(s^4,t^4), k=F_5. Index 4*i+j denotes s^i t^j.
import assert from 'node:assert/strict'
const mod=x=>(x%5+5)%5
const zero=()=>Array(16).fill(0)
const e=i=>{const x=zero();x[i]=1;return x}
const plus=(a,b,k=1)=>a.map((x,i)=>mod(x+k*b[i]))
const times=(a,b)=>{
  const x=zero()
  for(let i=0;i<16;i++)for(let j=0;j<16-i;j++)if(i%4+j%4<4)x[i+j]=mod(x[i+j]+a[i]*b[j])
  return x
}
const power=(a,n)=>Array(n).fill(a).reduce(times,e(0))
const S=plus(e(0),e(4)),T=plus(e(0),e(1))
const r=i=>Array.from({length:i},(_,j)=>power(T,j)).reduce((x,y)=>plus(x,y),zero())
const F=k=>Array.from({length:5},(_,i)=>times(power(S,i),r(i*k%5))).reduce((x,y)=>plus(x,y),zero())
const rows=[]
function reduce(a){
  for(let i=0;i<16;i++)if(a[i]&&rows[i])a=plus(a,rows[i],-a[i])
  return a
}
function insert(a){
  const x=reduce(a),i=x.findIndex(Boolean)
  if(i>=0)rows[i]=x.map(j=>j*[0,1,3,2,4][x[i]]%5)
}
const dim=()=>16-rows.filter(Boolean).length
for(const k of [1,4])for(let i=0;i<16;i++)insert(times(e(i),F(k)))
assert.equal(dim(),9)
assert(reduce(e(13)).some(Boolean))
// Exact identities before discarding degree four.
for(const [a,i,j,k] of [[e(6),-1,0,-1],[e(3),0,-1,1],[F(2),1,3,-1],[F(3),4,3,0]]){
  assert.deepEqual(reduce(plus(plus(plus(a,e(12),-i),e(9),-j),e(13),-k)),zero())
}
const Y=times(e(8),plus(times(S,T),e(0),-1))
assert.deepEqual(reduce(plus(plus(Y,F(2),-4),F(3),-3)),zero())
for(let i=0;i<16;i++)if((i>>2)+i%4>=4)insert(e(i))
assert.equal(dim(),8)
assert.deepEqual(reduce(plus(e(6),e(12))),zero())
assert.deepEqual(reduce(plus(e(3),e(9))),zero())
const coords=(a,x,y)=>assert.deepEqual(reduce(plus(plus(a,e(12),-x),e(9),-y)),zero())
coords(F(2),1,3)
coords(F(3),4,3)
const dirs=new Set()
for(const [a,b] of [[0,1],[1,0],[1,1],[1,4],[1,2],[1,3]]){
  const x=mod(a**3-3*a*b*b),y=mod(3*a*a*b-b**3)
  const d=plus(times(power(S,a),power(T,b)),e(0),-1)
  coords(power(d,3),x,y)
  const slope=x?mod(y*[0,1,3,2,4][x]):5
  dirs.add(slope)
  console.log('direction',a,b,'third difference',x,y)
}
assert.equal(dirs.size,6)
console.log('Verified the six projective directions.')
