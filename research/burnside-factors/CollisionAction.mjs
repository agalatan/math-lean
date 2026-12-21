// research/burnside-factors/CollisionAction.mjs
// codex-2127. Finite control and action algebra for CollisionAction.md.
import {a,h as b,basis,mul,pow,inv,bracket as comm} from '../burnside-pentagon/collect.mjs'
import assert from 'node:assert/strict'

// The tail from 4 contains gamma3. Its derived group lies in the
// kernel of L on the tail from 12, by checking generators and conjugation.
assert.deepEqual(comm(b,a),basis(3))
const c=mul(a,b,inv(a),inv(b)), t=basis(4)
for(let j=1;j<=2;j++) assert(comm(basis(3),basis(j)).slice(1,4).every(n=>!n))
const L=x=>(x[16]+3*x[15])%5
for(let i=4;i<=34;i++) for(let j=1;j<=34;j++){
 const z=comm(basis(i),basis(j))
 assert(z.slice(1,4).every(n=>!n))
 if(j>=4){
   assert(z.slice(1,12).every(n=>!n))
   assert.equal(L(z),0)
   if(i>=12)assert(z.slice(1,19).every(n=>!n))
 }
}
const delta=comm(comm(c,t),c)
assert(delta.slice(1,12).every(n=>!n))
assert.equal(L(delta),3)
const P=Array.from({length:5},(_,i)=>{
 const s=mul(pow(b,(5-i)%5),a,pow(b,3*i%5))
 return mul(s,c,inv(s))
})
const M=P.map((_,i)=>mul(...P.map((p,j)=>i===j?mul(inv(t),p,t):p)))
for(let i=0;i<5;i++) for(let j=0;j<i;j++){
 const z=mul(inv(M[j]),M[i])
 assert(z.slice(1,12).every(n=>!n))
 assert.equal(L(z),2*(i-j)%5)
}
console.log("Passed: gamma3, double commutator and all ten differences")

// i,j,k denotes (a^i b^j c^k), with c=aba^-1 b^-1.
const id=(i,j,k)=>((i%5)*5+j%5)*5+(k+25)%5
const vals=Array.from({length:125},(_,i)=>i)
function product(x,y) {
  const i=Math.floor(x/25), j=Math.floor(x/5)%5, l=Math.floor(y/25)
  return id(i+l,j+Math.floor(y/5)%5,x%5+y%5-j*l)
}
function span(){
  const rows=new Map()
  function add(row){
    const r=Uint8Array.from(row)
    for (let i=0;i<125;i++) if(r[i]){
      const p=rows.get(i), t=r[i]
      if(!p){
        const f=[0,1,3,2,4][t]
        for(let j=i;j<125;j++) r[j]=r[j]*f%5
        rows.set(i,r)
        return true
      }
      for(let j=i;j<125;j++)r[j]=(r[j]+(5-t)*p[j])%5
    }
    return false
  }
  return {add,rows}
}
function word(...xs){
  const v=new Uint8Array(125)
  for(const x of xs)v[x]=(v[x]+1)%5
  return v
}
// All left translates of norms, then of (c-1)^2. Index 1 represents c.
const {add,rows}=span()
for(const x of vals)for(const y of vals){
  const z=product(x,y),t=product(z,y),s=product(t,y)
  add(word(x,z,t,s,product(s,y)))
}
assert.equal(125-rows.size,20)
for(const x of vals)add(word(x,product(x,1),product(x,1),product(x,1),product(x,2)))
assert.equal(125-rows.size,16)
// Work modulo the same relation space at each exact length.
// Right multiplication by (a-1), (b-1) uses indices 25 and 5.
let v=[word(0)]
for(const dim of [1,2,4,6,3,0]){
 const prev=Array.from(rows.values())
 const level=span()
 for(let p of prev)level.add(p)
 v=v.filter(level.add)
 assert.equal(v.length,dim)
 v=v.flatMap(p=>[25,5].map(g=>{
   const w=Uint8Array.from(p,x=>4*x)
   for(let i=0;i<125;i++)w[product(i,g)]+=p[i]
   return w.map(x=>x%5)
 }))
}
assert.equal(v.length,0)
console.log("norm quotient 20, quadratic quotient 16, augmentation power 5 zero")
