// codex-8e3d, #72. Direct HWW collection of the short witnesses.
import assert from 'node:assert/strict'
import {mul,power,inv,bracket} from '../../../burnside-collision/checks/Pair.mjs'
const conj=(u,h)=>mul(inv(h),u,h)
const x=[1],y=[2],z=conj(x,y),p=bracket(y,x),q=bracket(p,x),b=bracket(p,y)
const X=inv(x),Z=inv(z),alphabet={x,z,X,Z}
const read=w=>mul(...[...w].map(i=>alphabet[i]))
const c=conj(q,power(x,2)),d=conj(c,x)
const T=mul(b,inv(d),c,d,inv(c),inv(b))
assert.deepEqual(T,[19,19,19,23,23,24,25,29,30,30,30,32,32,32])
const E=mul(q,power(conj(q,mul(inv(p),x)),3),conj(q,mul(power(p,3),X)))
const u=read('XXzzXZZXX'),v=read('ZZXXzxxz')
assert.deepEqual(u,conj(bracket(X,power(Z,2)),power(X,2)))
assert.deepEqual(v,conj(bracket(z,power(x,2)),z))
assert.deepEqual(bracket(u,v),T)
for (const h of [E,read('xxzzxzxxzXXzxx')]){
  for(const k of ['xzzXZZ','zzXZZx'])assert.deepEqual(bracket(h,read(k)),T)
  assert.deepEqual(bracket(h,bracket(power(p,2),x)),T)
}
console.log("Direct finite checks passed",T)

// Check all 46 concrete tests and the whole 25-point orbit under A'_R.
const F=read('xxzzxzxxzXXzxx')
const six=[[0,0],[1,-1],[-1,-2],[-1,-1],[-2,-1],[-2,-2]]
const by=(a,i,h,j)=>mul(power(a,(5+i)%5),power(h,(5+j)%5))
const s=six.map(([i,j])=>conj(q,by(p,j,x,i)))
const [r,t]=s
const orbit=new Map([[F.join(),F]])
for(const g of orbit.values())for(const h of s){
  const value=conj(g,h)
  orbit.set(value.join(),value)
  assert(orbit.size<=25)
}
assert.equal(orbit.size,25)
const tests=six.map(([i,j])=>conj(bracket(t,r),by(t,j,r,i)))
for(let n=2;n<6;n++){
  const j=six[n][1]
  const k=mul(s[n],inv(by(r,1+j,t,-j)))
  for(let i=0;i<4;i++)for(let l=0;l<=3-i;l++)tests.push(conj(k,by(r,i,t,l)))
}
assert.equal(tests.length,46)
for(const h of tests)assert.deepEqual(bracket(F,h),[])
console.log("Conjugates",orbit.size,"commuting tests",tests.length)
