import {a,h as b,inv,pow,mul,first,one,extend,checkImages} from '../../../burnside-pentagon/collect.mjs'
import assert from 'node:assert/strict'
checkImages(extend(a,b))
const num=[0,1,2,3,4],c=mul(a,b,inv(a),inv(b))
function P(i,j){
  const g=mul(pow(inv(b),i),a,pow(b,j))
  return mul(g,c,inv(g))
}
const cells=num.flatMap(i=>num.map(j=>P(i,j)))
const d=cells[0],Y=num.map(i=>P(i,3*i%5))
const perm=L=>L.length?L.flatMap(i=>perm(L.filter(j=>j!==i)).map(v=>[i,...v])):[[]]
const orders=perm(num.slice(1)).map(t=>[0,...t])
const id=L=>first(mul(one,...L))===-1
assert.deepEqual(orders.filter(t=>id(t.map(i=>Y[i]))),[num])
let counts={}
for(const t of orders){
  const k=first(mul(one,...t.map(i=>Y[i])))
  counts[k]=(counts[k]??0)+1
}
assert.deepEqual(counts,{'-1':1,'10':20,'22':3})
console.log('First nonzero coordinate for the 24 orders (-1 = identity)',counts)
const matches=[]
for(const p of num) for(const q of num){
  const w=num.map(n=>P(n*p%5,n*q%5))
  assert.equal(id(w),!p||!q||p+q===4)
  if(id(w))matches.push([p,q])
}
console.log('Allowed steps in R',JSON.stringify(matches))
const hist={}
for(const i of num)for(const j of num)for(const k of num)for(const l of num){
  const m=first(mul(d,cells[5+i],cells[10+j],cells[15+k],cells[20+l]))
  hist[m]=(hist[m]??0)+1
  if(m===-1)assert.ok(['0000','3142'].includes([i,j,k,l].join('')))
}
assert.deepEqual(hist,{'-1':2,5:500,8:100,10:20,22:3})
console.log('First nonzero coordinate for the 625 fixed-left-index products',hist)
