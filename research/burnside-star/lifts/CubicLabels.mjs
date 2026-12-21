// research/burnside-star/lifts/CubicLabels.mjs
// codex-2127, research only. P and C by author only, external to Lean. Run node CubicLabels.mjs.
import assert from 'node:assert/strict'
const mod=x=>(x%5+5)%5, recip=[0,1,3,2,4]
const pivots=[]
function insert(row){
  for(let j=0;j<row.length;j++)if(row[j]){
    if(!pivots[j]){pivots[j]=row.map(x=>x*recip[row[j]]%5);return true}
    const v=5-row[j]
    for(let i=j;i<row.length;i++)row[i]=(row[i]+pivots[j][i]*v)%5
  }
  return false
}
import { roots, word } from './LabelSeed.mjs'
assert.deepEqual(word("BAba"),[0,0,1,3,3])
const m=Array.from({length:5},()=>Array(6).fill(0))
const z0=[0,0,0],U=Array.from({length:6},()=>[0,0]),H=U.map(()=>[0,0])
for(const w of roots){
  const [x,y,z,u,v]=word(w),s=x||y
  if(!s){
    for(const [i,t] of [z,u,v].entries())z0[i]=mod(z0[i]+t)
    continue
  }
  const h=z*recip[s]%5,t=x?y*recip[x]%5:5
  for(let i=0;i<5;i++)m[i][t]=mod(m[i][t]+s*h**i)
  for(const [i,k] of [u,v].entries()){
    U[t][i]=mod(U[t][i]+k)
    H[t][i]=mod(H[t][i]+h*k)
  }
}
assert.deepEqual(z0,[0,3,4])
assert.deepEqual(m.map(x=>x.join('')),['000000','000000','413022','044023','034121'])
assert.deepEqual(U,Array.from({length:6},()=>[2,1]))
assert.equal(H.map(x=>x[0]).join(''),'241302')
assert.equal(H.map(x=>x[1]).join(''),'031423')
console.log("35-root identity and cubic log totals verified.")
const vec=(n,fn)=>Array.from({length:n},(_,i)=>mod(fn(i)))
const add=(x,y,n=1)=>vec(x.length,i=>x[i]+n*y[i])
const prod=(x,y)=>x.flatMap(a=>y.map(b=>a*b%5))
const comm=(x,y)=>add(prod(x,y),prod(y,x),-1)
// With repeated arguments this symmetrization is a unit multiple of the word sum.
function sym(...L){
 let cache=new Map()
 function f(n){
   if(n===0)return [1]
   if(cache.has(n))return cache.get(n)
   let r
   for(let i=0;i<5;i++)if(n>>i&1){
     let a=prod(L[i],f(n^(1<<i)))
     r=r?add(r,a):a
   }
   cache.set(n,r)
   return r
 }
 return f(31)
}
const A=[1,0],B=[0,1],C=comm(B,A),D=comm(C,A),E=comm(C,B)
const G=[comm(D,A),comm(D,B),comm(E,B)]
const xyz=[A,...[1,2,3,4].map(t=>[1,t]),B]
function rank(rows){
  pivots.length=0
  for(const r of rows)insert(r.slice())
  return pivots.filter(Boolean).length
}
const r6=xyz.map(X=>sym(X,X,X,X,C))
const r7=xyz.flatMap(X=>[sym(X,X,X,C,C),sym(X,X,X,X,D),sym(X,X,X,X,E)])
const r8a=xyz.flatMap(X=>G.map(Y=>sym(X,X,X,X,Y)))
const r8b=xyz.flatMap(X=>[sym(X,X,C,C,C),sym(X,X,X,C,D),sym(X,X,X,C,E)])
const ranks=[rank(r6),rank(r7),rank(r8a),rank([...r8a,...r8b])]
assert.deepEqual(ranks,[5,14,15,26])
console.log('Symmetrization ranks',...ranks)
