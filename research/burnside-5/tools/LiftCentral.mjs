// burnside-5/tools/LiftCentral.mjs
import assert from "node:assert/strict"
import { rows } from './hww.mjs'
const table=Array.from({length:35},()=>Array(35).fill([]))
for(const [[j,i],w] of rows)table[j][i]=w
function append(v,i){
  v[i]=(v[i]+1)%5
  let j=i+1
  while(j<=34&&(!v[j]||!table[j][i].length))j++
  if(j>34)return
  const t=v.slice()
  v.fill(0,j)
  for(;j<=34;j++)for(let r=0;r<t[j];r++){
    append(v,j)
    for(const z of table[j][i])append(v,z)
  }
}
function mul(...vs){
  const u=new Uint8Array(35),w=[]
  for(const v of vs)for(const i of v)append(u,i)
  for(let j=1;j<=34;j++)for(let i=0;i<u[j];i++)w.push(j)
  return w
}
const pow=(u,n)=>mul(...Array(n).fill(u)),inv=u=>pow(u,4)
const comm=(u,v)=>mul(inv(u),inv(v),u,v)
const brackets=(A,B)=>A.flatMap(u=>B.map(v=>comm(u,v)))
// Triangular row reduction with closure under commutators.
function basis(vs){
  const E=Array(35).fill(null)
  function add(w){
    while(w.length&&E[w[0]])w=mul(inv(E[w[0]]),w)
    if(!w.length)return
    E[w[0]]=w
    for(const r of E)if(r&&r!==w)add(comm(r,w))
  }
  vs.forEach(add)
  return E.filter(Boolean)
}
function sub(x,y){
  const arr=[[],x,y]
  for(let j=3;j<=34;j++){
    const [[p,q]]=rows.find(([,w])=>w.length===1&&w[0]===j)
    assert(p<j&&q<j)
    arr.push(comm(arr[p],arr[q]))
  }
  return w=>mul(...w.map(i=>arr[i]))
}
const x=[1],y=[2],X=inv(x),Y=inv(y)
const conj=(u,v)=>mul(inv(v),u,v), rt=w=>pow(w,3)
const eq=assert.deepEqual
const coord=(w,j)=>w.filter(k=>j===k).length
const pivots=V=>V.map(w=>w[0])
function fixedBasis(rows,f){
  let E=rows.slice()
  for(let n=1;n<=34;n++){
    const defect=w=>(coord(f(w),n)-coord(w,n)+5)%5
    const k=E.findLastIndex(w=>defect(w)!==0)
    if(k<0)continue
    for(let i=0;i<k;i++){
      const pivot=E[i][0]
      for(let j=0;defect(E[i]);j++){
        assert(j<4)
        E[i]=mul(E[i],E[k])
      }
      assert.equal(E[i][0],pivot)
    }
    E.splice(k,1)
  }
  for(const w of E)assert.deepEqual(f(w),w)
  return E
}
const E=Array.from({length:34},(_,n)=>[n+1])
const R=sub(pow(mul(Y,x,Y),2),pow(y,2)),J=sub(mul(Y,Y,X,X,y,X,X,Y,Y),Y),D=sub(mul(Y,X,X,y,X,X,Y),y)
function iterate(w,f,n){for(let j=0;j<n;j++)w=f(w);return w}
const eta=sub(iterate(x,R,25),iterate(y,R,25))
const rho=sub(X,Y)
const F=fixedBasis(E,R)
const A=fixedBasis(F,J)
const fixedByH=fixedBasis(F,w=>conj(w,y))
const G=fixedBasis(E,eta)
const H=fixedBasis(G,J)
for(const v of [x,y]){
  eq(eta(eta(v)),rho(v))
  eq(J(eta(v)),eta(J(v)))
  eq(D(R(R(v))),rho(v))
  eq(J(R(J(R(v)))),rho(v))
}
eq(pivots(F),[20,22,34])
eq(pivots(A),[20,34])
eq(pivots(fixedByH),[34])
eq(pivots(G),[6,7,8,19,20,21,22,34])
eq(pivots(H),[7,20,21,34])
for(const V of [F,H]){
  for(const v of V)for(const w of V)eq(comm(v,w),[])
  console.log("Commuting fixed pivots",pivots(V))
}
for(const v of F)eq(D(v),v)
for(const v of fixedByH)eq(J(v),v)
