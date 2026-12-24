// codex-8e3d, #803. Right coset supports of the 68 syllable boundaries.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {a,h as b,basis,one,first,inv,mul,pow} from '../../../burnside-pentagon/collect.mjs'

// Verify the lower central weights used in the two wreath calculations.
const rows=JSON.parse(readFileSync(new URL('../../../burnside-pentagon/hww.json',import.meta.url)))
const weight=[0,1,1]
for(let k=3;k<=34;k++){
  const [[i,j]]=rows.find(([,r])=>r.length===1 && r[0]===k)
  weight[k]=weight[i]+weight[j]
}
for(const [[i,j],tail] of rows)for(const k of tail)assert(weight[k]>=weight[i]+weight[j])
assert.deepEqual([1,2,3,4,5,6,7,8,9].map(w=>weight.indexOf(w)),[1,3,4,6,9,11,15,19,23])

const w='AbabAbaBABBabbAbaBBABBaBAbaBBAbbaBBAbbaBABaBBAbbaBBAbbabbAbabABBaBBAbbaBBAbaBABBaBBABBaB'
const L=w.match(/(.)\1*/g)
assert.equal(L.length,68)
let g=one
const P=L.map((s,i)=>{
  assert.equal(s[0].toLowerCase(),i%2?'b':'a')
  const p=g
  g=mul(g,pow(({a,b,A:inv(a),B:inv(b)})[s[0]],s.length))
  return p
})
assert.equal(first(g),-1)
const conjugate=(p,x)=>mul(p,x,inv(p))
const B=[]
for(let j=34;j>=6;j--){
  const V=P.map((p,i)=>{
    const v=conjugate(p,basis(j))
    assert(first(v)>=6)
    // v^2 = 2v + f(v,v). Linear coordinates v - f(v,v)/2.
    const u=mul(v,v)
    return [...v].map((e,l)=>(2*e+2*u[l])*(i%2?1:4)%5)
  })
  for(let k=6;k<=34;k++){
    let c=V.map(v=>v[k])
    for(let i=0;i<68;i++)if(c[i]){
      if(!B[i]){
        B[i]=c.map(x=>x*[0,1,3,2,4][c[i]]%5)
        break
      }
      c=c.map((x,h)=>(x+(5-c[i])*B[i][h])%5)
    }
  }
}
let S=[]
const x=Array(68).fill(0)
function rec(k){
  if(k<0){S.push(x.slice());return}
  if(B[k]){
    let z=0
    for(let j=k+1;j<68;j++)z+=B[k][j]*x[j]
    x[k]=(5-z%5)%5
    if(x[k]<2)rec(k-1)
    return
  }
  for(x[k] of [0,1])rec(k-1)
}
rec(67)
const counts=[B.filter(Boolean).length,S.length]
for(const r of [a,b]){
  const V=P.map((p,i)=>conjugate(p,i%2?r:inv(r)))
  S=S.filter(s=>first(mul(one,...V.filter((_,i)=>s[i])))===-1)
  counts.push(S.length)
}
assert.deepEqual(counts,[42,616,58,4])
assert.deepEqual(S.map(s=>s.join('')).sort(),['0000','0110','1001','1111'].map(s=>s.repeat(17)))
const X=mul(one,...L.filter((_,i)=>i%2).map((s,j)=>pow(j%2?a:b,s.length*(s[0]==='b'?1:4)%5)))
assert.deepEqual([first(X),X[19]],[19,2])
console.log('rank, supports, tests',counts,'final pivot',first(X),X[19])
