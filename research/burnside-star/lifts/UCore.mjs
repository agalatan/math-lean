// research/burnside-star/lifts/UCore.mjs
// Run node UCore.mjs from this directory.
// Uses Burnside-Lines, section Order five in the finite extension,
// for the weight bases and identification with the graded Lie algebra.
import assert from 'node:assert/strict'
import { mod,times,mul,inv,power,a,b } from '../code/Hww.mjs'
const I=[0,1,2,3,4], E=I.map(i=>I.map(j=>Number(i===j)))
// Represent g s^r by (r, (s^j g s^-j)_{j in F_5}).
const mulExt=([r,x],[q,y])=>[mod(r+q),times(5,j=>mul(x[j],y[mod(j+r)]))]
const invExt=([r,x])=>[mod(-r),times(5,j=>inv(x[mod(j-r)]))]
const comm=(x,y)=>mulExt(invExt(mulExt(y,x)),mulExt(x,y))
const u=i=>[1,times(5,j=>mul(power(mul(a,power(b,-j)),-i),power(mul(a,power(b,-j-1)),i)))]
const p=I.map(u)
const weight4=[14,17,18,20,21,24,25,29]
const B=I.map(i=>I.map(j=>comm(p[i],p[j])))
const C=I.map(i=>I.map(j=>I.map(k=>comm(B[i][j],p[k]))))
const T=I.map(i=>I.map(j=>I.map(k=>I.map(l=>{
  const [r,t]=comm(C[i][j][k],p[l])
  assert.equal(r,0)
  return weight4.map(n=>t[0][n])
}))))
const linear=(c,V)=>V[0].map((_,j)=>mod(V.reduce((s,v,i)=>s+c[i]*v[j],0)))
const t=(v,w,x,y)=>linear(v,I.map(i=>linear(w,I.map(j=>linear(x,I.map(k=>linear(y,T[i][j][k])))))))
function rank(rows){
  const piv=new Map()
  for(let row of rows){
    for(let i=0;i<row.length;i++) if(row[i]){
      if(!piv.has(i)){
        piv.set(i,row.map(x=>mod(x*row[i]**3)))
        break
      }
      row=row.map((x,j)=>mod(x-row[i]*piv.get(i)[j]))
    }
  }
  return piv.size
}

const lines=times(3125,h=>I.map(j=>Math.floor(h/5**j)%5)).filter(v=>v.find(Boolean)===1)
assert.equal(lines.length,781)
const rays=[]
for(const v of lines){
  const rows=I.flatMap(j=>I.flatMap(k=>I.map(l=>linear(v,I.map(i=>T[i][j][k][l])))))
  const r=rank(rows)
  rays.push(r)
}
assert.ok(rays.every(r=>r===8))
console.log('All 781 projective rays span weight four by further bracketing.')

const W=[]
for(let i=0;i<5;i++) for(let j=i+1;j<5;j++)for(let d=0;d<5**(7-i-j);d++){
  let h=d
  const xy=[i,j].map(q=>I.map(r=>{
    if(r===q)return 1
    if(r<q||r===j)return 0
    const a=h%5
    h=(h-a)/5
    return a
  }))
  W.push(xy)
}
assert.equal(W.length,20306)
const low=[0,0,0,0]
const coordinates=[5,7,9,11]
const B2=B.map(q=>q.map(([r,g])=>coordinates.map(n=>g[0][n])))
for(const [x,y] of W) {
 const b=linear(x,I.map(i=>linear(y,B2[i])))
 if(!b.some(Boolean)){low[0]++;continue}
 const values=[t(x,y,x,x),t(x,y,x,y),t(x,y,y,y)]
 const r=rank(values)
 assert.ok(r>=1)
 low[r]++
}

assert.deepEqual(low,[51,35,365,19855])
console.log('Plane ranks at weight four:',low,'with zero iff commuting at weight two.')
const pair=(v,w)=>linear(v,I.map(i=>linear(w,B2[i])))
const n=I.map(i=>linear([1,-1,1],[E[mod(i-1)],E[i],E[mod(i+1)]]))
const normalize=v=>v.map(r=>mod(r*v.find(Boolean)**3))
const nodes=[...E,...n]
const ranks=lines.filter(x=>rank(E.map(y=>pair(x,y)))<=2)
assert.deepEqual(ranks.map(String).sort(),nodes.map(x=>String(normalize(x))).sort())
const delta=E[2], X=[3,2,0,0,1]
const wedge=normalize(pair(delta,X)).join('')
const stabs=[]
for(const a of [1,2,3,4])for(const b of I){
  const ring=a===1||a===4?E:n
  const g=x=>linear(x,I.map(i=>ring[mod(a*i+b)]))
  if(normalize(pair(g(delta),g(X))).join('')===wedge)stabs.push([a,b])
}
assert.deepEqual(stabs,[[1,0]])
console.log('Ten nodes, trivial projective stabilizer of the star commutator among twenty candidates.')
