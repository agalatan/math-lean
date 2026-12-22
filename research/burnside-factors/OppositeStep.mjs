// codex-8e3d, #536 and #522. See OppositeStep.md.
import assert from 'node:assert/strict'
import {a,h as b,mul,inv,pow,bracket as comm,first,basis,extend,apply}
  from '../burnside-pentagon/collect.mjs'
import {subgroup as S,derived as D} from './FifthCharacter.mjs'

const cj=(x,y)=>mul(inv(y),x,y)
const W=(x,y,r)=>{
  const t=cj(pow(x,r),pow(y,2)), v=cj(pow(x,r),pow(y,3))
  return mul(t,inv(v),inv(t),v)
}
const Z=(x,y,r)=>comm(x,cj(x,W(x,y,r)))
const f=(x,y,r)=>comm(x,W(x,cj(x,y),r))
const pivots=L=>L.map(first).sort((i,j)=>i-j)
const layer=z=>Array.from(z.slice(15,19))
const G=S([a,b])
assert.equal(G.length,34)
let term=G
for(const i of [3,4,6,9,11,15,19,23]) {
  term=D(term,[a,b])
  assert.deepEqual(pivots(term),Array.from({length:35-i},(_,j)=>i+j))
}
const normal=U=>S([...U,...D(U,[a,b])])
const tail=Array.from({length:16},(_,i)=>basis(19+i))
const X=normal([a])
const Y=S([a,...D([a],X)])
const E=D(Y,Y)
const M=[1,3,4,5,6,7,8,9,10].map(i=>extend(a,mul(b,basis(i))))
const c=comm(b,a), z=comm(comm(c,b),comm(c,a))
assert.deepEqual(layer(comm(z,a)),[1,2,0,0])
assert.deepEqual(layer(comm(z,b)),[0,0,4,2])
for(const r of [1,4]) {
  const d=f(a,b,r)
  assert.deepEqual([first(d),d[11],d[16],d[26],first(f(d,b,r))],[11,2,2,3,-1])
  assert.equal(first(Z(a,cj(a,b),r)),-1)
  const A=[]
  for(const [x,y] of [[a,b],[b,a]]) {
    A.push(Z(x,y,r),Z(x,cj(y,comm(y,x)),r),Z(pow(x,2),pow(y,2),r))
  }
  const N=normal(A)
  assert.deepEqual([first(A[0]),layer(A[0]),first(A[3]),layer(A[3])],
    [16,[0,3,0,0],17,[0,0,2,2]])
  assert.deepEqual(pivots(N),[16,17,20,23,24,25,26,27,28,29,30,31,32,33,34])
  assert.equal(S([...N,Z(a,b,5-r)]).length,N.length)
  const h=mul(basis(4),pow(basis(7),2),pow(basis(12),3),pow(basis(17),r===1?2:1))
  const H=S([...[1,6,9,10,11,13,15,16,18].map(basis),h,...tail])
  assert.equal(H.length,26)
  assert.equal(S([...H,...E,...M.flatMap(m=>H.map(t=>apply(m,t))),
    ...[1,2,3,4].map(j=>W(pow(a,j),pow(b,j),r))]).length,26)
  assert.equal(S([...H,W(a,b,5-r)]).length,27)
  console.log('sign',r===1?'+':'-', 'fixed coordinates 223, second iterate trivial,',
    '15 pivots, opposite Z killed, dimensions 10 and 11 through layer seven')
}
