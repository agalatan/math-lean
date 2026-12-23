// codex-2f29. Special line of RankCells.md.
// Reflected row of AdjacentNorms.mjs and layer test of tm-three.mjs.
import assert from 'node:assert/strict'
import {a,h,one,inv,mul,basis,bracket,first} from '../burnside-pentagon/collect.mjs'

const mod = i => (i%5+5)%5
const identity = [Array(5).fill(one),0]
const U = [[a,h,inv(h),inv(a),one],0], V = [identity[0],4]
function product(...factors) {
  let [v,d]=identity
  for (const [w,e] of factors) {
    v=v.map((g,i)=>mul(g,w[mod(i+d)]))
    d=mod(d+e)
  }
  return [v,d]
}
const x=product(V,U,V), y=V
for(const g of [x,y]) assert.deepEqual(product(g,g,g,g,g),identity)
const images={a:x,b:y,A:product(x,x,x,x),B:product(y,y,y,y)}
const H='ababbAABAAbbabaababbAABAAbbabaababbAAbbabaBBaabaaBBabaabaBBaabaaBBabaabaBBaaBB'
const [row,step]=product(...Array.from(H,c=>images[c]))
assert.equal(step,0)
const D=row[1]
assert.deepEqual(row,[one,D,D,one,one])
assert.equal(first(D),15)
const delta=Array.from(D.slice(15,19))
assert.deepEqual(delta,[1,1,2,4])
console.log('H has coordinates 1,D,D,1,1 with D leading in layer seven at 1124.')

// Verify the layer tests in section 1 of TMTHREE.md at this new delta.
const lo=[0,1,3,4,6,9,11,15,19]
function rank(rows) {
  const leaders = new Map()
  for (let w of rows) {
    for (let i=0;i<w.length;i++) if (w[i]) {
      if (leaders.has(i)) w=w.map((t,j)=>mod(t-w[i]*leaders.get(i)[j]))
      else {
        leaders.set(i,w.map(t=>mod(t*[0,1,3,2,4][w[i]])))
        break
      }
    }
  }
  return leaders.size
}
function graded(i,j) {
  const g=bracket(basis(i),basis(j))
  const k=[i,j].reduce((s,t)=>s+lo.filter(v=>v<=t).length-1,0)
  assert(k<=7 && (first(g)===-1 || first(g)>=lo[k]))
  return Array.from(g.slice(lo[k],lo[k+1]))
}
for (const [i,j] of [[4,5],[6,8]])
  assert.equal(rank(Array.from({length:j-i+1},(_,d)=>graded(3,i+d))),j-i+1)
assert.equal(rank([graded(4,5)]),1)
const plane3=[[1,2,0,0],[0,0,4,2]], plane2=[[3,2,0,0],[0,0,3,2]]
for (const L of [plane2,plane3]) assert.equal(rank([...L,delta]),3)
assert.equal(rank([...plane2,graded(3,9),graded(3,10)]),2)
for (const i of [4,5]) for (const j of [6,7,8])
  assert.equal(rank([...plane3,graded(i,j)]),2)
for (let d=2;d<=6;d++) {
  const rows=[]
  for(let i=lo[d];i<lo[d+1];i++) rows.push([...graded(i,1),...graded(i,2)])
  if (d===6) {
    const zero=[0,0,0,0]
    rows.push([...delta,...zero],[...zero,...delta])
  }
  assert.equal(rank(rows),rows.length)
}
console.log('Two-factor obstruction checked through layer seven.')
