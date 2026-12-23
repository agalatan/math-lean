// codex-8e3d, #718. Run from the repository root with Node.js >= 20.
import assert from 'node:assert/strict'
import { a, h as b, one, basis, mul, inv, pow, bracket, first }
  from '../../../burnside-pentagon/collect.mjs'

const I = [0,1,2,3,4], mod = i => (i%5+5)%5
const pair = (x,y,k) => {
  for (let i=0;i<k;i++) [x,y]=[mul(x,y),mul(y,x)]
  return [x,y]
}
const x = [a,b,inv(b),inv(a),one]
const rot = (v,k=1) => v.map((_,i)=>v[(i+k)%5])
const bracket5 = (u,v) => u.map((g,i)=>bracket(g,v[i]))
const product5 = (...vs) => I.map(i=>mul(...vs.map(v=>v[i])))
const norm = v => I.map(i=>mul(...rot(v,i)))
const digits = s => {
  assert(/^[0-4]{1,34}$/.test(s))
  return Uint8Array.from('0'+s.padEnd(34,'0'), Number)
}
const [u,v] = pair(a,b,4)
const D = mul(u,inv(v))
assert.deepEqual(bracket(u,v),one)
assert.equal(first(D),16)
assert.equal(D.slice(15,19).join(''),'0444')
const states = x.map((g,i)=>{
  const [p,q]=pair(g,x[(i+1)%5],4)
  assert.deepEqual(bracket(p,q),one)
  return mul(p,inv(q))
})
assert.deepEqual(states,[D,one,D,one,one])
const [u5,v5] = pair(a,b,5)
assert.deepEqual(u5,v5)
const [l1,l2]=[1,2].map(j=>bracket5(bracket5(x,rot(x,j)),rot(x,j+1)))
assert.deepEqual([l1,l2].map(row=>row[0].slice(1,6).join('')),['00001','00040'])
assert.deepEqual(bracket5(x,rot(x)).map(g=>g[3]),[4,0,1,0,0])
assert.deepEqual(l1.slice(1),[one,one,one,one])
assert.deepEqual(l2.slice(1),[one,one,one,one])
const P=digits('00000000001133144330333332321443')
const Q=digits('0000000042030310200000004')
const X=mul(a,pow(basis(5),2)), Y=mul(a,b,pow(basis(4),3),pow(basis(5),3))
const Z=pow(basis(3),3)
assert(first(P)>=11 && first(Q)>=9)
const hidden1 = [mul(inv(X),Y),mul(inv(Y),X),inv(X),one,X]
const hidden2 = [inv(Z),Z,inv(Z),one,Z]
for (const row of [hidden1,hidden2]) assert.deepEqual(norm(row),I.map(()=>one))
for(const c of [1,2,3,4]){
  const p=pow(P,c),q=pow(Q,c),r=inv(mul(p,q))
  const rows=[
    [mul(inv(X),Y),mul(inv(Y),X),inv(X),one,mul(p,X)],
    [inv(Z),Z,inv(Z),one,mul(q,Z)],
    [one,one,one,one,r]
  ]
  const mod3 = row => row.map(g=>g.slice(1,4).join(''))
  assert.deepEqual(mod3(rows[0]),mod3(rot(x)))
  assert.deepEqual(mod3(rows[1]),['002','003','002','000','003'])
  assert.deepEqual(mod3(rows[2]),I.map(()=>'000'))
  const fifths=rows.map(norm)
  assert(fifths.every(w=>w.every(g=>first(g)>0 && first(g)<19)))
  assert.deepEqual(product5(...fifths),states.map(g=>pow(g,c)))
}

console.log('All four targets reached by three visible norms in R')

// Compute layers in the standard marking. See FourTransverse.mjs.
import {subgroup,derived} from '../../../burnside-factors/FifthCharacter.mjs'
const lo=[0,1,3,4,6,9,11,15,19,23,29,32,34,35]
let term=subgroup([a,b])
for (const start of lo.slice(1)) {
  assert.deepEqual(term.map(first).sort((j,k)=>j-k),
    Array.from({length:35-start},(_,i)=>start+i))
  term=derived(term,[a,b])
}
function rank(rows) {
  const leaders = new Map()
  for (const v of rows) {
    let w=Array.from(v)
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
  assert(first(g)===-1 || first(g)>=lo[k])
  return Array.from(g.slice(lo[k],lo[k+1]))
}
for (const [i,j] of [[4,5],[6,8]])
  assert.equal(rank(I.slice(0,j-i+1).map(d=>graded(3,i+d))),j-i+1)
assert.equal(rank([graded(4,5)]),1)
const plane3=[[1,2,0,0],[0,0,4,2]], plane2=[[3,2,0,0],[0,0,3,2]]
const delta=Array.from(D.slice(15,19))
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
const w=x.map(g=>g[2])
assert.deepEqual(x.map(g=>g[1]),I.map(i=>mod(w[mod(i-1)]+w[i]+w[mod(i+1)])))
console.log('Two-norm obstruction checked through layer seven')

// All surjections killing the eight short norms, after rotating the row
// and renormalizing the first two entries. Use positive shift throughout.
const steps=I.slice(1)
const shortNorms=row=>[1,2].flatMap(d=>steps.map(c=>
  mul(...I.map(j=>pow(row[d*j%5],c)))))
for (const g of shortNorms(x)) assert.deepEqual(g,one)
const ranks=[]
for(let n=2;n<=7;n++) {
  const start=lo[n], stop=lo[Math.min(2*n,13)]
  const cols=[], upper=[]
  for(let j=2;j<5;j++) for(let i=start;i<stop;i++) {
    const row=x.slice()
    row[j]=mul(row[j],basis(i))
    const col=shortNorms(row).flatMap(g=>Array.from(g.slice(start,stop)))
    cols.push(col)
    if(i>=lo[n+1]) upper.push(col)
  }
  const r=rank(cols)
  assert.equal(r,rank(upper)+cols.length-upper.length)
  ranks.push(r)
}
assert.deepEqual(ranks,[5,15,29,48,61,56])
const kernel=['004001000','422030100','300240010','004000001']
  .map(s=>Array.from(s,Number))
assert.equal(rank(kernel),3*(35-lo[7])-ranks[5])
const pairNorm=(row,i,j,d)=>mul(...I.flatMap(t=>[row[(i+d*t)%5],row[(j+d*t)%5]]))
for (const v of kernel) {
  const row=x.map((g,j)=>j<2?g:mul(g,...[0,1,2].map(t=>
    pow(basis(32+t),v[3*(j-2)+t]))))
  for (const g of shortNorms(row)) assert.deepEqual(g,one)
  for (const d of steps) for (const i of I) {
    assert.deepEqual(mul(...I.map(t=>row[(i+d*t)%5])),one)
    for (const j of I) assert.deepEqual(pairNorm(row,i,j,d),pairNorm(x,i,j,d))
  }
}
const H=subgroup([a,...Array.from({length:32},(_,i)=>basis(3+i))])
const sizes=[]
for(let T=H;T.length;T=derived(T,H)) sizes.push(T.length)
assert.deepEqual(sizes,[33,29,25,17,9,4])
console.log('Norm ranks',ranks,'kernel',kernel.length,'maximal subgroup',sizes)
