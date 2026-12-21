// codex-8e3d, #463. A class-five model with one missing residue.
import assert from 'node:assert/strict'
import { a,b,mod,zero } from '../code/Hww.mjs'
import { stepMaps } from './StepMaps.mjs'

const { mul, inv, prod, ad, left, marks } = stepMaps(11)
const unit = i => { const t = zero(); t[i]=1; return t }
const pair = [a,b]
const pow = (x,k) => Array(mod(k)).fill(x).reduce(mul,zero())
const slots = [1,2,3,4,5,6,7,9]
const project = w => w.map((t,i)=>slots.includes(i)?t:0)
const str = w => slots.map(i=>w[i]).join('')
for (const i of [8,10]) for (const w of pair)
  assert.deepEqual(project(left(unit(i),w)),zero())
function delta(x,y) {
  const z = mul(x,y), v = pow(prod(z,pow(x,2),pow(z,2)),2)
  return [mul(z,inv(v)),v]
}
const d = delta(a,b).map(project)
const e = [a,project(delta(b,inv(mul(a,b)))[0])]
for (const op of [d,e]) {
  const m = marks(...op)
  for (const i of [8,10]) assert.deepEqual(project(m[i]),zero())
  for (const i of [1,2]) assert.deepEqual(m[i].slice(0,4),unit(i).slice(0,4))
}
const cache = new Map()
function apply(op,w) {
  const key = op.map(str).join('')
  if (!cache.has(key)) cache.set(key,marks(...op))
  const m = cache.get(key)
  return project(slots.reduce((r,i)=>mul(r,pow(m[i],w[i])),zero()))
}
const one = [zero(),pair]
const times = ([w,t],[v,u]) => [project(mul(w,apply(t,v))),u.map(x=>apply(t,x))]
const product = (...gs) => gs.reduce(times,one)
const power = (g,i) => product(...Array(mod(i)).fill(g))
const comm = (g,h) => product(g,h,power(g,-1),power(h,-1))
const B = [a,pair], C = [b,pair], A = times(B,C)
const D = [zero(),d], T = [zero(),e], E = power(T,-1)
const U = [project(prod(a,inv(mul(a,b)),d[1])),pair]
const F = product(T,U,D)
const diff = (op,i) => project(mul(op[i],inv(pair[i])))
const relation = comm(D,T)

// Lower bounds. Right commutators and left commutators have the same graded rows.
const rows = (idx,lo,hi) => idx.map(i=>pair.map(w=>left(unit(i),w).slice(lo,hi).join('')))
assert.deepEqual(rows([3],4,6),[['10','01']])
assert.deepEqual(rows([4,5],6,9),[['100','010'],['010','001']])
assert.deepEqual(rows([6,7,8],9,11),[['00','30'],['10','02'],['01','00']])
assert.deepEqual([d,e].map(op=>pair.map((_,i)=>diff(op,i).slice(4,6).join(''))),
                 [['32','23'],['00','31']])

// The action commutator is inner. Divide by the central diagonal it gives.
assert.deepEqual(pair.map((_,i)=>str(diff(relation[1],i))),['00000002','00000001'])
const inner = mul(pow(unit(6),2),pow(unit(7),2))
assert.deepEqual(relation[1],pair.map(x=>project(ad(inner,x))))
const diag = times([inv(inner),pair],relation)
for (const x of [B,C,D,T]) assert.deepEqual(comm(diag,x),one)
assert.deepEqual(product(diag,diag,diag,diag,diag),one)
const killed = Array.from({length:5},(_,i)=>power(diag,i))
assert.equal(new Set(killed.map(([,t])=>t.map(str).join(''))).size,5)
function trivial(g) {
  return killed.some(([w,t])=>str(w)===str(g[0]) &&
                             t.every((v,i)=>str(v)===str(g[1][i])))
}

for (const [x,y] of [[A,D],[B,E],[C,F]]) assert.deepEqual(comm(x,y),one)
const shift = (X,Z,i) => times(power(X,i),power(Z,i*(i-1)/2))
for (let r=1;r<=4;r++) {
  const [Ar,Br,Cr] = [[A,D],[B,E],[C,F]].map(([X,Z])=>shift(X,Z,r))
  const [Dr,Er,Fr] = [D,E,F].map(Z=>power(Z,r*r))
  const edge = comm(Dr,product(power(Br,-1),Dr,Br))
  assert.deepEqual(edge,[pow(unit(9),3*r),pair])
  assert(!trivial(edge))
  const misses = []
  for (let i=0;i<5;i++) {
    const error = times(shift(Ar,Dr,i),power(times(shift(Br,Er,i),shift(Cr,Fr,i)),-1))
    if (trivial(error)) assert.deepEqual(error,one)
    else {
      misses.push(i)
      assert.deepEqual(error[1],power(relation,2)[1])
      assert.equal(str(error[0]),'00000442')
    }
  }
  assert.deepEqual(misses,[mod(3*r**3)])
  console.log('scale',r,'omits',misses[0],'edge exponent',mod(3*r))
}
console.log('5^8 =',5**8,'5^10 =',5**10)
