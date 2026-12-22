// codex-8e3d · #550. Four transverse powers for the reflected midpoint norm.
// Run node research/burnside-5/code/shear/midpoint-four.mjs from the repository root.
import assert from 'node:assert/strict'
import { a as x, h as y, basis, bracket, extend, first, inv, mul, pow }
  from '../../../burnside-pentagon/collect.mjs'

const I = [0,1,2,3,4], mod = n => (n%5+5)%5
const plus = (v,w,t=1) => v.map((a,i) => mod(a+t*w[i]))
function rank(rows) {
  const basis = []
  for (let v of rows) {
    for (let i=0; i<v.length; ++i) if (v[i]) {
      if (basis[i]) v = plus(v,basis[i],-v[i])
      else {
        const c = v[i]**3
        basis[i] = v.map(a => mod(a*c))
        break
      }
    }
  }
  return basis.filter(Boolean).length
}

// Weights from singleton commutator rows give the lower bound on
// membership in the lower central series. All bracket rows give the reverse.
const wt = extend(1,1,(i,j) => i+j)
const start = [0,1,3,4,6,9,11,15]
for (let d=1; d<=6; ++d)
  for (let i=start[d]; i<start[d+1]; ++i) assert.equal(wt[i],d)
assert.ok(wt.slice(15).every(d => d>=7))
for (let i=1; i<=34; ++i) for (let j=1; j<i; ++j) {
  const z = bracket(basis(i),basis(j))
  assert.ok(z.every((n,k) => !n || wt[k]>=wt[i]+wt[j]))
}
const layer = (g,d) => Array.from(g.slice(start[d],start[d+1]))
const br = (i,j) => layer(bracket(basis(i),basis(j)),wt[i]+wt[j])
for (const range of [[1,2],[4,5]]) assert.equal(rank(range.map(i => br(3,i))),2)
// No nonzero vector in L_3 commutes with any nonzero vector in L_1.
for (const i of I) for (const j of I) if (i || j) {
  const z = mul(pow(basis(4),i),pow(basis(5),j))
  assert.equal(rank([x,y].map(g => layer(bracket(z,g),4))),2)
}

// For p outside gamma_2 we also need the kernel dimensions on L_1,...,L_4.
for (const i of I) for (const j of I) if (i || j) {
  const p = mul(pow(x,i),pow(y,j))
  const ranks = [1,2,3,4].map(d => rank(Array.from({length:start[d+1]-start[d]},
    (_,k) => layer(bracket(p,basis(start[d]+k)),d+1))))
  assert.deepEqual(ranks,[1,1,2,2])
}

const by = (a,b) => mul(inv(b),a,b)
const m = (u,v) => mul(pow(mul(u,inv(v)),2),u)
const f = (a,b) => m(mul(inv(b),a),mul(b,inv(a)))

// Six assignments of the five abelian vectors, one pair of digits per mark.
const tests = [
  ['10','01','41','10','43'],
  ['10','01','32','22','40'],
  ['10','01','10','11','23'],
  ['10','01','23','04','22'],
  ['10','01','42','12','40'],
  ['10','01','41','10','21']
]
function values(test) {
  const marks = test.map(([a,b]) => mul(pow(x,+a),pow(y,+b)))
  const z = i => marks[i%5]
  return I.map(j => I.map(l => {
    const A = inv(f(z(l+j+1),z(l+j+2))), B = f(z(l+j),z(l+j+1))
    const q = mul(...I.map(i => {
      const term = mul(by(A,pow(z(l+j+1),mod(-i))),B)
      const p = mul(...I.slice(0,j+1).reverse().map(t => pow(z(l+t),mod(-i))))
      return by(term,p)
    }))
    assert.ok(first(q) === -1 || first(q) >= 11)
    return layer(q,6)
  }))
}

let left = Array.from({length:5**5-1},(_,n) =>
  I.map(i => Math.floor((n+1)/5**i)%5)).filter(v => v.find(x => x) === 1)
const counts = [left.length]
for (const test of tests) {
  const all = values(test)
  left = left.filter(v => {
    const rows = I.map(l => I.reduce((r,j) => plus(r,all[j][l],v[j]),[0,0,0,0]))
    return rank(rows.map((r,l) => plus(r,rows[(l+1)%5],-1))) < 4
  })
  counts.push(left.length)
}
assert.deepEqual(counts,[781,191,45,15,4,1,0])
console.log('Directions still lacking a rank-four witness:',counts.join(' -> '))
