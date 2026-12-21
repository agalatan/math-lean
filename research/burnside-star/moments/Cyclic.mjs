// research/burnside-star/moments/Cyclic.mjs
// codex-2127 · #223. Exact replay for Cyclic.md.
import assert from 'node:assert/strict'
import { roots } from '../lifts/LabelSeed.mjs'

const k = [0,1,2,3,4], inv = [0,1,3,2,4]
const mod = n => ((n%5)+5)%5
const triples = k.flatMap(h => k.flatMap(z => k.map(t => [h,z,t])))
const zero = n => Array(n).fill(0)
const plus = (x,y) => x.map((a,i) => mod(a+y[i]))
const times = (x,y) => x.map((_,i) => mod(x.slice(0,i+1).reduce((a,c,j) => a+c*y[i-j],0)))
const scale = (x,n) => x.map(a => mod(a*n))
const one = [1,0,0,0]

function space() {
  const basis = []
  let rank = 0
  return {
    add(row) {
      let v = row.slice()
      for (let j=0;j<v.length;j++) if (v[j]) {
        if (!basis[j]) {
          basis[j] = scale(v,inv[v[j]])
          rank++
          break
        }
        v = plus(v,scale(basis[j],-v[j]))
      }
    },
    rank: () => rank,
  }
}

// Raw moments of the signed a-edges in a horizontal root.
function read(w) {
  let h = 0, v = zero(4)
  for (const c of w) {
    if (c === 'b') h++
    else if (c === 'B') h--
    else v = plus(v,scale([1,h,h*h,h**3],c === 'a'?1:-1))
  }
  return mod(h) === 0 ? v : null
}

// Return the 35 monomials containing x or all 56 when minimum is zero.
function tensor([x,y,z,t],minimum=1) {
  const v = []
  for (let i=minimum;i<=5;i++) for (let j=0;j<=5-i;j++) for (let l=0;l<=5-i-j;l++)
    v.push(mod(x**i*y**j*z**l*t**(5-i-j-l)))
  assert.equal(v.length,minimum?35:56)
  return v
}

// A, B obtained by division in k[tau]/tau^4.
function residual(v) {
  const x = v[0]
  if (!x) return zero(8)
  const [,h,z,t] = scale(v,inv[x])
  const m = mod(t-3*h*z+2*h**3)
  const denominator = [1,mod(-h),mod(3*z),mod(-t)]
  const a = scale([1,h,h*h-3*z,h**3-h*z+t],x)
  assert.deepEqual(times(denominator,a),scale(one,x))
  return [...a,...scale(a,m)]
}

// Verify the simultaneous linear projection on all 625 inputs.
function polynomial([x,y,z,t]) {
  return [
    x**5,
    x**4*y,
    x**3*y*y-3*x**4*z,
    x*x*y**3-x**3*y*z+x**4*t,
    x**4*t-3*x**3*y*z+2*x*x*y**3,
    x**3*y*t-3*x*x*y*y*z+2*x*y**4,
    2*x**4*y+2*x**3*z*t+x*x*y*y*t+4*x*x*y*z*z+x*y**3*z,
    3*(4*x**3*y*y+2*x**3*t*t+2*x*x*y*z*t+x*y**3*t+x*y*y*z*z),
  ].map(mod)
}

const full = space(), test = space()
for (const x of k) for (const triple of triples) {
  const v = [x,...triple]
  full.add(tensor(v))
  test.add(residual(v))
  assert.deepEqual(polynomial(v),residual(v))
}
assert.equal(full.rank(),35)
assert.equal(test.rank(),8)

// Replace b by b^r and a by any translation with raw moments (1,i,j,l).
function act([x,y,z,t],r,[i,j,l]) {
  return [x,r*y+i*x,r*r*z+2*r*y*i+j*x,r**3*t+3*r*r*z*i+3*r*y*j+l*x].map(mod)
}
const seed = roots.map(read).filter(Boolean)
const orbit = space(), ranks = [], extended = space(), extendedRanks = []
for (const r of [1,2]) {
  for (const triple of triples) {
    const row = seed.map(v => act(v,r,triple))
    assert.deepEqual(row.map(residual).reduce(plus,zero(8)),zero(8))
    assert.deepEqual(row.reduce(plus,zero(4)),zero(4))
    extended.add(row.map(allTensors).reduce(plus,zero(56)))
    orbit.add(row.map(v=>tensor(v)).reduce(plus,zero(35)))
  }
  extendedRanks.push(extended.rank())
  ranks.push(orbit.rank())
}
assert.deepEqual(ranks,[26,27])
console.log('Cyclic cover: tensor rank 35, residual rank 8, 625 projection checks.')
console.log('Literal identities: cumulative seed ranks 26 and 27, all 250 rows in the kernel.')

// Keep the zero-vector roots and use all degree-five monomials.
function allTensors(v) { return tensor(v,0) }
assert.deepEqual(extendedRanks,[39,41])
console.log('Full cyclic seed ranks:',extendedRanks)
const ambient = space(), ker = space()
const inputs = k.flatMap(x => triples.map(w => [x,...w]))
const axes = one.map((_,i) => one.map((_,j) => +(i===j)))
function linearDefect(f,v) {
  return v.reduce((row,c,i) => plus(row,scale(f(axes[i]),-c)), f(v))
}
for (const v of inputs) {
  ambient.add(allTensors(v))
  ker.add(linearDefect(allTensors,v))
}
assert.equal(ambient.rank(),56)
assert.equal(ker.rank(),52)
for (const w of [[1,1,1],[0,1,0],[0,0,1]]) {
  const diff = v => plus(allTensors(act(v,1,w)),scale(allTensors(v),-1))
  for (const v of inputs) extended.add(linearDefect(diff,v))
}
assert.equal(extended.rank(),50)
console.log('Full rank 56, integral kernel 52, seed plus augmentation differences 50.')
