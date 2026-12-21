// codex-8e3d, #452, #456, #459. The HWW labels and adjusted triangle maps.
import assert from 'node:assert/strict'
import { rows } from '../../burnside-5/tools/hww.mjs'
import { mod, mul as multiply, bracket as commutator } from '../code/Hww.mjs'

// The singleton definitions give the weights. Every tail respects them.
const wt = [0,1,1]
for (const [[j,i],list] of rows) {
  if (list.length === 1) {
    assert.equal(list[0],wt.length)
    wt.push(wt[j] + wt[i])
  }
}
assert.equal(wt.length,35)
for (const [[j,i],list] of rows)
  for (const k of list) assert(wt[k] >= wt[j] + wt[i])
assert.deepEqual(wt.slice(0,15),[0,1,1,2,3,3,4,4,4,5,5,6,6,6,6])
assert(wt.slice(15).every(w => w >= 7))

export { wt }

// Keep exactly the requested prefix of the HWW table.
export function stepMaps(end = wt.length) {
  const mul = (v,w) => multiply(v,w).fill(0,end)
  const prod = (...args) => args.reduce(mul)
  const inv = v => prod(v,v,v,v)
  const ad = (g,w) => prod(g,w,inv(g))
  const left = (v,w) => prod(v,w,inv(v),inv(w))
  const step = (s,c) => prod(s,s,c,inv(s))

  // Evaluate the three adjusted maps on an independent pair s,c.
  function maps(s,c) {
    const d = step(s,c), Y = mul(s,inv(c)), X = mul(Y,d), Z = mul(s,d)
    const p = mul(inv(X),Y), q = mul(inv(Y),Z), l = mul(inv(Z),X)
    function adjusted(x,y,z) {
      const t = prod(z,inv(x),y), g = mul(inv(s),t)
      return [ad(g,t),ad(g,mul(inv(y),t))]
    }
    return {
      R: adjusted(Y,Z,X),
      F: adjusted(prod(Y,l,q),prod(X,q,p),prod(Z,p,l)),
      B: [inv(s),ad(inv(s),d)]
    }
  }
  function marks(s,c) {
    const out = [null,s,c]
    for (const [[j,i],list] of rows) {
      if (list.length === 1 && list[0] < end)
        out.push(commutator(out[j],out[i]).fill(0,end))
    }
    return out
  }
  return { mul, prod, inv, ad, left, step, maps, marks }
}

// Gaussian elimination over F_5. Later rows vanish at all earlier pivots.
const pivot = v => v.findIndex(Boolean)
function normalize(v) {
  const a = v[pivot(v)]
  assert(a)
  return v.map(t => mod(t*a**3))
}
const act = (v,M) => M[0].map((_,i) => mod(v.reduce((n,a,j) => n+a*M[j][i],0)))
function add(space,v) {
  for (const row of space) {
    const k = pivot(row)
    v = v.map((w,j) => mod(w-row[j]*v[k]))
  }
  if (pivot(v) < 0) return false
  space.push(normalize(v))
  return true
}
export { pivot, normalize, act, add }
