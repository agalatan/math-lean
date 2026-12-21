// codex-8e3d, task #452. Finite HWW calculation and subspace implications.
import assert from 'node:assert/strict'
import { rows } from '../../burnside-5/tools/hww.mjs'
import { a, b, mod, zero, mul as multiply, bracket as commutator } from '../code/Hww.mjs'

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

// Work modulo gamma_7. The HWW table uses right commutators.
const mul = (v,w) => multiply(v,w).fill(0,15)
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
    if (list.length === 1 && list[0] <= 14)
      out.push(commutator(out[j],out[i]).fill(0,15))
  }
  return out
}
function displacements(s,c) {
  const [ts,tc] = maps(...maps(s,c).F).F
  return [mul(ts,inv(s)),prod(ts,tc,inv(mul(s,c)))]
}
const s = a, c = b, h = mul(s,c)
const {R,F,B} = maps(s,c)
const theta = maps(...F).F
const [x,y] = displacements(s,c)
const z = left(x,y), l = mul(x,inv(y))
assert.deepEqual(x.slice(1,6),[0,0,0,2,4])
assert.deepEqual(y.slice(1,6),[0,0,0,4,2])
assert.deepEqual(z.slice(1,15),[0,0,0,0,0,0,0,0,0,0,0,2,4,0])
assert.deepEqual(displacements(...theta),[x,prod(z,z,z,y)])
console.log('theta fixes x and sends y to z^3 y, with z = g12^2 g13^4')

// In the third lower central group, kill z = g12^2 g13^4.
// Each HWW element has the normal form in increasing generator order.
const indices = [4,5,6,7,8,9,10,11,13,14]
function vec(w) {
  assert(w.slice(0,4).every(n => n === 0))
  const v = w.slice()
  v[13] = mod(v[13] - 2*v[12])
  return indices.map(i => v[i])
}
const basis = indices.map(i => {
  const g = zero()
  g[i] = 1
  return g
})
const matrix = (pair) => {
  const words = marks(...pair)
  return indices.map(i => vec(words[i]))
}
const conj = g => basis.map(p => vec(ad(g,p)))
const orbit = [{M:matrix(R),flip:0},{M:matrix(F),flip:0},{M:matrix(B),flip:1}]
const Si = conj(inv(s)), Hi = conj(inv(h)), S = conj(s), H = conj(h)
assert.deepEqual(matrix(theta),basis.map(vec))
console.log('theta fixes the ten-dimensional space')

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
function intersection(U,V) {
  const W = []
  for (const z of U) add(W,[...z,...z])
  for (const z of V) add(W,[...z,...z.map(() => 0)])
  return W.filter(z => pivot(z) >= indices.length).map(z => z.slice(indices.length))
}

// For each line p keep two spaces of q. The first certifies p/q,
// the second q/p, with p/q meaning [Ad_u(p),q] = 1.
const lines = new Map()
function line(v) {
  const key = normalize(v).join('')
  if (!lines.has(key)) lines.set(key,{v,spaces:[[],[]]})
  return lines.get(key)
}
const X = line(vec(x)), Y = line(vec(y))
const sl = line(act(vec(l),Si)), hl = line(act(vec(l),Hi))
const sx = line(act(vec(x),Si)), hy = line(act(vec(y),Hi))
add(X.spaces[0],Y.v)
add(sl.spaces[0],sx.v)
add(hl.spaces[0],hy.v)

// Iteration over the Map visits newly inserted lines as well.
for (const p of lines.values())
  for (const {M} of orbit) line(act(p.v,M))
assert.equal(lines.size,18)

function transfer(p,i,q,j,M) {
  for (const w of p.spaces[i]) add(q.spaces[j],act(w,M))
}
function size() {
  let n = 0
  for (const p of lines.values()) n += p.spaces[0].length + p.spaces[1].length
  return n
}
for (let old = -1; size() !== old;) {
  old = size()
  for (const p of lines.values()) for (const i of [0,1]) {
    for (const q of lines.values())
      if (!add(p.spaces[i].slice(),q.v)) add(q.spaces[1-i],p.v)
    for (const {M,flip} of orbit)
      transfer(p,i,line(act(p.v,M)),i^flip,M)
  }
  transfer(X,0,hl,0,Hi)
  transfer(hl,0,X,0,H)
  transfer(Y,1,sl,0,Si)
  transfer(sl,0,Y,1,S)
}

// Centralizers in T of Ad_t(T) and Ad_{t^-1}(T), respectively.
const plus = [], minus = []
for (const p of lines.values()) {
  if (p.spaces[1].length === indices.length) add(plus,act(p.v,S))
  if (p.spaces[0].length === indices.length) add(minus,p.v)
}
assert.deepEqual([size(),plus.length,minus.length],[324,8,8])
const Ad = conj(step(s,c))
const translated = plus.map(p => act(p,Ad))
const both = intersection(plus,translated)
assert.equal(both.length,6)
for (const v of both) add(minus,v)
assert.equal(minus.length,indices.length)
console.log('18 lines, total dimension 324, plus and minus rank 8')
console.log('intersection rank 6, enlarged minus rank 10')
