// codex-8e3d, tasks #452, #456. Finite HWW calculation and subspace implications.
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

// Work modulo gamma_7, or modulo gamma_8 followed by the paired plane.
const plane = process.argv.includes('--plane')
const end = plane ? 19 : 15
assert.deepEqual(wt.slice(15,23),[7,7,7,7,8,8,8,8])
assert(wt.slice(23).every(w => w >= 9))

// The entries use the HWW right commutators.
const k = commutator(b,a)
const cub = commutator(commutator(k,b),commutator(k,a))
const low = [a,b].map(g => commutator(cub,g))
assert.deepEqual(low.map(g => g.slice(15,19)),[[1,2,0,0],[0,0,4,2]])
assert.deepEqual(low.flatMap(g => [a,b].map(z => commutator(g,z).slice(19,23))),
                 [[1,0,0,0],[0,2,0,0],[0,4,2,0],[0,0,0,3]])
function project(w) {
  const v = w.slice()
  // Reduce only after collecting. Layer seven is central modulo gamma_8.
  if (plane) {
    v[16] = mod(v[16] - 2*v[15])
    v[18] = mod(v[18] - 3*v[17])
    v[15] = v[17] = 0
  }
  return v
}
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
function displacements(s,c) {
  const [ts,tc] = maps(...maps(s,c).F).F
  return [mul(ts,inv(s)),prod(ts,tc,inv(mul(s,c)))]
}
const s = a, c = b, h = mul(s,c)
const {R,F,B} = maps(s,c)
const theta = maps(...F).F
const [x,y] = displacements(s,c)
const z = left(x,y), l = mul(x,inv(y))
if (plane) {
  const basis = marks(a,b)
  for (const i of [4,5]) for (const j of [6,7,8])
    assert.deepEqual(project(commutator(basis[i],basis[j])).slice(0,19),zero().slice(0,19))
}
assert.deepEqual(x.slice(1,6),[0,0,0,2,4])
assert.deepEqual(y.slice(1,6),[0,0,0,4,2])
assert.deepEqual(z.slice(1,15),[0,0,0,0,0,0,0,0,0,0,0,2,4,0])
assert.deepEqual(project(z).slice(15,19),[0,0,0,0])
assert.deepEqual(displacements(...theta).map(project),[x,prod(z,z,z,y)].map(project))
console.log('theta fixes x and sends y to z^3 y, with z = g12^2 g13^4')

// In the third lower central group, kill z = g12^2 g13^4.
// Each HWW element has the normal form in increasing generator order.
const indices = [4,5,6,7,8,9,10,11,13,14]
if (plane) indices.push(16,18)
function vec(w) {
  assert(w.slice(0,4).every(n => n === 0))
  const v = project(w)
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
console.log('theta fixes the space of dimension',indices.length)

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

// For p = x generate the two missing argument lines for t^2 and t^-2.
const Ci = conj(inv(c)), Cc = conj(c)
const ds = mul(step(s,c),s), G = conj(ds), Gi = conj(inv(ds))
const U = plane && line(act(X.v,Ci)), V = plane && line(act(X.v,Gi))

// All four spaces are in T-coordinates for elements centralizing A_{t^j}(x).
// Taking the intersections of opposite positions allows either stride.
function threePositions() {
  const pos = X.spaces[0].map(w => act(w,S)), neg = sx.spaces[1]
  const pos2 = U.spaces[0].map(w => act(w,G)), neg2 = V.spaces[1].map(w => act(w,Cc))
  for (const w of intersection(pos,neg)) {
    add(U.spaces[0],act(w,Gi))
    add(V.spaces[1],act(w,Ci))
  }
  for (const w of intersection(pos2,neg2)) {
    add(X.spaces[0],act(w,Si))
    add(sx.spaces[1],w)
  }
}

// Iteration over the Map visits newly inserted lines as well.
for (const p of lines.values())
  for (const {M} of orbit) line(act(p.v,M))
assert.equal(lines.size,plane ? 30 : 18)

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
  if (plane) threePositions()
}

// Centralizers in T of Ad_t(T) and Ad_{t^-1}(T), respectively.
const plus = [], minus = []
for (const p of lines.values()) {
  if (p.spaces[1].length === indices.length) add(plus,act(p.v,S))
  if (p.spaces[0].length === indices.length) add(minus,p.v)
}
assert.deepEqual([size(),plus.length,minus.length],plane ? [660,10,10] : [324,8,8])
const Ad = conj(step(s,c))
const translated = plus.map(p => act(p,Ad))
const both = intersection(plus,translated)
assert.equal(both.length,plane ? 8 : 6)
for (const v of both) add(minus,v)
assert.equal(minus.length,indices.length)
console.log(lines.size,'lines, total dimension',size(), 'plus and minus rank',plus.length)
console.log('intersection rank',both.length,'enlarged minus rank',minus.length)

// Counterexample to allowing a quadratic correction in all three factors.
// UT_5(F_5), first superdiagonal input. Every matrix here is I + N with N^5=0.
function band(v) {
  return Array.from({length:5}, (_,i) =>
    Array.from({length:5}, (_,j) => j === i+1 ? v[i] : 0))
}
const mm = (A,B) => A.map(row => B[0].map((_,j) =>
  mod(row.reduce((n,x,k) => n+x*B[k][j],0))))
const unit = N => N.map((r,i) => r.map((x,j) => mod(x+Number(i===j))))
const I = unit(band([0,0,0,0]))
const mp = (A,i) => Array(mod(i)).fill(A).reduce(mm,I)
const N = band([1,1,1,1]), W = band([1,2,3,1])
const b0 = unit(N), c0 = unit(W), e0 = unit(mm(N,N)), f0 = unit(mm(W,W))
const a0 = mm(b0,c0)
const d0 = [mp(a0,-2),mp(b0,2),e0,mp(c0,2),f0].reduce(mm)
for (const [g,q] of [[a0,d0],[b0,e0],[c0,f0]]) assert.deepEqual(mm(g,q),mm(q,g))
for (let i=0; i<5; i++) {
  const block = (g,q) => mm(mp(g,i),mp(q,i*(i-1)/2))
  assert.deepEqual(block(a0,d0),mm(block(b0,e0),block(c0,f0)))
}
assert.deepEqual([mm(e0,f0)[0][4],mm(f0,e0)[0][4]],[3,2])
console.log('Three quadratic factors allow EF != FE in UT_5')
