// codex-2f29. Use Node 20 or later.
import assert from 'node:assert/strict'
import { one, a, h, basis, bracket, mul, pow, extend, checkImages }
  from '../../burnside-pentagon/collect.mjs'
const image = extend(a, h)
checkImages(image)
const key = v => String.fromCharCode(...v)
const exponents = [1, 2, 3, 4]
const powers = v => [one, ...exponents.map(i => pow(v, i))]
const letters = []
for (let i = 1; i <= 34; ++i) {
  assert.deepEqual(image[i], basis(i))
  for (const t of exponents) letters.push({ i, v: pow(image[i], t) })
}

const ball = new Set([key(one), ...letters.map(l => key(l.v))])
assert.equal(ball.size, 137)
const sphere2 = new Set()
const sphere3 = new Set()
let length5 = 0
for (const x of letters) for (const y of letters) {
  if (x.i === y.i) continue
  const xy = mul(x.v, y.v)
  sphere2.add(key(xy))
  // Each [x_j^a,x_i^b] with j>i and just one nonzero entry.
  if (x.i > y.i && bracket(x.v, y.v).filter(k => k !== 0).length === 1) ++length5
  for (const z of letters)
    if (y.i !== z.i) sphere3.add(key(mul(xy, z.v)))
}
assert.equal(length5, 382)
assert.equal(sphere2.size, 11392)
assert.equal(sphere3.size, 825356)
for (const v of sphere2) ball.add(v)
assert.equal(ball.size, 11529)
for (const v of sphere3) ball.add(v)
assert.equal(ball.size, 829183)
console.log('HWW balls 1, 137, 11529, 829183. Five-syllable classes', length5)

const c = image[4], d = image[6], z = bracket(d, c)
const tail = [19,19,23,23,23,23,24,24,24,24,25,25,25,25,29,30,30,32,32,34]
assert.deepEqual(z, mul(one, ...tail.map(i => image[i])))
for (const i of new Set(tail)) for (const x of [c, d])
  assert.deepEqual(bracket(image[i], x), one)
assert.deepEqual(mul(c,d,d,c), mul(d,c,c,d))
const triples = new Map()
for (const [left, middle] of [[c,d], [d,c]]) {
  for (const x of powers(left).slice(1)) for (const y of powers(middle).slice(1))
    for (const t of powers(left).slice(1)) {
      const k = key(mul(x, y, t))
      triples.set(k, (triples.get(k) ?? 0) + 1)
    }
}
assert.equal(triples.size, 80)
assert.equal([...triples.values()].filter(n => n === 2).length, 48)

const V = []
for (const i of powers(c)) for (const j of powers(d))
  for (const k of powers(z)) V.push(mul(i, j, k))
const cosets = new Set(V.map(key))
assert.equal(cosets.size, 125)
for (const x of letters) if (x.i !== 4 && x.i !== 6)
  for (const v of V) cosets.add(key(mul(x.v, v)))
assert.equal(cosets.size, 129*125)
console.log('17 HWW rows. Triple doubletons 48. Points in 129 cosets', cosets.size)

const b = [20,11,4,1,0]
const db = b.map((t, i) => i ? 5*t-b[i-1]-4*(b[i+1] ?? 0) : 4*(t-b[1]))
const dot = (s,t) => s.reduce((r,x,i) => r+5*4**i*x*t[i], 0)
const [k,p,q] = [200,160,552]
assert.deepEqual([dot(b,b), dot(b,db), dot(db,db)], [6020,9700,17300])
assert((5*k-q)**2 > 5*k*k && 5*k > q)
const f = k*k*dot(db,db) + k*(256-p-q)*dot(b,db) + ((128-p)*(128-q)+128)*dot(b,b)
assert.equal(f, -18304*dot(b,b))
console.log('Weighted normalized quadratic form', f/dot(b,b))
