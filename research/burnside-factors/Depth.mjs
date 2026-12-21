// research/burnside-factors/Depth.mjs
// codex-2127 · #413
import assert from 'node:assert/strict'
import { a, h, first, bracket, inv, mul, one, size } from '../burnside-pentagon/collect.mjs'

// A positive syllable i means a^i, a negative one -i means h^i.
const inverse = w => w.slice().reverse().map(i => Math.sign(i)*(5-Math.abs(i)))
function reduce(w) {
  const out = []
  for (const i of w) {
    if (!out.length || Math.sign(i) !== Math.sign(out.at(-1))) out.push(i)
    else {
      const v = (out.pop()+i)%5
      if (v) out.push(v)
    }
  }
  return out
}

const rows = Array.from({length:size+1}, () => [])
function add(x,w) {
  const i = first(x)
  if (i > 0 && (!rows[i][x[i]] || w.length < rows[i][x[i]].w.length)) {
    rows[i][x[i]] = { x,w }
    rows[i][5-x[i]] = { x:inv(x), w:inverse(w) }
  }
}
for (const x of [a,h]) {
  const i = x === a ? 1 : -1
  add(x,[i])
  add(mul(x,x),[2*i])
}
for (let i=1; i<=size; i++) {
  if (!rows[i][1] || !rows[i][2]) {
    const { x,w } = rows[i][1] ?? rows[i][2]
    add(mul(x,x),reduce([...w,...w]))
  }
  for (let j=1; j<i; j++) for (const u of rows[j].slice(1)) {
    for (const v of rows[i].slice(1)) {
      add(bracket(v.x,u.x),reduce([...inverse(v.w),...inverse(u.w),...v.w,...u.w]))
    }
  }
}

// Only this verification, independent of how the words were found,
// is needed for the diameter bound.
const lengths = []
for (let i=1; i<=size; i++) {
  let worst = 0
  for (let j=1; j<=4; j++) {
    const { x,w } = rows[i][j]
    assert(w.every(t => Number.isInteger(t) && t !== 0 && Math.abs(t) <= 4))
    const y = mul(one,...w.flatMap(t => Array(Math.abs(t)).fill(t>0 ? a : h)))
    assert.deepEqual(y,x)
    assert.equal(first(y),i)
    assert.equal(y[i],j)
    worst = Math.max(worst,w.length)
  }
  lengths.push(worst)
}
const diameter = lengths.reduce((s,n) => s+n,0)
const radius = 3*diameter+1
const increment = 2*(Math.floor(5*radius/2)+diameter+1)
assert.deepEqual([size,diameter,radius,increment],[34,1078,3235,18332])
console.log(lengths.join(' '))
console.log({ diameter,radius,increment })
