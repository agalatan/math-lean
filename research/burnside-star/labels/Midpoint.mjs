// codex-8e3d, #461. Ordered word checks and the three interpolation directions.
import assert from 'node:assert/strict'
const mod = i => (i%5+5)%5
const vals = [0,1,2,3,4]

// Reduced words in C5 * C5 on A,B. A letter is [name, exponent].
function word(...factors) {
  const out = []
  for (const w of factors) for (const [g,n] of w) {
    const k = mod(n + (out.at(-1)?.[0]===g ? out.pop()[1] : 0))
    if (k) out.push([g,k])
  }
  return out
}
const A = n => word([['A',n]])
const B = n => word([['B',n]])
const row = (i,r) => word(A(-i),B(r),A(i))
const dy = word(A(1),A(-2),B(-2),A(-1),A(-2),B(-2),A(-1))
assert.deepEqual(dy,word(row(1,-2),row(-1,-2)))
const inverse = w => word(w.slice().reverse().map(([g,n])=>[g,-n]))
for (const r of [2,-2]) {
  const center = 2*r
  const rhs = word(A(-center),mod(2*r)===1 ? dy : inverse(dy),A(center))
  assert.deepEqual(rhs,word(row(-r,r),B(r)))
  assert.equal(mod(-r),mod(2*center))
}

// Right conjugation by g=B^r A^i. Drop initial A powers since A fixes D.
function onD(w) {
  return w[0]?.[0]==='A' ? w.slice(1) : w
}
for (const i of vals) for (const r of vals) {
  const g = word(B(r),A(i))
  assert.deepEqual(onD(inverse(g)),B(-r))
  assert.deepEqual(onD(g),onD(row(i,r)))
  assert.deepEqual(onD(word(g,g)),onD(word(row(i,r),B(r),A(i))))
}

const cells = vals.flatMap(i=>vals.flatMap(r=>vals.map(p=>[i,r,p])))
const encode = ([i,r,p]) => i*25+r*5+p
function count(extra) {
  const known = new Set(cells.filter(([i,r,p])=>
    !i || !r || !p || r===p ||
    (i===r && extra.includes(i) && p===mod(2*i))).map(encode))
  for (let old=-1;old!==known.size;) {
    old = known.size
    for (const x of cells) for (const k of [0,1,2]) {
      const row = vals.map(t=>encode(x.map((v,j)=>j===k?t:v)))
      if (row.filter(v=>known.has(v)).length>=3) for (const v of row) known.add(v)
    }
  }
  return known.size
}
assert.equal(count([]),77)
for (const i of vals.slice(1)) {
  assert.equal(count([i]),89)
  for (const j of vals.slice(1)) if (j!==i) assert.equal(count([i,j]),125)
}
console.log('Both midpoint transfers checked. Closure sizes for 0,1,2 transfers: 77,89,125.')
