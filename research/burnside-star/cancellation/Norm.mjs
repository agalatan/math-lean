// research/burnside-star/cancellation/Norm.mjs
// codex-2127 · #235. Check a norm functional without Gaussian elimination.
import assert from 'node:assert/strict'

const mod = n => (n % 5 + 5) % 5
const weights = '0244012431334402111233110000000000003113310304130200000000000000000000'
const count = (w, c) => w.split(c).length - 1
const words = ['']
for (const w of words) {
  if (w.length < 8) words.push(w+'a', w+'b')
}
const balanced = words.filter(w => w.length === 8 && count(w,'a') === 4)
assert.equal(balanced.length, weights.length)
const terms = balanced.map((w, j) => [w, Number(weights[j])]).filter(([,v]) => v)
terms.push(['aaaa', -1], ['bbbb', -1])

// The middle coefficient of (g-1)^4 is the corresponding coefficient
// in 1+g+g^2+g^3+g^4 over F_5. Keep all subwords that may occur.
const middles = words.filter(w =>
  w.length >= 4 && count(w, 'a') <= 4 && count(w, 'b') <= 4)
const id = new Map(middles.map((w,i) => [w,i]))
const pairs = new Map()
for (const [w, weight] of terms) {
  for (let i=0; i+4<=w.length; i++) {
    for (let j=i+4; j<=w.length; j++) {
      const pair = w.slice(0,i) + '|' + w.slice(j)
      if (!pairs.has(pair)) pairs.set(pair, [])
      pairs.get(pair).push([id.get(w.slice(i,j)),weight])
    }
  }
}

function normCoefficient(q, w) {
  // Coefficients of successive prefixes of w, updated by right
  // multiplication by 1+X+X²/2+X³/6+X⁴/24 or the Y analogue.
  const a = Array(w.length+1).fill(0)
  a[0] = 1
  let sum = 0
  for (let copy=1; copy<=4; copy++) {
    for (const c of q) {
      for (let i=w.length-1; i>=0; i--) {
        for (let j=i; j<w.length && w[j]===c; j++) {
          a[j+1] = mod(a[j+1] + a[i]*[1,3,1,4][j-i])
        }
      }
    }
    sum += a[w.length]
  }
  return mod(sum)
}

for (const q of words) {
  const values = middles.map(w => normCoefficient(q, w))
  const visible = count(q,'a')%5 !== 0 || count(q,'b')%5 !== 0
  for (const [pair, terms] of pairs) {
    const total = terms.reduce((s,[i,v]) => s+v*values[i], 0)
    assert.equal(mod(total), pair==='|' && visible ? 4 : 0, q+' / '+pair)
  }
}
console.log('Norm functional verified on', words.length, 'inputs and', pairs.size, 'nonvacuous contexts.')
