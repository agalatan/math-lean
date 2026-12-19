// codex-8e3d · finite checks in the wreath product for notes/REVERSAL.md.
// node research/burnside-5/code/shear/reversal.mjs
import assert from "node:assert/strict"
import {
  a as x, h as y, one, mul, inv, pow, bracket, first
} from "../../../burnside-pentagon/collect.mjs"

const row = [x, y, inv(y), inv(x), one]
const index = i => (i + 5) % 5
const identity = row.map(() => one)

// Normal form v b^r with (v^b)_i = v_{i+1}.
// Right multiplication by a appends row[i-r] in component i.
function evaluate(word) {
  let v = identity, r = 0
  for (const letter of word) {
    if (letter === "b" || letter === "B") {
      r = index(r + (letter === "b" ? 1 : -1))
    } else {
      assert.ok(letter === "a" || letter === "A")
      v = v.map((u, i) => {
        const a = row[index(i - r)]
        return mul(u, letter === "a" ? a : inv(a))
      })
    }
  }
  assert.equal(r, 0)
  return v
}

const translate = evaluate("Bab")
assert.deepEqual(translate, row.map((_, i) => row[index(i + 1)]))
const by = (v, t) => mul(inv(t), v, t)
function edge(a, t) {
  const c = by(a,t), d = by(a,c), z = by(a,pow(d,2))
  const q = pow(c,2), h = pow(t,2)
  const X = mul(z,by(a,q)), Y = mul(a,by(z,q))
  const V = mul(inv(Y),X), W = mul(inv(Y),h)
  const T = bracket(V,W)
  assert.deepEqual(mul(X,by(Y,h),inv(mul(Y,by(X,h)))), by(inv(T),inv(X)))
  return T
}
const test = row.map((a, i) => edge(a, translate[i]))
assert.deepEqual(test.map(first), [15, -1, 18, -1, -1])
assert.deepEqual([...test[0].slice(15,17)], [2,1])
console.log("First nonzero HWW indices of S4 (-1 means identity)", test.map(first))
console.log("S4, component 0, indices 1 through 34", test[0].slice(1).join(""))

// Exhaust all spellings through length four, including unreduced words.
let words = [""]
for (let n = 1; n <= 4; ++n) {
  words = words.flatMap(w => [..."aAbB"].map(letter => w + letter))
  for (const w of words) assert.deepEqual(evaluate(w.repeat(5)), identity)
}
const failed = evaluate("abAbb".repeat(5))
assert.deepEqual(failed.map(first), [4,4,4,4,4])
assert.equal(failed[0][4], 1)
console.log("All fifth powers through root length four passed.")
console.log("(abAbb)^5, component 0, indices 1 through 34", failed[0].slice(1).join(""))
