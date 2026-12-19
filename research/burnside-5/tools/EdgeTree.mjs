// codex-8e3d. Compare the binary words of SHEAR.md in the HWW table.
// Run with node tools/EdgeTree.mjs. No files written.
import assert from "node:assert/strict"
import { rows } from "./hww.mjs"

// Collect g_j g_i = g_i g_j [g_j,g_i] as in EtaCollect.mjs.
// Memoize conjugation on the suffix through g10. The remaining tail is abelian.
const tab = Array.from({length: 35}, () => Array(35).fill([]))
for (const [[j, i], w] of rows) {
  assert(0 < i && i < j && j <= 34 && i <= 10 && w.every(h => j < h && h <= 34))
  tab[j][i] = w
}
const memo = Array.from({length: 11}, () => new Map())
const unit = () => new Uint8Array(35)
function append(v, i) {
  v[i] = (v[i] + 1) % 5
  if (i > 10) return
  let key = 0
  for (let j = i + 1; j <= 10; j++) key = 5 * key + v[j]
  let head = memo[i].get(key)
  if (!head) {
    head = unit()
    for (let j = i + 1; j <= 10; j++) {
      for (let r = 0; r < v[j]; r++) {
        append(head, j)
        for (const h of tab[j][i]) append(head, h)
      }
    }
    memo[i].set(key, head)
  }
  for (let j = 34; j >= 11; j--) {
    for (const h of tab[j][i]) v[h] = (v[h] + v[j]) % 5
    v[j] = (v[j] + head[j]) % 5
  }
  v.set(head.subarray(i+1, 11), i+1)
}
function mul(v, w) {
  const u = v.slice()
  for (let i = 1; i <= 34; i++)
    for (let r = 0; r < w[i]; r++) append(u, i)
  return u
}
const gen = i => { const v = unit(); v[i] = 1; return v }
const inv = v => { const sq = mul(v, v); return mul(sq, sq) }
const by = (v, t) => mul(mul(inv(t), v), t)
const key = v => v.slice(1).join("")
const a = gen(1), b = gen(2)
for (let j = 2; j <= 34; j++) for (let i = 1; i < j; i++) {
  const rhs = mul(gen(i), gen(j))
  for (const h of tab[j][i]) append(rhs, h)
  assert.deepEqual(mul(gen(j), gen(i)), rhs)
}

function tree(k, t) {
  if (k === 0) return [unit(), a]
  const left = tree(k-1, by(a, t))
  const right = left.map(v => by(v, mul(t, t)))
  return left.flatMap(v => right.map(w => mul(v, w)))
}

const expected = [2, 4, 16, 256, 65025]
const L = "01101001", R = "10010110"
for (let k = 0; k <= 4; k++) {
  const values = tree(k, b)
  const seen = new Map()
  const bits = i => i.toString(2).padStart(2**k, "0")
  let first
  for (const [i, v] of values.entries()) {
    const s = key(v)
    if (seen.has(s)) first ??= [bits(seen.get(s)), bits(i), s]
    else seen.set(s, i)
  }
  assert.equal(values.length, 2**(2**k))
  assert.equal(seen.size, expected[k])
  if (k === 4) {
    assert.deepEqual(first.slice(0, 2), ["00000000"+L, "00000000"+R])
    assert.notEqual(first[2], key(unit()))
  }
  console.log(k, values.length, seen.size, first ?? "-")
}

// Recheck the isolated collision by direct substitution on the edge (a,t).
// X,Y denote the level-two subwords in the note, and h = t^2.
const t = by(a,b), c = by(a,t), d = by(a,c), h = mul(t,t)
const z = by(a,mul(d,d)), q = mul(c,c)
const X = mul(z,by(a,q)), Y = mul(a,by(z,q))
const left = mul(X,by(Y,h)), right = mul(Y,by(X,h))
const edge = tree(3,t)
assert.deepEqual(left, edge[parseInt(L,2)])
assert.deepEqual(right, edge[parseInt(R,2)])
assert.deepEqual(left, right)
assert.notDeepEqual(X,Y)
const D = mul(inv(Y),X), r = mul(inv(Y),h)
assert.notDeepEqual(D,unit())
assert.notDeepEqual(r,unit())
assert.deepEqual(mul(D,r),mul(r,D))
assert.equal(new Set(edge.map(key)).size,255)
console.log("Edge at depth 3:", L, "=", R, "in R (ordinary equality open)")
console.log("Y^-1 X",key(D),"Y^-1 h",key(r))

let U = b
for (let i = 0; i < 5; i++) U = mul(inv(U),by(U,a))
assert.deepEqual(D,mul(mul(U,U),U))
console.log("In R, Y^-1 X = E_5(b,a)^3")
