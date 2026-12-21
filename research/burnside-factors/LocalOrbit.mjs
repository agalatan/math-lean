// research/burnside-factors/LocalOrbit.mjs
// codex-2127. A partial orbit over F_5.
import assert from 'node:assert/strict'
const letters = 'aAbB'
const inv = w => Array.from(w, c => letters[letters.indexOf(c) ^ 1]).reverse().join('')
const W = [''], edge = [[]], piv = []
const e = i => [i, 1]
const inverseMod5 = [0, 1, 3, 2, 4]
let rank = 0
// Each column occurs at most once in an input vector. At most five
// such vectors and one subtraction per pivot, with summands <= 16.
const r = new Int32Array(3389)

// Flat lists of column / coefficient pairs, highest pivot first.

function sum(terms, insert = false) {
  if (!insert && terms.length === 1 && terms[0].length === 2 && !piv[terms[0][0]]) return terms[0]
  let hi = -1
  function add(p, k) {
    for (let j = 0; j < p.length; j += 2) {
      const t = p[j]
      r[t] += k*p[j+1]
      if (t > hi) hi = t
    }
  }
  for (const p of terms) add(p, 1)
  const out = []
  for (let i = hi; i >= 0; i--) {
    const k = r[i] % 5
    if (!k) continue
    if (piv[i]) add(piv[i], 5-k)
    else out.push(i, k)
  }
  r.fill(0, 0, hi+1)
  if (insert && out.length) {
    const f = inverseMod5[out[1]]
    for (let j = 1; j < out.length; j += 2) out[j] = out[j]*f % 5
    piv[out[0]] = out
    rank++
  }
  return out
}

// Only apply a letter when each summand has a recorded image.

function act(v, w) {
  for (const c of w) {
    const terms = []
    for (let j = 0; j < v.length; j += 2) {
      const i = edge[v[j]][letters.indexOf(c)]
      if (i === undefined) return
      terms.push([i, v[j+1]])
    }
    v = sum(terms)
  }
  return v
}

const roots = ['a', 'b']
for (const x of ['a', 'aa', 'A', 'AA']) for (const y of ['b', 'bb', 'B', 'BB']) roots.push(x+y, y+x)
const seen = new Set()

function close(old, final) {
  let last
  do {
    last = rank
    if (final && W.length-rank === 262) break
    // Transport zero relations. No assumption of a total action.
    for (const v of piv) if (v) for (const c of letters) {
      const key = v[0]+'!'+c
      if (seen.has(key)) continue
      if (v.some((a, i) => i % 2 === 0 && edge[a][letters.indexOf(c)] === undefined)) continue
      const p = act(v, c)
      if (p) seen.add(key)
      if (p?.length) sum([p], true)
    }
    // Expand the five conjugates indexed by 0, 1, -1, 2, -2.
    for (let i = 0; i < old; i++) if (!piv[i]) {
      for (const w of roots) {
        if (piv[i] || final && W.length-rank === 262) break
        const key = i+w
        if (seen.has(key)) continue
        const u = inv(w), vs = [e(i)]
        for (const t of [w, u, w+w, u+u]) {
          const p = act(e(i), t)
          if (!p) break
          vs.push(p)
        }
        if (vs.length === 5) {
          sum(vs, true)
          seen.add(key)
        }
      }
    }
  } while (rank > last)
}

for (let n = 1; n <= 9; n++) {
  const old = W.length
  for (let i = 0; i < old; i++) for (let t = 0; t < 4; t++) {
    if (piv[i] || edge[i][t] !== undefined) continue
    const k = W.length
    assert(k < r.length)
    edge[i][t] = k
    W.push(W[i]+letters[t])
    edge[k] = []
    edge[k][t ^ 1] = i
  }
  close(old, n === 9)
  const live = W.length-rank
  console.log(n, W.length, live)
  assert.equal(live, [1, 5, 15, 39, 93, 209, 428, 771, 923, 262][n])
}
assert.equal(W.length, 3389)
assert.equal(Math.max(...W.map(w => w.length)), 9)
for (let i = 0; i < W.length; i++) {
  for (const [t, h] of edge[i].entries()) if (h !== undefined) {
    assert.equal(edge[h][t ^ 1], i)
    assert(W[h] === W[i]+letters[t] || W[i] === W[h]+letters[t ^ 1])
  }
  if (!piv[i]) {
    assert(W[i].length <= 8)
    for (const c of letters) assert(act(e(i), c))
  }
}
console.log("All surviving columns have all four images.")
if (process.argv.includes("--words")) console.log(JSON.stringify(W))

// For Reflected.mjs. Impose additional relations on this same cyclic
// vector once, after reaching the invariant span. No new edges are needed.
export function imposeStabilizers(words, target) {
  assert.equal(W.length-rank, 262)
  for (const w of [...words, target]) assert(/^[aAbB]*$/.test(w))
  for (const w of words) sum([act(e(0), w), [0,4]], true)
  close(W.length, false)
  const fixed = sum([act(e(0), target), [0,4]]).length === 0
  return {columns: W.length-rank, fixed}
}
