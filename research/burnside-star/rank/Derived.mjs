// codex-8e3d · #238. On the marked Havas–Wall–Wamsley input.
import assert from 'node:assert/strict'
import {rows} from '../../burnside-5/tools/hww.mjs'

assert.equal(rows.length, 151)
for (const [[j, i], w] of rows) {
  assert(i < j && w.every(t => j < t && t <= 34))
  if (i >= 3) assert(w.every(t => t >= 9))
  if (i >= 9) assert(w.every(t => t >= 32))
}
for (const [j, i, pivot] of [[12, 9, 32], [10, 9, 33], [15, 10, 34]]) {
  const [, w] = rows.find(([[u, v]]) => u === j && v === i)
  assert(w.every(t => t >= pivot))
  assert(w.filter(t => t === pivot).length % 5 !== 0)
}
console.log("Derived tails bounded at 9 and 32. Pivots 32, 33, 34 verified.")
