// research/burnside-pentagon/collect.mjs
// Havas–Wall–Wamsley coordinates, one based. All operations return new vectors.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { createHash } from 'node:crypto'

const input = readFileSync(new URL('./hww.json', import.meta.url))
assert.equal(createHash('sha256').update(input).digest('hex'),
  '10648ff923fe8d017e90ab99468d390318b0231e40f72b43785e2760d1befd3d')
const rows = JSON.parse(input)
export const size = 34
const rel = Array.from({ length: size + 1 }, () => [])
const parents = []
for (const [[j, i], tail] of rows) {
  assert(0 < i && i < j && j <= size && !rel[j][i])
  assert(tail.length && tail.every(k => j < k && k <= size))
  assert(tail.every((k, n) => !n || k >= tail[n-1]))
  rel[j][i] = tail
  if (tail.length === 1) {
    assert(!parents[tail[0]])
    parents[tail[0]] = [j, i]
  }
}

export const one = new Uint8Array(size + 1)
export function basis(i) {
  const v = one.slice()
  v[i] = 1
  return v
}
export const a = basis(1)
export const h = basis(2)

// From index 6 onwards all bracket corrections start at 19 or
// later, where they commute with the entire subgroup from 6.
for (const [[j, i], tail] of rows) {
  if (i >= 6) assert(i <= 10 && j < 19 && tail.every(k => k >= 19))
}
function appendTail(v, w, start) {
  for (let i = start; i <= 10; ++i) if (w[i]) {
    for (let j = i + 1; j < 19; ++j) if (v[j] && rel[j][i]) {
      const c = v[j] * w[i]
      for (const k of rel[j][i]) v[k] = (v[k] + c) % 5
    }
  }
  for (let i = start; i <= size; ++i) v[i] = (v[i] + w[i]) % 5
}

// To append i, slide it left using ji = ij[j,i]. Reinsert the
// conjugated suffix. Each stored image is itself in normal order.
const images = Array.from({length: 6}, (_, i) =>
  Array.from({length: size+1}, (_, j) => {
    const v = basis(j)
    for (const k of rel[j][i] ?? []) v[k]++
    assert(v.every(n => n < 5))
    return v
  }))
function append(v, i) {
  v[i] = (v[i] + 1) % 5
  let j = i + 1
  while (j <= size && (!v[j] || !rel[j][i])) ++j
  if (j > size) return
  const w = v.slice()
  v.fill(0, j)
  for (; j <= size; ++j) {
    for (let k = 0; k < w[j]; ++k) {
      if (j < 6) appendVector(v, images[i][j])
      else appendTail(v, images[i][j], j)
    }
  }
}
function appendVector(v, w) {
  for (let j = 1; j < 6; ++j)
    for (let k = 0; k < w[j]; ++k) append(v, j)
  appendTail(v, w, 6)
}
export function mul(u, ...factors) {
  const v = u.slice()
  for (const w of factors) appendVector(v, w)
  return v
}
export const pow = (u, n) => mul(one, ...Array(n).fill(u))
export const inv = u => pow(u, 4)
export const bracket = (v, w) => mul(inv(mul(w, v)), v, w)
export const first = v => v.findIndex(k => k !== 0)

// The singleton rows define all other generators recursively.
export function extend(x, y, operation = bracket) {
  const images = [null, x, y]
  for (let i = 3; i <= size; ++i) {
    const [j, k] = parents[i]
    images.push(operation(images[j], images[k]))
  }
  return images
}
export function apply(images, v) {
  const w = []
  for (let i = 1; i <= size; ++i)
    for (let j = 0; j < v[i]; ++j) w.push(images[i])
  return mul(one, ...w)
}

// Validate the complete table on this marking, including trivial brackets.
export function checkImages(images) {
  for (let j = 1; j <= size; ++j) {
    assert.deepEqual(pow(images[j], 5), one)
    for (let i = 1; i < j; ++i) {
      const rhs = (rel[j][i] ?? []).map(k => images[k])
      assert.deepEqual(mul(images[j], images[i]), mul(images[i], images[j], ...rhs))
    }
  }
}
