// research/burnside-star/cancellation/AmbientRows.mjs
// codex-c94b, task #717. Square-free threshold and the two ambient row moves.
import assert from 'node:assert/strict'

const moves = new Map([['142', '30'], ['241', '03']])
for (const [triple, replacement] of moves) {
  // The missing two factors appear in reverse order with negative signs.
  const row = triple + [...replacement].reverse().join('')
  const d = (Number(row[1]) - Number(row[0]) + 5) % 5
  assert.ok(d === 2 || d === 3)
  for (let j = 0; j < 5; j++) assert.equal(Number(row[j]), (Number(row[0]) + j*d) % 5)
}

function hasSquareSuffix(w) {
  for (let j = 1; 2*j <= w.length; j++) {
    if (w.slice(-j) === w.slice(-2*j, -j)) return true
  }
  return false
}
let layer = ['']
const sizes = [1]
let interiors
while (layer.length) {
  const next = []
  for (const w of layer) for (const i of '124') {
    const v = w + i
    if (!moves.has(v.slice(-3)) && !hasSquareSuffix(v)) next.push(v)
  }
  if (sizes.length === 13) interiors = next
  layer = next
  sizes.push(layer.length)
  assert.ok(sizes.length <= 17)
}
assert.deepEqual(sizes, [1,3,6,10,10,12,14,18,14,14,16,18,10,6,4,2,0])
console.log('Avoidance counts:', sizes.join(' '))

// Check the small case with both endpoints left untouched. Extend all
// length-thirteen avoiding interiors. Only the two endpoints can add squares.
let extensions = 0
for (const w of interiors) for (const i of '124') for (const j of '124') {
  const v = i+w+j
  if (hasSquareSuffix(v) || hasSquareSuffix([...v].reverse().join(''))) continue
  const counts = [...'124'].map(c => v.split(c).length - 1).sort((a,b) => a-b)
  assert.deepEqual(counts, [4,5,6])
  ++extensions
}
assert.equal(extensions, 6)
console.log('Length-fifteen extensions with avoiding interior:', extensions)

// Same segment convention as BS23. No test of the image in R is used here.
const images = [{1:'124', 2:'241', 4:'412'}, {1:'421', 2:'142', 4:'214'}]
let word = '1'
for (let n = 1; n < 15; n++) word = Array.from(word, (c, j) => images[j % 2][c]).join('')
const source = word.slice(773091, 2371491)
assert.equal(source.length, 1598400)
let count = 0
const result = []
for (let i = 0; i < source.length;) {
  const pair = moves.get(source.slice(i, i+3))
  if (pair) {
    result.push(...pair)
    i += 3
    count++
  } else result.push(source[i++])
}

function size(indices) {
  let prev = 0, cost = indices.length
  for (let j = 0; j <= indices.length; j++) {
    const cur = Number(indices[j] ?? 0)
    const diff = Math.abs(prev - cur)
    cost += Math.min(diff, 5-diff)
    prev = cur
    if (j < indices.length) assert.notEqual(cur, Number(indices[(j+1) % indices.length]))
  }
  return cost
}
assert.equal(count, 236800)
assert.equal(result.length, 1361600)
assert.equal(size(source), 4262400)
assert.equal(size(result), 3374402)
console.log('Disjoint moves:', count, 'linear costs:', size(source), size(result))
console.log('Cyclic syllables before, after, with five corrections per move:',
            2*source.length, 2*result.length, 2*result.length + 10*count)
