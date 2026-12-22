// codex-8e3d, #588. Cube-free block words, including the empty word.
import assert from 'node:assert/strict'
import { a, h, one, mul } from '../../../burnside-pentagon/collect.mjs'

const U = 'xyxyyxxyx', V = 'yyxxyxxyxy'
const value = w => mul(one, ...Array.from(w, c => c === 'x' ? a : h))

// The previous prefix is cube-free, so a first cube must end here.
function allowed(w) {
  const n = w.length
  for (let p = 1; 3*p <= n; p++)
    if (w.slice(n-3*p) === w.slice(n-p).repeat(3)) return false
  return true
}

function trim(u, v) {
  while (u && v && u[0] === v[0]) {
    u = u.slice(1)
    v = v.slice(1)
  }
  while (u && v && u.at(-1) === v.at(-1)) {
    u = u.slice(0,-1)
    v = v.slice(0,-1)
  }
  return [u,v].sort().join(' ')
}

function scan(bases, limit) {
  let total = 0, pairs = 0, largest = 0
  const hits = new Map(), types = new Map()
  function visit(w, v) {
    total++
    const key = v.join(',')
    if (!hits.has(key)) hits.set(key, [])
    const previous = hits.get(key)
    for (const other of previous) {
      pairs++
      const t = trim(w, other)
      types.set(t, (types.get(t) ?? 0) + 1)
    }
    previous.push(w)
    largest = Math.max(largest, previous.length)
    if (w.length < limit)
      for (const c of 'xy')
        if (allowed(w+c)) visit(w+c, mul(v, bases[c]))
  }
  visit('', one)
  return {counts:[total, hits.size, pairs, largest], types}
}

let m = 'x', n = 'y'
for (let i=0; i<4; i++) [m,n] = [m+n,n+m]
const morse = trim(m,n)
const p = 'xy', q = 'yx', r = 'xxyy'
const left = r+p+q+p+q+p+r, right = q+p+r+p+r+p+q
const swap = w => Array.from(w, c => c === 'x' ? 'y' : 'x').join('')
const t = trim(left,right), u = trim(swap(left),swap(right))
assert.equal(new Set([morse,t,u]).size, 3)
console.log({morse,t,u})

const direct = scan({x:a,y:h},20)
assert.deepEqual(direct.counts, [16875,16875,0,1])
console.log('direct through 20',direct.counts)
for (const [k,total,images,pairs,largest] of [
  [15,2515,2515,0,1], [16,3683,3682,1,2], [17,5399,5394,5,2],
  [18,7901,7886,15,2], [20,16875,16798,77,2]
]) {
  const result = scan({x:value(U), y:value(V)}, k)
  console.log('blocks through',k,result.counts,result.types.size)
  assert.deepEqual(result.counts,[total,images,pairs,largest])
  if (k === 15) assert.equal(result.types.size,0)
  else if (k <= 17) assert.deepEqual(result.types, new Map([[morse,pairs]]))
  else if (k === 18)
    assert.deepEqual(result.types,new Map([[morse,13],[t,1],[u,1]]))
  else assert.equal(result.types.size,11)
}
