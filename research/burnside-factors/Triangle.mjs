// research/burnside-factors/Triangle.mjs
// codex-2127 · #405
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { a, h as b, inv, mul, one } from '../burnside-pentagon/collect.mjs'

const read = path => readFileSync(new URL(path, import.meta.url), 'utf8')
const j = read('./PrimitivePrefix.cpp').match(/const string J2 = "([abAB]+)"/)[1]
const second = read('../burnside-5/Burnside5/Core/SecondFortyTwo.lean')
  .match(/def letters := "([xyXY]+)"/)[1]
const reverse = w => [...w].reverse().map(c => ({ a:'A', b:'B', A:'a', B:'b' })[c]).join('')
const letters = { a, b, A:inv(a), B:inv(b) }
const hww = w => mul(one, ...[...w].map(c => letters[c]))

function free(w) {
  const out = []
  for (const c of w) {
    if (out.at(-1) === reverse(c)) out.pop()
    else out.push(c)
  }
  return out.join('')
}

// Each t^3 -> t^-2 at prefix u extracts (u t u^-1)^5 on the left.
// Replay in the free group, without power reductions.
function reduce(w) {
  let r = '', proof = ''
  for (const t of w) {
    if (r.endsWith(reverse(t))) r = r.slice(0, -1)
    else if (r.endsWith(t + t)) {
      const u = r.slice(0, -2)
      proof += (u + t + reverse(u)).repeat(5)
      r = u + reverse(t).repeat(2)
    } else r += t
  }
  assert.equal(free(proof + r), free(w))
  return r
}

const runs = w => w.match(/a+|b+|A+|B+/g) ?? []
const vector = w => ['a', 'b'].map(c => ((w.split(c).length - w.split(reverse(c)).length) % 5 + 5) % 5)

// Multiplication on the right in F_5<X,Y> modulo degree four.
// An inverse generator contributes 1-X+X^2-X^3 or the Y version.
function coordinate(w) {
  const f = { '':1 }
  for (const c of w) {
    const x = c.toLowerCase()
    for (const [prefix, k] of Object.entries(f)) {
      for (let i = 1; prefix.length+i <= 3 && (i === 1 || x !== c); i++) {
        const word = prefix + x.repeat(i)
        const sign = x === c || i % 2 === 0 ? 1 : 4
        f[word] = ((f[word] ?? 0) + sign*k) % 5
      }
    }
  }
  return Object.keys(f).sort().filter(t => f[t]).map(t => t + f[t]).join('.')
}

function check(name, input, rotate, p, q, v, lengths, expected) {
  let w = reduce(input)
  while (w && w[0] === reverse(w.at(-1))) w = w.slice(1, -1)
  const left = w.slice(0, rotate), right = w.slice(rotate)
  assert.equal(free(reverse(left) + w + left), free(right + left))
  assert.equal(reduce(right + left), reverse(q) + p)
  assert.deepEqual([p, q].map(reduce), [p, q])
  assert.deepEqual([p, q].map(vector), [v, v])
  assert.deepEqual([p, q, p+q].map(x => runs(reduce(x)).length), lengths)
  assert.equal(coordinate(p), coordinate(q))
  assert.deepEqual(hww(p), hww(q))

  // Pair the j-th segment of (pq)^5 with the unique segment of
  // p^5 or q^5 whose starting exponent is j modulo five.
  const buckets = new Map()
  for (let j = 0; j < 10; j++) {
    const root = j % 2 === 0 ? p : q
    let pos = (p+q).repeat(Math.floor(j/2)) + (j % 2 ? p : '')
    let other = root.repeat(j % 5)
    function add() {
      const key = coordinate(pos)
      assert.equal(key, coordinate(other))
      if (!buckets.has(key)) buckets.set(key, [])
      buckets.get(key).push(j)
    }
    for (const r of runs(root)) {
      const horizontal = r[0].toLowerCase() === 'a'
      if (horizontal) add()
      pos += r
      other += r
      if (horizontal) add()
    }
  }
  const singles = Array(10).fill(0)
  for (const entries of buckets.values()) if (entries.length === 1) singles[entries[0]]++
  assert.deepEqual(singles, Array(5).fill(expected).flat())
  const lower = 2*singles.slice(1,9).reduce((x,y) => x+y)
  console.log(name, 'lengths', lengths.join(','), 'unique pairs per p,q',
    expected.join(','), 'conditional support bound', lower)
}

check('J2', j.replace(/./g, c => ({ a:'a', A:'A', b:'ab', B:'BA' })[c]), 6,
  'BAABBabAABababaabbabABaabABA', 'abaBAABAbaBBAbabba',
  [1,1], [22,15,26], [14,9])
check('SecondFortyTwo', second.replace(/./g, c => ({ x:'ab', X:'BA', y:'b', Y:'B' })[c]), 8,
  'BAbaabABBAB', 'baBAABABBABAABABBAbaabABBAbaababbabaa',
  [4,3], [9,28,32], [6,26])
