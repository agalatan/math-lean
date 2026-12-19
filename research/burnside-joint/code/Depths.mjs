// research/burnside-joint/code/Depths.mjs
// Run with the directory produced by burnside-5/code/range/Targets.mjs.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { join } from 'node:path'
import { mul, inv } from '../../burnside-collision/checks/Pair.mjs'

const read = file => readFileSync(join(process.argv[2], file + '.tsv'), 'utf8')
  .trimEnd().split('\n').slice(1).map(s => s.split('\t'))
const names = read('extended-inputs').map(a => a[0])
const edges = read('extended-targets')
const pairs = new Set(edges.map(([l, r]) => {
  assert(names.indexOf(l) > names.indexOf(r) && names.includes(r))
  return l + '/' + r
}))
assert.equal(new Set(names).size, 31)
assert.equal(pairs.size, 465)
assert.equal(edges.length, 465)
assert.equal(edges.filter(a => !a[2].startsWith('open-')).length, 405)

const flip = c => c === c.toUpperCase() ? c.toLowerCase() : c.toUpperCase()
function reduce(s) {
  const out = []
  for (const c of s) {
    if (out.at(-1) === flip(c)) out.pop()
    else out.push(c)
  }
  return out.join('')
}
function cyclic(s) {
  let i = 0
  while (2*i < s.length && s[i] === flip(s.at(-1-i))) ++i
  return s.slice(i, s.length-i)
}
// Keep the free word and the collected image together.
const x = ['x', [1]], y = ['y', [2]]
const inverse = ([w, v]) => [[...w].reverse().map(flip).join(''), inv(v)]
const prod = (...a) => [reduce(a.map(e => e[0]).join('')), mul(...a.map(e => e[1]))]
const pow = (a, n) => prod(...Array(Math.abs(n)).fill(n < 0 ? inverse(a) : a))
const by = (a, b) => prod(inverse(b), a, b)
const bracket = (a, b) => prod(inverse(a), by(a, b))
const boundary = v => prod(x, v, inverse(x), inverse(v))
function grid(p, g) {
  const L = a => by(p, a), r = L(L(g))
  const reps = [['g', r], ['q', L(r)], ['r', L(L(r))], ['R', L(L(inverse(r)))],
    ['r^2', L(L(pow(r, 2)))], ['r^-2', L(L(pow(r, -2)))]]
  const out = new Map([['1', p]])
  for (const [k, h] of reps) for (const j of [0, 1, 2, -2, -1])
    out.set(k + '(' + j + ')', by(h, pow(p, j)))
  assert.deepEqual([...out.keys()], names)
  return out
}
function test(label, p, g) {
  const out = grid(p, g)
  const distinct = n => new Set([...out.values()].slice(0, n).map(e => e[1].join())).size
  let old = 0, hits = 0, good = 0, min = Infinity, at
  for (const [l, r, reason] of edges) {
    const a = out.get(l), b = out.get(r)
    if (a[1].join() !== b[1].join()) continue
    ++hits
    if (names.indexOf(l) < 21) ++old
    if (reason.startsWith('open-')) continue
    ++good
    const w = cyclic(reduce(a[0] + inverse(b)[0]))
    assert(w.length > 0)
    if (w.length < min) { min = w.length; at = [l,r] }
  }
  const numbers = [distinct(21), old, distinct(31), hits, good, min]
  console.log(label, numbers.join(' '), at?.join(' vs ') ?? '-')
  return numbers
}

const table = [
  [21,0,31,0,0,Infinity], [13,20,15,40,40,128],
  [7,65,7,220,180,128], [2,130,2,335,275,128]
]
const marked = boundary(by(x,y))
assert.equal(marked[0], 'xYxyXYXy')
for (const [name, p, shift] of [['pair',y,0], ['boundary',boundary(y),1], ['marked',marked,3]]) {
  let g = x
  for (let j = 0; j < 4; ++j) {
    const expected = [...(table[j+shift] ?? [1,210,1,465,405,0])]
    if (name === 'boundary') expected[5] = 112
    if (name === 'marked') expected[5] = [52,52,104,208][j]
    assert.deepEqual(test(name + j, p, g), expected)
    g = bracket(g, p)
  }
}
function check(p, n, length) {
  let g = x
  for (let i=0; i<n; i++) g = bracket(g,p)
  const w = bracket(bracket(g,p),p)
  const c = bracket(p,by(p,g))
  assert.deepEqual(c, by(w,inverse(bracket(g,p))))
  assert.equal(cyclic(c[0]).length,length)
  assert.deepEqual(w[1],[])
  if (length === 52) {
    assert.equal(cyclic(w[0]), 'XYXyxxYxyXYXyXYxyxxYXyXYxyXYXyxYxyxYXyXXYxyxYXyxYxyX')
    assert.equal(w[0].length,90)
  }
}
check(marked,1,52)
check(marked,3,208)
check(boundary(y),3,112)
assert.deepEqual(by(marked,pow(x,2)), bracket(bracket(y,x),x))
