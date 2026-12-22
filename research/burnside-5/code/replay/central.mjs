// research/burnside-5/code/replay/central.mjs
// codex-2127, #565. External replay of the rank and J₂ calculations, using only Node.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const read = path => readFileSync(new URL('../../' + path, import.meta.url), 'utf8')
const core = name => read('Burnside5/Core/' + name + '.lean')
const j2 = path => read('../burnside-infinity/j2/' + path)
const size = 34, width = size * (size - 1) / 2
const index = i => Number.isInteger(i) && 1 <= i && i <= size
const column = (a, b) => (a - 1) * (a - 2) / 2 + b - 1  // 1 ≤ b < a ≤ 34

// Compare the entire Lean literals with the JSON table and its defining pairs.
const table = JSON.parse(read('../burnside-pentagon/hww.json'))
assert(Array.isArray(table) && table.length === 151)
const tails = Array(width), parents = []
for (const rule of table) {
  assert(Array.isArray(rule) && rule.length === 2 && Array.isArray(rule[0]) && rule[0].length === 2)
  const [[a, b], tail] = rule
  assert(index(a) && index(b) && a > b && Array.isArray(tail) && tail.length > 0)
  assert(tail.every(i => index(i) && i > a))
  assert.equal(tails[column(a, b)], undefined, 'duplicate rule')
  tails[column(a, b)] = tail
  if (tail.length === 1) {
    assert.equal(parents[tail[0] - 3], undefined, 'duplicate defining pair')
    parents[tail[0] - 3] = [a, b]
  }
}
assert.equal(parents.filter(Boolean).length, size - 2)
const pair = ([a, b]) => '(' + a + ',' + b + ')'
const literal = (name, pattern) => core(name).replace(/\s/g, '').match(pattern)?.[1]
assert.equal(literal('HWWData', /deftable:.*?:=(\[.*?\])endBurnside\.PC/),
  '[' + table.map(([p, tail]) => '(' + pair(p) + ',[' + tail + '])').join() + ']')
assert.equal(literal('PCLifts', /defparents:.*?:=(\[.*?\])defLiftTest/),
  '[' + parents.map(pair).join() + ']')

// TDecode.words: little-endian base 32, bit 5 means another digit follows.
function decode(text) {
  let pos = 0
  function number() {
    let value = 0
    for (let scale = 1; scale <= text.length; scale *= 32) {
      const code = text.charCodeAt(pos++) - 48
      assert(0 <= code && code < 64, 'bad digit or truncated input')
      value += (code % 32) * scale
      assert(value <= text.length, 'oversize field')
      if (code < 32) {
        assert(scale === 1 || code > 0, 'noncanonical field')
        return value
      }
    }
    assert.fail('unterminated field')
  }
  assert.equal(number(), width)
  const words = Array.from({length: width}, () => Array.from({length: number()}, number))
  assert.equal(pos, text.length, 'trailing input')
  return words
}

// Stacks have top at the end. Count each nonempty-input transition exactly
// once. Reject unfinished runs, even if Lean could use the residual word.
function collect(left, word, fuel, row, sign) {
  const todo = word.slice().reverse()
  let used = 0
  while (todo.length) {
    if (++used > fuel) assert.fail('collector out of fuel')
    const b = todo.pop(), n = left.length, a = left[n - 1]
    if (n && a > b) {
      left.pop()
      const key = column(a, b), tail = tails[key]
      if (row) row[key] = (row[key] + sign) % 5
      if (tail) for (let i = tail.length - 1; i >= 0; --i) todo.push(tail[i])
      todo.push(a, b)
    } else if (n >= 4 && left[n - 4] === b) {
      left.length -= 4  // sorted, so the last four are all b
    } else left.push(b)
  }
  return used
}

assert.match(core('PCStep'), /witness parents 2500000\)/)
const counts = [0, 0, 0]
let maxSteps = 0
function relation([tag, ...args]) {
  const row = new Uint8Array(width)
  const [a, b, c] = args
  let u, v
  if (tag === 0) {
    assert(args.length === 2 && parents.some(([x, y]) => a === x && b === y))
    row[column(a, b)] = 1
  } else if (tag === 1) {
    assert(args.length === 3 && args.every(index) && c < b)
    u = args
    v = [a, c, b, ...(tails[column(b, c)] ?? [])]
    row[column(b, c)] = 4  // right side starts with the discrepancy e(b,c)
  } else {
    const sep = args.indexOf(0)
    assert(tag === 2 && sep >= 0 && sep < args.length - 1)
    v = args.slice(0, sep)
    const w = args.slice(sep + 1)
    assert(v.every(index) && w.every(index))
    u = v.concat(w, w, w, w, w)
  }
  if (u) {
    const l = [], r = []
    maxSteps = Math.max(maxSteps, collect(l, u, 2_500_000, row, 1),
      collect(r, v, 2_500_000, row, 4))
    assert.deepEqual(l, r, 'different collected sides')
  }
  counts[tag]++
  return row
}

// Dense forward elimination over F₅, with ascending triangular column order.
function rank(rows) {
  let pivots = 0
  for (let j = 0; j < width; ++j) {
    let i = pivots
    while (i < rows.length && !rows[i][j]) ++i
    if (i === rows.length) continue
    const pivot = rows[i]
    rows[i] = rows[pivots]
    rows[pivots++] = pivot
    const inverse = [0, 1, 3, 2, 4][pivot[j]]
    for (const row of rows.slice(pivots)) {
      if (!row[j]) continue
      const factor = 5 - row[j] * inverse % 5
      for (let k = j; k < width; ++k) row[k] = (row[k] + factor * pivot[k]) % 5
    }
  }
  return pivots
}

const rows = decode(read('data/central.txt')).map(relation)
assert.equal(rank(rows), width)
console.log('HWW rules', table.length, 'parent/triple/power rows', counts,
  'rank mod 5', width, 'max steps per side', maxSteps)

const word = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
const source = j2('lean/FiveCommutators.lean')
assert.equal(source.match(/def J2 : Word := \[([aAbB,]+)\]/)?.[1], [...word].join())
assert.equal(source.match(/theorem spelling : J2\.map encode = "([aAbB]+)"/)?.[1], word)
const claim = j2('lean/J2Infinite.lean')
assert.match(claim, /PC\.collect PC\.entry 50000000 \[\] \(ImageComm\.J2\.flatMap indices\) = \[\]/)
const letters = {a: [1], b: [2], A: [1,1,1,1], B: [2,2,2,2]}
for (const [letter, image] of Object.entries(letters))
  assert(claim.includes('| .' + letter + ' => [' + image + ']'))
const stack = [], prefixes = []
let steps = 0
for (let i = 0; i <= word.length; ++i) {
  // Collection never looks ahead. Keep both the stack and the remaining fuel.
  if (i) steps += collect(stack, letters[word[i - 1]], 50_000_000 - steps)
  const exponents = Array(size).fill(0)
  for (const x of stack) ++exponents[x - 1]
  prefixes.push([i, word.slice(0, i), ...exponents].join())
}
const header = ['length', 'signed prefix', ...Array.from({length: size}, (_, i) => 'x' + (i + 1))]
assert.deepEqual(j2('search/HWW/prefix.csv').replace(/\r?\n$/, '').split(/\r?\n/),
  [header.join(), ...prefixes])
assert.deepEqual(stack, [])
console.log('J₂ prefixes', prefixes.length, 'steps', steps, 'final stack empty')

// For independent marks v=a,w=b, check the exact first differing coordinate,
// separately from the GAP tests at the prescribed marks v=ab,w=ba.
const catalogue = read('../burnside-infinity/shlepkin/Shlepkin-89.csv').trimEnd().split(/\r?\n/)
const columns = catalogue.shift().split(',')
assert.deepEqual(columns.slice(11, 14), ['first_different_HWW_index_if_v_w_independent',
  'independent_left_exponent', 'independent_right_exponent'])
assert.equal(catalogue.length, 89)
function marked(s) {
  assert.match(s, /^[vw]+$/)
  const list = [], exps = Array(size).fill(0)
  collect(list, Array.from(s, c => c === 'v' ? 1 : 2), 50_000_000)
  for (const x of list) ++exps[x - 1]
  return exps
}
for (const line of catalogue) {
  const fields = line.split(',')
  assert.equal(fields.length, columns.length)
  const left = marked(fields[6]), right = marked(fields[7])
  const i = left.findIndex((e, j) => e !== right[j])
  assert(i >= 0)
  assert.deepEqual(fields.slice(11, 14), [i + 1, left[i], right[i]].map(String))
}
console.log('Shlepkin independent marks, first differences', catalogue.length)

// Tie the two different Lean words to the finite replay by free conjugacy.
const inverse = w => [...w].reverse().map(c => String.fromCharCode(c.charCodeAt(0) ^ 32)).join('')
const rotate = (w, n) => w.slice(n) + w.slice(0, n)
function spelling(file) {
  const s = core(file).match(/def letters := "([xyXY]+)"/)[1]
  assert.equal(s.length, 42)
  return s.replace(/[xyXY]/g, c => ({x: 'a', y: 'b', X: 'A', Y: 'B'})[c])
}
const script = read('code/replay/independent_checks.g')
const tests = [...script.matchAll(/\["(E[+-]|J[12]) ", "([aAbB]+)"\]/g)].map(m => [m[1], m[2]])
assert.equal(tests.length, 4)
assert.deepEqual(tests[0], ['E+', rotate(spelling('FortyTwo'), 5)])
assert.deepEqual(tests[1], ['E-', rotate(inverse(spelling('SecondFortyTwo')), 34)])
assert.deepEqual(tests[3], ['J2', word])
for (const [, s] of tests) assert(read('../burnside-guide/CRITERIA.md').includes('`' + s + '`'))
console.log('E+, E−, J₁, J₂ spellings matched')
