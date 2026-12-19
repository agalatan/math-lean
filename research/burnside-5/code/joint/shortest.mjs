// codex-8e3d · math-lean #74 · Node.js 20+, built-ins only.
// Run: node research/burnside-5/code/joint/shortest.mjs
// One CPU, about 24 MiB for the two large typed arrays plus the JS runtime.
// No files read or written. Target t* from Burnside-Joint, page 4.
//
// Enumerate every shortest spelling in the free class-three exponent-five
// group on a,b,c. Use Magnus letters 1+X and truncate after degree 3.

import assert from 'node:assert/strict'

const alphabet = 'abcABC'
const flip = c => alphabet[(alphabet.indexOf(c) + 3) % 6]
const reverse = s => [...s].reverse().join('')
const inverse = s => [...s].reverse().map(flip).join('')
const comm = (u, v) => inverse(u) + inverse(v) + u + v
const target = comm(comm('a', 'b'), 'ABBc') +
  comm(comm('a', 'c'), 'Abbc') + comm(comm('b', 'c'), 'BCC')
const example = 'AABAACCaBcAAbcbcBCb'
const balanced = 'aCaCbccAABBcBabbbCAB'
const profile = s => [...'abc'].map(c => [...s].reduce((n, d) =>
  n + Number(d === c) - Number(d === flip(c)), 0)).join(',')

// Independent dictionary multiplication, storing all 40 coefficients.
const monomials = ['']
for (const w of monomials) {
  if (w.length < 3) for (const c of 'abc') monomials.push(w + c)
}
assert.equal(monomials.length, 40)
function full(s) {
  let poly = Object.fromEntries(monomials.map(w => [w, w === '' ? 1 : 0]))
  for (const letter of s) {
    assert.ok(alphabet.includes(letter))
    const c = letter.toLowerCase()
    const factor = c === letter ? [1] : [-1, 1, -1]
    const next = { ...poly }
    for (const w of monomials) {
      if (!poly[w]) continue
      for (let r = 1; r <= factor.length && w.length + r <= 3; r++) {
        const key = w + c.repeat(r)
        next[key] = (next[key] + 5 + factor[r - 1] * poly[w]) % 5
      }
    }
    poly = next
  }
  return poly
}
const goal = full(target)
assert.deepEqual(full(example), goal)
assert.deepEqual(full(balanced), goal)
assert.equal(balanced.length, 20)
assert.equal(profile(balanced), '0,0,0')
for (const w of monomials) if (w && w.length < 3) assert.equal(goal[w], 0)

// Equal full tensors imply equal keys. Retain every match and recheck
// all 40 coordinates at the end. Include aa and bb for prefix closure.
const keyWords = ['a', 'b', 'c', 'ab', 'ac', 'bc',
  'aab', 'aac', 'abb', 'abc', 'acb', 'acc', 'bbc', 'bcc']
const labels = [...keyWords, 'aa', 'bb', '']
const index = w => labels.indexOf(w)
const prefix = labels.map(w => index(w.slice(0, -1)))
assert.ok(prefix.every(i => i >= 0))
const delta = keyWords.map(w => goal[w])
const coeff = new Uint8Array(labels.length)
coeff[index('')] = 1

// For multiplication by 1+X, visit longer words first to use the old
// prefix coefficients. For division, visit shorter words first so each
// updated prefix is already the coefficient in the quotient.
const updates = [...alphabet].map((c, i) => labels
  .filter(w => w.endsWith(c.toLowerCase()))
  .sort((a, b) => i < 3 ? b.length - a.length : a.length - b.length)
  .map(index))
function append(i) {
  const scale = i < 3 ? 1 : 4
  const indices = updates[i]
  for (let j = 0; j < indices.length; j++) {
    const k = indices[j]
    coeff[k] = (coeff[k] + scale * coeff[prefix[k]]) % 5
  }
}

// Search L R^-1 = t*. Since t* has no terms of degrees 1 and 2,
// the signature of t* R just adds the degree-three correction.
// Base-five keys are below 5^14, exact as JS integers.
function signature(right) {
  let k = 0
  for (let i = 0; i < keyWords.length; i++) {
    k = 5 * k + (right ? (coeff[i] + delta[i]) % 5 : coeff[i])
  }
  return k
}
function decode(code) {
  let w = ''
  while (code > 1) {
    w = alphabet[code % 6] + w
    code = Math.floor(code / 6)
  }
  assert.equal(code, 1)
  return w
}

const population = d => 1 + 6 * (5 ** d - 1) / 4
const left = new Float64Array(population(9))
const width = 5 ** 6
const offsets = new Uint32Array(5 ** 8 + 1)
const matches = new Map()
export const solutions = new Set()
let leftCount = 0
let rightCount = 0
function present(key) {
  const bin = Math.floor(key / width)
  let lo = offsets[bin], hi = offsets[bin + 1]
  while (lo < hi) {
    const mid = (lo + hi) >>> 1
    if (left[mid] === key) return true
    if (left[mid] < key) lo = mid + 1
    else hi = mid
  }
  return false
}

// A shortest word is freely reduced. Every such word through length 19
// splits with |L| <= 9, |R| <= 10. Only immediate inverses are pruned.
// Encode each spelling in base six with an initial sentinel digit 1.
function visit(remaining, banned, code, phase) {
  const key = signature(phase === 1)
  if (phase === 0) {
    left[leftCount++] = key
  } else if (phase === 1) {
    rightCount++
    if (present(key)) {
      if (!matches.has(key)) matches.set(key, [])
      matches.get(key).push(code)
    }
  } else if (matches.has(key)) {
    const l = decode(code)
    for (const r of matches.get(key)) {
      const w = l + inverse(decode(r))
      assert.deepEqual(full(w), goal, 'signature collision on ' + w)
      assert.equal(w.length, 19, 'shorter word: ' + w)
      assert.ok(!solutions.has(w))
      solutions.add(w)
    }
  }
  if (!remaining) return
  for (let i = 0; i < 6; i++) {
    if (i === banned) continue
    const undo = (i + 3) % 6
    append(i)
    visit(remaining - 1, undo, 6 * code + i, phase)
    append(undo)
  }
}

visit(9, -1, 1, 0)
assert.equal(leftCount, 2929687)
left.sort()
let distinct = 0
for (let i = 0; i < left.length; i++) {
  if (i === 0 || left[i] !== left[i - 1]) distinct++
  offsets[Math.floor(left[i] / width) + 1]++
}
assert.equal(distinct, 2047673)
for (let i = 1; i < offsets.length; i++) offsets[i] += offsets[i - 1]
visit(10, -1, 1, 1)
assert.equal(rightCount, population(10))
// Revisit all left spellings. No deduplication by key on either side.
visit(9, -1, 1, 2)
assert.equal(solutions.size, 646)
assert.ok(solutions.has(example))

// Check every rotation and reversal explicitly. Canonical representatives
// use the ordinary ASCII order, with capitals preceding lower case.
const representatives = new Set()
const sums = {}
for (const w of solutions) {
  const orbit = new Set()
  for (const s of [w, reverse(w)]) {
    for (let i = 0; i < s.length; i++) orbit.add(s.slice(i) + s.slice(0, i))
  }
  assert.equal(orbit.size, 38)
  for (const s of orbit) assert.ok(solutions.has(s))
  representatives.add([...orbit].sort()[0])
  const key = profile(w)
  sums[key] = (sums[key] ?? 0) + 1
}
assert.equal(representatives.size, 17)
assert.deepEqual(sums, {
  '5,0,0': 38, '-5,0,0': 228, '0,5,0': 114, '0,-5,0': 190, '0,0,5': 76,
})
console.log('Freely reduced halves:', leftCount, rightCount)
console.log('Distinct left signatures:', distinct)
console.log('Minimum length 19, words:', solutions.size, 'orbits:', representatives.size)
console.log('Signed exponent sums:', sums)
console.log('Minimum balanced length 20, witness:', balanced)
for (const s of [...representatives].sort()) console.log(s)

// Column 1 is the target, followed by three pairs of commutator operands.
// Check the certificates directly in C5 * C5 * C5. Replace a letter by
// four copies of its inverse if its sign occurs five times more often
// to obtain a balanced spelling. Pair inverse letters, cut crossing
// pairs, then reduce the resulting factors. Only the identities are needed.
const certificates = `
AABAACCaBcAAbcbcBCb B,aab BAbccAb,BAbcbABab Bcab,BcBCb
AABAACCaCBcbcBAAbbc ACCaCBcbcBBA,ACCaCBcbcBAAbbCBCbcAcca CBa,CBccbc bc,c
AABBcBaBBCABaCaCbcc BBCABaa,BBCABabCBBacbb Abb,ca CCa,Cbcc
AABBcBaCCaCaBAcbcBB CCaa,CCabCbbcc bbcc,bbcBCabAcbC AcbC,b
AABccBBCaBCBABaCacb BCBABaa,BCBABacbbCCbbabcb BCbccBBCCbbcb,BCbccBBCCaBccbbCCBcb BccBcb,BCbbcb
AACBBccBaBCBABaCacb BCBABaa,BCBABabCCbbcbabcb BCbccBCabcb,BCbccBCaBcbcbCCBcb BccBcb,BCCbcb
AACBCaCAcABABccbAbb caa,cAAcAcb aCaBABccbAC,aCaBABccbAbcaBCCbabAcA BccA,BccbACb
AAbbAbCBCaCAcABABcc bb,aaBB CaCAcABABB,CaCAcABABcBAbaCacAc CBcAc,CBabc
AAbcaCaBAcBccBcabcb Caa,CaCBc BCCBc,BCCBCbCabcb BCBAbCabcb,BCBACabcb
AAbcbacBcbcaCaBAcBc cBcbcaa,cBcbcaBCBCBCbC CbC,CCB B,AcBc
ABABACBACAbbCAcbcac BAA,BAbAAb CAcbAAb,CAcbAABacabac Cbac,Cacac
ABABACBCaCAcbAbbAcc BAA,BAbAAb CAcbAbb,AcbcbAABaBCac Cbac,CaBCBc
ABBaBcAcBBaCBCabcAC a,bb BB,CaC aC,abcAC
ABCbababcacbcACbbAC ba,c acbcACBBc,acbcACbbAbcaCBCA A,CBC
ABaacabbaacacBCbCBC cAA,cabAAC cacaaC,cacaBaCAC cbcBAC,cbcBCbCBC
ACaCBCbababccAbbAbc CBCbababa,CBCbababcBABABcbc AbbAbcbc,AbbAbcABABBaBBa BBa,ba
ACaCBCbabcAbbAbccab CBCbaba,CBCbabcBABcbc cbc,caBBaBAB b,ABB
aCaCbccAABBcBabbbCAB AcA,ACBc c,B bab,bbCAB
`
function reduce(w) {
  let s = ''
  for (const c of w) {
    assert.ok(alphabet.includes(c))
    if (s.endsWith(flip(c))) s = s.slice(0, -1)
    else if (s.endsWith(c+c)) s = s.slice(0, -2) + flip(c) + flip(c)
    else s += c
  }
  return s
}
const covered = new Set()
for (const line of certificates.trim().split('\n')) {
  const [w, ...args] = line.split(' ')
  assert.equal(args.length, 3)
  const factors = args.map(pair => {
    const [a,b,...rest] = pair.split(',')
    assert.ok(a && b && !rest.length)
    return comm(a,b)
  })
  assert.equal(reduce(factors.join('')), reduce(w))
  covered.add(w)
}
assert.deepEqual(covered,new Set([...representatives,balanced]))
console.log("Products of three commutators verified for all representatives and the balanced word.")
