// codex-8e3d, #369. Elimination and partial transport adapted from
// LocalOrbit.mjs by codex-2127. No assumption of formal independence.
import {execFileSync} from 'node:child_process'
import assert from 'node:assert/strict'
const letters = 'aAbBcC'
const inv = w => Array.from(w, c => letters[letters.indexOf(c) ^ 1]).reverse().join('')
const W = [''], edge = [[]], piv = []
const e = i => [i, 1]
const inverseMod5 = [0, 1, 3, 2, 4]
let rank = 0
// Each column occurs at most once in an input vector. At most thirteen
// such vectors and one subtraction per pivot, with summands <= 16.
const r = new Int32Array(4096)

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

const roots = ['a','b','c']
for (const [a,b] of ['ab','ac','bc']) {
  for (const x of [a,a+a,inv(a),inv(a+a)]) {
    for (const y of [b,b+b,inv(b),inv(b+b)]) roots.push(x+y, y+x)
  }
}

// The pair calculation proves these relations on actual vectors, even when
// the listed words become dependent. Load its reduction matrices directly.
const py = `
import json
from TwoStepRank import words, T, U
print(json.dumps([words, T, U]))
`
const output = execFileSync('python3', ['-B','-c',py], {
  cwd: new URL('.', import.meta.url), encoding: 'utf8'
})
const [pairWords, T, U] = JSON.parse(output.trim().split('\n').at(-1))
assert.equal(pairWords.length, 12)

const horizontal = ['']
for (let i = 0; i < 3; i++)
  for (const w of horizontal.slice()) if (w.length === i)
    for (const c of 'bBcC') if (!w.endsWith(inv(c))) horizontal.push(w+c)

const substitutions = []
for (const v of horizontal) for (const u of horizontal) {
  if (!u || v.length + u.length > 4) continue
  const p = 'a'+v
  const sub = w => [...w].map(c => ({a:p, b:u, A:inv(p), B:inv(u)})[c]).join('')
  substitutions.push({steps:[p,u], basis:pairWords.map(sub)})
}

function scale(v, k) {
  return v.map((x, i) => i%2 ? x*k%5 : x)
}

function pairs() {
  for (const {steps,basis} of substitutions) {
    const vs = basis.map(w => act(e(0), w))
    for (let i = 0; i < 12; i++) if (vs[i]) {
      for (const j of [0,1]) {
        const key = steps.join('/')+'#'+i+':'+j
        if (seen.has(key)) continue
        const row = (j ? U : T)[i]
        if (row.some((k,l) => k && !vs[l])) continue
        const v = act(vs[i], steps[j])
        if (!v) continue
        const terms = [v]
        row.forEach((k,l) => { if (k) terms.push(scale(vs[l], 5-k)) })
        sum(terms, true)
        seen.add(key)
      }
    }
  }
}

const seen = new Set()

function close(old) {
  let last
  do {
    last = rank
    pairs()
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
        if (piv[i]) break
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

for (let n = 1; n <= 7; n++) {
  const old = W.length
  for (let i = 0; i < old; i++) for (let t = 0; t < 6; t++) {
    if (piv[i] || edge[i][t] !== undefined) continue
    const k = W.length
    assert(k < r.length)
    edge[i][t] = k
    W.push(W[i]+letters[t])
    edge[k] = []
    edge[k][t ^ 1] = i
  }
  if (n <= 2) {
    const prefix = n === 1 ? '' : 'a'
    for (const c of 'bBcC') {
      const i = W.indexOf(prefix+c), j = W.indexOf(prefix)
      assert(i >= 0 && j >= 0)
      sum([e(i),[j,4]], true)
    }
  }
  close(old)
  const live = W.length-rank
  console.log(n, W.length, live)
  assert.equal(live, [1,3,8,24,80,178,52,48][n])
}
for (let i = 0; i < W.length; i++) {
  for (const [t,j] of edge[i].entries()) if (j !== undefined) {
    assert.equal(edge[j][t^1], i)
    assert(W[j] === W[i]+letters[t] || W[i] === W[j]+letters[t^1])
  }
  if (!piv[i]) for (const c of letters) assert(act(e(i), c))
}
assert.equal(W.length, 1017)

// Longer norms after the six signed appends are available.
let level = ['']
for (let n = 1; n <= 6; n++) {
  level = level.flatMap(w => [w+'a', w+'b', w+'c'])
  roots.push(...level)
  if (n >= 3) {
    close(W.length)
    console.log('positive norms through', n, 'remaining', W.length-rank)
  }
}

const base = W.map((_,i) => i).filter(i => !piv[i])
for (const i of base) for (const c of letters) assert(act(e(i), c))

// A second elimination, using only linear combinations of given vectors
// and their positive b,c images. Never transport a dependence found here.
function span(seed) {
  const basis = [], rows = []
  function insert(v) {
    v = sum([v])
    while (v.length && rows[v[0]]) {
      v = sum([v, scale(rows[v[0]], 5-v[1])])
    }
    if (v.length) {
      v = scale(v, inverseMod5[v[1]])
      rows[v[0]] = v
      basis.push(v)
    }
  }
  for (const v of seed) insert(v)
  for (let i = 0; i < basis.length; i++) {
    for (const c of 'bc') insert(act(basis[i], c))
  }
  return basis
}

const at = w => act(e(0), w)
const Z = span([at('A')]), Y = span([at('aa')])
const L = span(['','a','aa','A','AA'].map(at))
const M = span([...L, ...Z.map(v => act(v,'a')), ...Y.map(v => act(v,'A'))])
console.log('dimensions Z, Y, L, M in formal coordinates', Z.length, Y.length, L.length, M.length)
assert.equal(M.length, base.length)
assert.deepEqual([Z.length, Y.length, L.length, M.length], [7,7,16,29])

// Recheck the formal columns independently as an extremal example.
// A matrix row represents the right action on a basis vector.
const n = base.length
assert.equal(base[0], 0)
const eye = Uint16Array.from({length:n*n}, (_,i) => +(i%(n+1) === 0))

function mul(a, b) {
  const v = new Uint16Array(n*n)
  // Each entry is at most 29*4*4 before reduction.
  for (let i = 0; i < n*n; i += n) for (let k = 0; k < n; k++) {
    const f = a[i+k]
    if (f) for (let j = 0; j < n; j++) v[i+j] += f*b[k*n+j]
  }
  for (let i = 0; i < n*n; i++) v[i] %= 5
  return v
}

const delta = a => Uint16Array.from(a, (x,i) => (x+5-eye[i])%5)
const mats = {}
for (const c of letters) {
  const m = new Uint16Array(n*n)
  base.forEach((v,i) => {
    const w = act(e(v), c)
    for (let j = 0; j < w.length; j += 2) {
      const k = base.indexOf(w[j])
      assert(k >= 0)
      m[i*n+k] = w[j+1]
    }
  })
  mats[c] = m
}
for (const c of 'abc') assert.deepEqual(mul(mats[c], mats[inv(c)]), eye)
const row = w => [...w].reduce((z,c) => mul(z,mats[c]), eye).slice(0,n)
for (const w of ['b','c','ab','ac']) assert.deepEqual(row(w), row(w.slice(0,-1)))
for (const [i,t] of base.entries()) assert.deepEqual(row(W[t]), eye.slice(n*i,n*i+n))

// P is a positive product and Q is the product of the associated differences.
let norms = 0
function check(P, Q, depth) {
  if (depth === 9) {
    assert(!Q.some(Boolean))
    return
  }
  const R = delta(P), S = mul(R,R)
  assert(!mul(S,S).some(Boolean))
  norms++
  for (const c of 'abc') check(mul(P,mats[c]), mul(Q,delta(mats[c])), depth+1)
}
check(eye, eye, 0)
assert.equal(norms, 9841)
console.log('Positive norms verified', norms)
