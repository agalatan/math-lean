// research/burnside-star/cancellation/RowDegree.mjs
// codex-c94b, #741. Seven-letter Lie calculation over F_5.
import assert from 'node:assert/strict'

// Sparse associative expansions. Coefficients in maps are signed residues.
function add(a, b, scale = 1) {
  const out = new Map(a)
  for (const [w, c] of b) {
    const r = ((out.get(w) ?? 0) + scale * c) % 5
    if (r) out.set(w, r)
    else out.delete(w)
  }
  return out
}
function mul(a, b) {
  const out = new Map()
  for (const [x, c] of a) for (const [y, d] of b) {
    const w = x+y, r = ((out.get(w) ?? 0) + c*d) % 5
    if (r) out.set(w, r)
    else out.delete(w)
  }
  return out
}
const scale = (a, t) => add([], a, t)
const sum = list => list.reduce((a,b) => add(a,b), new Map())
const bracket = (a,b) => add(mul(a,b), mul(b,a), -1)
const letters = [...'abcd'].map(w => new Map([[w,1]]))
const y = [...letters, scale(sum(letters), -1)]
const inv = [0,1,3,2,4]

// Columns are coefficients of words strictly smaller than every proper
// nonempty suffix. For a full-rank lower bound only their count matters.
const columns = new Map()
for (let i=0; i<4**7; ++i) {
  const w = i.toString(4).padStart(7,'0').replace(/./g, c => 'abcd'[+c])
  if ([...w].every((_,j) => !j || w < w.slice(j))) columns.set(w,columns.size)
}
const dim = columns.size
assert.equal(dim,(4**7-4)/7)
const pivots = []
let rank = 0
function insert(poly) {
  const a = new Uint8Array(dim)
  for (const [w,c] of poly) {
    assert.equal(w.length,7)
    if (columns.has(w)) a[columns.get(w)] = (c+5)%5
  }
  for (let i=0; i<dim; ++i) if (a[i]) {
    const p = pivots[i]
    if (!p) {
      const row = [], t = inv[a[i]]
      for (let j=i; j<dim; ++j) if (a[j]) row.push(j,a[j]*t%5)
      pivots[i] = row
      ++rank
      return
    }
    const t = 5-a[i]
    for (let k=0; k<p.length; k+=2) {
      const j = p[k]
      a[j] = (a[j]+t*p[k+1])%5
    }
  }
}
function descendants(v, degree) {
  if (!v.size) return
  if (degree === 7) insert(v)
  else for (const e of letters) descendants(bracket(v,e),degree+1)
}
function check(label, expected) {
  console.log(label, rank, 'of', dim)
  assert.equal(rank,expected)
}

// Any Lie elements can be substituted into the polarized Engel identity.
// The following short list suffices. No basis assumption is needed.
const inputs = letters.slice()
for (let i=0; i<4; ++i) for (let j=i+1; j<4; ++j)
  inputs.push(bracket(letters[i],letters[j]))
for (let i=0; i<4; ++i) for (let j=i; j<4; ++j) for (let k=i+1; k<4; ++k)
  inputs.push(j<k ? bracket(letters[i],bracket(letters[j],letters[k]))
                  : bracket(bracket(letters[i],letters[j]),letters[k]))
const degree = v => v.keys().next().value.length
function polar(z, list) {
  if (!list.length) return z
  return sum(list.map((v,i) => polar(bracket(z,v),list.filter((_,k) => i!==k))))
}
function engel(z, list, start, d) {
  if (list.length === 4) return descendants(polar(z,list),d)
  for (let i=start; i<inputs.length; ++i) {
    const e = inputs[i]
    if (d+degree(e)+3-list.length>7) break
    engel(z,[...list,e],i,d+degree(e))
  }
}
for (const z of inputs) engel(z,[],0,degree(z))
check('Polarized Engel',1120)

// BCH to degree three, using exp(z)=1+z+z^2/2+z^3/6 and log(1+t).
function bch(list) {
  let a = new Map(), b = new Map(), c = new Map()
  for (const z of list) {
    const zz = mul(z,z)
    c = sum([c,mul(b,z),scale(mul(a,zz),3),mul(zz,z)])
    b = sum([b,mul(a,z),scale(zz,3)])
    a = add(a,z)
  }
  assert.equal(a.size,0)
  return [b,c] // no linear term, so log has the same degrees 2 and 3
}
const range = [0,1,2,3,4]
const [u1,v1] = bch(y)
const [u2,v2] = bch(range.map(i => y[2*i%5]))
descendants(u1,2)
check('First area',1760)
descendants(u2,2)
check('Second area',2118)
descendants(v1,3)
check('First cubic',2243)
descendants(v2,3)
check('Second cubic',2296)

// q=a b^(-1) a^(-1) b^(-2), step +3 in a_i=a^(b^i).
const [u,v] = bch(range.flatMap(i => [y[3*i%5],scale(y[(3*i+1)%5],-1)]))
assert.equal(add(add(u,u1,-4),u2,-2).size,0)
descendants(v,3)
check('Mixed cubic',dim)
