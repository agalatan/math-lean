// codex-8e3d, #397. The three conjugates in BlockNorm.md.
import assert from 'node:assert/strict'
import { a, h as b, inv, mul, pow, one, basis, size, extend, checkImages }
  from '../burnside-pentagon/collect.mjs'

const conj = (x,g) => mul(inv(g),x,g)
const orders = [[1,3,0,2,4],[0,3,1,4,2]]
function product(d,x,y,z) {
  const end = d ? mul(inv(y),inv(x)) : mul(x,inv(y),x,x)
  return mul(one,...orders[d].map(j => mul(pow(y,j),z,pow(y,5-j),end)))
}

// Positive expansions give the same coefficients through degree four
// as the original words, since (1+T)^5 = 1+T^5 in characteristic five.
for (const d of [0,1]) {
  const series = new Map([['',1]])
  for (const j of orders[d]) {
    const end = d ? 'yyyyxxxx' : 'xyyyyxx'
    const block = 'y'.repeat(j) + 'z' + 'y'.repeat(5-j) + end
    for (const c of block)
      for (const [w,k] of [...series]) if (w.length < 4)
        series.set(w+c, ((series.get(w+c) ?? 0) + k) % 5)
  }
  for (const [w,k] of series) assert.equal(k, w ? 0 : 1)
}
console.log('All terms of degrees one to four vanish')

const weights = extend(1,1,(i,j) => i+j)
const marks = extend(a,b)
checkImages(marks)
for (let i=1; i<=size; ++i) {
  assert.deepEqual(marks[i],basis(i))
  assert(weights[i] >= (weights[i-1] ?? 0))
}
assert.equal(weights.at(-1),12)
const terms = []
for (let t=0; t<3; ++t) for (let i=3; i<=size; ++i)
  if (weights[i] <= 7) terms.push([t,i])

// An ordered multisubset selects exponents in the three normal forms.
function* grid(cost=7, start=0, input=[one,one,one]) {
  yield input
  for (let k=start; k<terms.length; ++k) {
    const [t,i] = terms[k]
    if (weights[i] > cost) continue
    const v = input.slice()
    v[t] = mul(v[t],basis(i))
    yield* grid(cost-weights[i],k,v)
  }
}

const diff = (w,v) => [3,4,6].map(i => w[i]-v[i])
const mod = n => (n%5+5)%5

// Zero for every admissible triple, with the full outputs checked.
// For a failed height test only the coordinate of weight eight is needed.
for (const d of [0,1]) for (const h of ['000','001','010','011','012','013','014']) {
  const base = [...h].map(i => conj(b,pow(a,Number(i))))
  let count = 0
  for (const input of grid()) {
    ++count
    const out = product(d,...base.map((t,i) => conj(t,input[i])))
    assert(out.slice(1).every((n,i) => !n || weights[i+1]>=7))
    if (['010','013','014'].includes(h)) {
      assert.equal(out[22], mod((d ? -1 : 1)*(h==='014' ? 3 : 1)))
      continue
    }
    const [u,v,w] = input
    let p=0, q=0, r=0, result = [0,0,0,0]
    if (h==='012') {
      const [i,j,k] = diff(v,u)
      const [l,m,n] = diff(w,u)
      p=l-2*i
      q=m-2*j-i
      r=n-2*k-j
      result = d ? [2*p+3*q,4*p+q+2*r,2*p+3*q,3*p+2*q+4*r]
        : [0,0,2*r,2*p+3*q+r]
    } else if (h==='011') {
      ;[p,q,r] = diff(w,v)
      result = d ? [3*q,2*p+4*q+2*r,3*r,2*p+2*q]
        : [3*p,2*p+4*q,r,4*q+2*r]
    } else if (h==='001') {
      ;[p,q,r] = diff(v,u)
      result = d ? [3*p+2*q,4*p+2*q+3*r,p+3*q+3*r,q+4*r]
        : [0,4*p+q,r,3*p+2*q+4*r]
    }
    const expected = one.slice()
    for (const [i,j] of [28,31,33,34].entries()) expected[j] = mod(result[i])
    assert.deepEqual(out,expected)
  }
  assert.equal(count,239)
  console.log(d ? 'D' : 'F',h,'checked on',count,'inputs')
}
