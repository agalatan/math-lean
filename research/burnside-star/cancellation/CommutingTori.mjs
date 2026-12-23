// research/burnside-star/cancellation/CommutingTori.mjs
// codex-c94b, task #725. Exact tests for commuting pairs in R(2,5).
import assert from 'node:assert/strict'
import { centralData } from '../lifts/ZeroPair.mjs'

const { table, collect, overlaps, fifth } = centralData
const weight = [0,1,1,2,3,3,4,4,4,5,5,6,6,6,6,7,7,7,7,8,8,8,8,
                9,9,9,9,9,9,10,10,10,11,11,12]
const defined = new Set([1, 2])
for (let i=1; i<=34; ++i) for (let j=i+1; j<=34; ++j) {
  const t = table[i][j]
  for (const n of t) assert.ok(weight[n] >= weight[i] + weight[j])
  if (t.length === 1 && weight[t[0]] === weight[i]+weight[j]) defined.add(t[0])
  if (i>=11) assert.equal(t.length, 0)
}
assert.equal(defined.size,34)

// Leading terms for the centralizer of a and for two invisible elements.
function leading(i, j, d, expected) {
  const counts = []
  for (let n=1; n<=34; ++n) if (weight[n] === d) {
    counts.push(table[i][j].filter(x=>x===n).length % 5)
  }
  assert.deepEqual(counts,expected)
}
leading(1,2,2,[1])
leading(1,3,3,[1,0])
leading(1,4,4,[1,0,0])
leading(1,5,4,[0,1,0])
leading(1,6,5,[0,0])
leading(1,7,5,[1,0])
leading(1,8,5,[0,1])
leading(1,6,6,[3,0,0,0])
leading(1,9,6,[1,0,0,0])
leading(1,10,6,[0,0,1,0])
leading(3,4,5,[3,0])
leading(3,5,5,[0,4])
const P = [6,9,9]
assert.equal(collect([...P,1])[0][26],2)
assert.equal(collect([1,...P])[0][26],0)
for (let j=11; j<=34; ++j) assert.ok(!table[1][j].includes(26))
console.log('Verified lower central weights, leading brackets and coordinate 26.')

// For a commuting pair (x,y), the correction of yx minus the correction
// of xy is the central class of (xy)^(-1) yx in the marked extension.
function parse(text) {
  return text.trim().split(/\s+/).flatMap(token => {
    const [index, exponent=1] = token.split('^').map(Number)
    assert.ok(index>=1 && index<=34 && exponent>=1 && exponent<=4)
    return Array(exponent).fill(index)
  })
}
function torus(text) {
  const [x,y] = text.split(':').map(parse)
  const [e,t] = collect([...y,...x])
  const [f,p] = collect([...x,...y])
  assert.deepEqual(e,f,text)
  return t.map((a,i)=>(a+5-p[i])%5)
}
function reduce(input, basis) {
  const v = input.slice()
  for (let i=0; i<v.length; ++i) if (v[i]) {
    const pivot = basis.get(i)
    if (!pivot) {
      const inverse = [0,1,3,2,4][v[i]]
      basis.set(i, v.map(x=>x*inverse%5))
      return true
    }
    const factor = 5-v[i]
    for (let j=i; j<v.length; ++j) v[j]=(v[j]+factor*pivot[j])%5
  }
  return false
}
const basis = new Map(overlaps)
assert.equal(basis.size,595-31)
const pairs = [
  '1 : 23',
  '1 : 25',
  '1 : 29',
  '1 : 32',
  '1 : 34',
  '2 : 28',
  '2 : 31',
  '2 : 33',
  '2 : 34',
  '3 : 24',
  '3 : 30',
  '5 : 18',
  '1 : 11^4 24 30',
  '1 : 16^4 26^2 31',
  '1 : 16^2 33',
  '2 : 14^4 17 18^2 20^2 21^3 22^2 24 25^3 26^4 27',
  '2 : 17^2 18^2 20 21^3 22 24^2 29',
  '2 : 14^3 17^2 18^4 20^4 21 22^4 24^4 25^4 26^3 30',
  '2 : 14 17^4 18^3 20^3 21^2 22^3 24^4 25^2 26 32',
  '3 : 15^4 16 19 20 21',
  '3 : 15^4 16 19 25',
  '3 : 17 18^4 20^2 22^2 26',
  '3 : 17^2 18^3 20^4 22^4 27',
  '4 : 12 13^2 15^4 16^2 20',
  '1 2 : 11^4 12^4 13^2 14^2 15^4 16^2 17^2 18^3 20^3 21^4 22^4 23^3 24^4 25^3 26 27',
  '1 2 : 11^4 12^4 13^2 14^2 15^4 16 17 18^2 20^3 21^3 22 23^2 24 25 26^4 30',
  '1 2^2 : 11 12^2 13 14^2 15^2 16 17^4 18^3 21^3 22^3 23 24 27',
]
for (const pair of pairs) assert.ok(reduce(torus(pair),basis),pair)
assert.equal(basis.size,595-4)
console.log('27 tori leave 4 dimensions in the overlap quotient.')

// Four independent mixed coefficients, the coefficient of A^k B^(5-k)
// in the degree-five part of (ab^s)^5 for k=1,2,3,4.
const mixed = new Map()
for (let s=1; s<=4; ++s) {
  const row = [1,2,3,4].map(k=>s**(5-k)%5)
  assert.ok(reduce(row,mixed))
}
assert.equal(mixed.size,4)
console.log('Mixed degree-five Magnus rank is 4.')

let target = fifth('baBA')
assert.ok(reduce(target,new Map(overlaps)))
for (const pair of [
  '3 : 20^2 21^2 24 25^3 26^2 27^4 30^3 31 32^4 33^4',
]) {
  const delta = torus(pair)
  target = target.map((x,i)=>(x+5-delta[i])%5)
}
assert.ok(!reduce(target,new Map(overlaps)))
console.log('A single explicit torus gives the fifth of baBA modulo overlap relations.')

// For the inner commutator only its R-coordinate matters, since any
// discrepancy in a central lift cancels in the outer commutator.
const w = parse('12 13^2 15^2 16^4 17^3 18^2 19^3 20^3')
const inverse = w.slice().reverse().flatMap(i=>[i,i,i,i])
const [inner] = collect([...inverse,3,3,3,3,...w,3])
const h = Array.from(inner).flatMap((n,i)=>Array(n).fill(i))
const engel = torus('3 : '+h.join(' '))
assert.ok(!reduce(fifth('baBA').map((x,i)=>(x+5-engel[i])%5),new Map(overlaps)))
console.log('For c=[b,a], the explicit double commutator [w,c,c] equals c^5.')

// A short choice of w=[u,v] directly in two letters.
// Inner brackets can be computed wholly in R.
const representative = letters => Array.from(collect(letters)[0]).flatMap((n,i)=>Array(n).fill(i))
const signed = text => representative([...text].flatMap(ch=>{
  assert.ok('aAbB'.includes(ch))
  const i = ch.toLowerCase()==='a' ? 1 : 2
  return ch===ch.toLowerCase() ? [i] : [i,i,i,i]
}))
const invR = seq => seq.slice().reverse().flatMap(i=>[i,i,i,i])
const bracketR = (x,y) => representative([...invR(x),...invR(y),...x,...y])
const U = 'baBAbabABB', V = 'bABBAAbaBABabbaa'
const u = signed(U), v = signed(V)
const short = bracketR(bracketR(u,v),[3])
const deltaShort = torus('3 : '+short.join(' '))
assert.ok(!reduce(fifth('baBA').map((x,i)=>(x+5-deltaShort[i])%5),new Map(overlaps)))
console.log('The two short words satisfy [u,v,c,c]=c^5 in the marked extension.')

// The class-three coordinates determine the weight-ten expression.
for (const [seq,idx] of [[u,5],[v,4]]) {
  assert.deepEqual(seq.filter(i=>i<=5),[idx])
}
console.log('The short inputs agree with [c,b] and [c,a] modulo weight four.')

// The four lifts of w all have the same image, including their torus.
let deep = [2]
for (let i=0; i<5; ++i) deep = bracketR(deep,[3])
assert.deepEqual(deep,[])

// Two equations related to the other two by an involution.
const mulR = (...seqs) => representative(seqs.flat())
const cjR = (x,g) => mulR(invR(g),x,g)
const midR = (x,y) => {
  const d = mulR(invR(x),y)
  return mulR(x,d,d,d)
}
const J = word => [...word].map(ch=>ch===ch.toLowerCase()
  ? ch.toUpperCase() : ch.toLowerCase()).join('')
const sw = cjR(bracketR(signed(J(U)),signed(J(V))),[2,1,3,3])
const W = midR(bracketR(u,v),sw)
let z = [3], d = [2,3,3,3], x, y
for (let i=1; i<=3; ++i) {
  x = cjR(z,d)
  y = cjR(z,invR(d))
  z = midR(x,y)
  d = mulR(invR(x),y)
}
assert.notDeepEqual(x,y)
assert.deepEqual(cjR(z,d),cjR(z,invR(d)))
const pairClass = (a,b) => torus(a.join(' ')+' : '+b.join(' '))
const diagonal = pairClass(x,cjR(x,W)), cross = pairClass(y,cjR(x,W))
const [zero, power] = collect(Array(5).fill(x).flat())
assert.ok(!zero.some(Boolean))
assert.ok(!reduce(diagonal.map((a,i)=>(a+power[i])%5),new Map(overlaps)))
const independent = new Map(overlaps)
for (const v of [diagonal,cross]) assert.ok(reduce(v,independent))
assert.ok(reduce(pairClass(x,y),new Map(overlaps)))
console.log('Four common lifts, distinct third pair, two independent tori and nonzero single test verified.')
