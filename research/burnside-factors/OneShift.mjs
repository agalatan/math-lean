// codex-8e3d, #341. Free reductions and external HWW checks.
import assert from 'node:assert/strict'
import {a,h as b,mul,pow,inv,bracket,first,one,extend,apply,checkImages} from '../burnside-pentagon/collect.mjs'

const flip = t => String.fromCharCode(t.charCodeAt(0)^32)
const I = w => [...w].reverse().map(flip).join('')
function red(w) {
  const stack = []
  for (const t of w) {
    if (stack.at(-1) === flip(t)) stack.pop()
    else stack.push(t)
  }
  return stack.join('')
}
function cyclic(w) {
  w = red(w)
  while (w && w.at(0) === flip(w.at(-1))) w = w.slice(1,-1)
  return w
}
const conj = (w,t) => red(I(t)+w+t)
const range = [0,1,2,3,4]
const units = range.slice(1)
const norm = (w,k) => range.map(i => [...w].map(t =>
  'abcde'[('abcde'.indexOf(t) + k*i)%5]).join('')).join('')

// Row letters a,b,c,d,e. Substitute e = DCBA, using the first norm.
assert.equal(norm('a',1),'abcde')
const sub = (w,k) => red(norm(w,k).replaceAll('e','DCBA'))
const th = w => 'd'+w+'D'
const T = 'ACabc', C = 'CCBBAbc', R = 'AACCabc'
assert.equal(sub('a',3),red('a'+th('b')+'CBAc'))
assert.equal(red('a'+T+'CBAc'),'')
assert.equal(sub('aa',1),red('aabbcc'+th('CBA')+'CBA'))
assert.equal(red('aabbcc'+C+'CBA'),'')
assert.equal(sub('aa',3),red('aa'+th(th('bb')+'CBA')+'CBAcc'))
assert.equal(red(T+T+'CBA'),'ACabcAC')
assert.equal(red('aa'+R+'CBAcc'),'')
assert.equal(sub('aad',1),red('aa'+th('bb')+'CBAcca'+th(th('b')+'CBA')+'CBAc'))
assert.equal(red(T+'CBA'),'AC')
const S = 'ACaCBAcACabc'
assert.equal(red('aa'+T+T+'CBAcca'+S+'CBAc'),'')
assert.equal(red(I('AC')+'ACabcAC'+I('AC')+'CBA'),'')
const row = 'AcaCabcAcACaCabcAcaCCBBA'
assert.equal(cyclic(I(S)+R+I(S)+C),row)
const L = 'cACa'
const compact = cyclic(conj(L,'aC')+L+I(conj(L,'ab')+conj(L,'CB')))
assert.equal(compact.length,row.length)
assert.ok((row+row).includes(compact))
const W = (t,k=1) => conj('c'.repeat(k)+'A'.repeat(k),t)
const U = (t,k=1) => conj('C'.repeat(k)+'a'.repeat(k),t)
const grid = cyclic(U('b',2)+W('B',2)+I(U('b').repeat(2)+W('').repeat(2)+
  U('').repeat(2)+W('B').repeat(2)))
assert.equal(grid.length,row.length)
assert.ok((row+row).includes(I(grid)))
// A second independent relation. Lowercase tokens r,s,t,h,k are five row norms.
const norms = {r:norm('a',1),s:norm('a',3),t:norm('ad',2),h:norm('a',4),k:norm('ad',4)}
const cert = 'aCBArcAsCRabcAtBcbHaBCRabcAsCK'
const expand = rels => red([...cert].map(t => {
  const name = t.toLowerCase()
  if (!(name in norms)) return t
  if (!rels) return ''
  return name === t ? norms[name] : I(norms[name])
}).join(''))
const second = 'aCBAcACabcABcbaBCabcAC'
assert.equal(expand(true),'')
assert.equal(expand(false),second)
console.log('Five norms, 22-letter relation verified.')
console.log('Five norms, 24-letter relation, commutator and grid forms verified.')

// The HWW marking takes the first two pc generators as a,b.
const cj = (w,t) => mul(inv(t),w,t)
const y = cj(b,inv(a)), z = cj(y,inv(a))
function val(w,...xs) {
  return mul(one,...[...w].map(t => {
    const x = xs[t.toLowerCase().charCodeAt(0)-97]
    return t < 'a' ? inv(x) : x
  }))
}
const by = w => val(w.replaceAll('b','a').replaceAll('B','A')
  .replaceAll('y','b').replaceAll('Y','B'),b,y)
const target = 'byBBYbybYBBybY'
const witness = 'bbybyBYYBBYYbbYbYByyBByy'
assert.equal(target.length,14)
assert.equal(witness.length,24)
const u = by(target)
assert.deepEqual(cj(u,z),by(witness))
let E = b
for (let i=0;i<4;i++) E = bracket(E,y)
assert.deepEqual(bracket(u,mul(z,y)),pow(E,2))
assert.deepEqual(bracket(u,mul(pow(z,3),pow(y,3))),E)

// Exhibit a D_R word in every case and exclude the entire D_R conjugacy orbit.
function shifted(i,j) {
  const x = pow(b,i), t = pow(y,j), v = cj(x,inv(t))
  const p = mul(x,inv(v)), q = mul(inv(v),x)
  const r = mul(p,q,inv(p),inv(q))
  if (i===1 && j===1) assert.deepEqual(r,u)
  const B = bracket(r,b), Y = bracket(r,y)
  assert.equal(first(r),22)
  assert.equal(first(bracket(r,z)),28)
  for (const w of [B,Y]) for (const g of [b,y]) assert.deepEqual(bracket(w,g),one)
  const orbit = new Set()
  for (const k of range) for (const l of range)
    orbit.add(String(mul(r,pow(B,k),pow(Y,l))))
  assert.equal(orbit.size,25)
  for (const k of units) {
    const value = cj(r,pow(z,k))
    assert.deepEqual(value,mul(cj(r,pow(y,5-k)),pow(E,(2*k*i**3*j**2)%5)))
    assert.ok(!orbit.has(String(value)))
  }
}
for (const i of units) for (const j of units) shifted(i,j)
console.log('Literal witness, Engel corrections and 64 shifts outside their 25-element orbits verified.')

// The two coordinates of the independent triple. The pair maps on (x,z)
// and (y,z) are checked against the entire pc table.
for (const [images,x] of [[extend(pow(a,3),b),b],[extend(one,y),y]]) {
  checkImages(images)
  assert.deepEqual(apply(images,x),x)
  assert.deepEqual(apply(images,z),y)
}
const line = (v,q,d,e) => mul(one,...range.flatMap(k => [
  cj(v,pow(y,(15-d+(2-q)*k)%5)),inv(cj(b,pow(y,(25-e-q*k)%5)))]))
for (const v of [z,y]) for (const q of range)
  for (const d of range) for (const e of range) assert.deepEqual(line(v,q,d,e),one)
assert.equal(first(mul(cj(u,z),inv(cj(u,y)))),31)
assert.deepEqual(val(row,b,y,z),one)
assert.deepEqual(val(second,b,y,z),one)
assert.equal(first(val(row,b,y,y)),14)
console.log('All 125 lines in both coordinates, pair maps and failed membership. Row detects slot 14.')
