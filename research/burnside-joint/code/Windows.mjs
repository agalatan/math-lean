// research/burnside-joint/code/Windows.mjs
// Finite checks for WINDOWS and WALKS. No finite quotient is used here.
import assert from 'node:assert/strict'

const inv = w => [...w].reverse().map(c => c===c.toUpperCase()?c.toLowerCase():c.toUpperCase()).join('')
function product(...words) {
  const out=[]
  for(const w of words)for(const c of w){
    if(out.at(-1)===inv(c))out.pop()
    else out.push(c)
  }
  return out.join('')
}
const by = (a,b) => product(inv(b),a,b)
const bracket = (a,b) => product(inv(a),by(a,b))
const p = by('e','v')
const jMap = w => bracket('e',product('v',bracket(p,w)))
const digits = [0,1,2,3,4]
for(const i of digits)for(const j of digits) {
  const a='g'.repeat(i), b='g'.repeat(j)
  const cell=w=>by(product('e',jMap(product(a,w,'t',inv(b)))),b)
  const row=w=>by(by(p,a),w)
  const diff=product(row('w'),inv(row('u')))
  assert.equal(cell('w'),by(by(p,b),by(row('w'),'t')))
  assert.equal(product(inv(cell('u')),cell('w')),
    by(bracket(by(p,b),by(diff,'t')),by(row('u'),'t')))
}
// In the free group the five factors leave the terminal a^5.
for(let bits=0;bits<32;bits++) {
  let block='', factored=''
  for(const i of digits){
    const bit=bits>>i&1
    block+=bit?'b':'a'
    if(bit)factored=product(factored,'a'.repeat(i),'b','A'.repeat(i+1))
  }
  assert.equal(product(factored,'aaaaa'),block)
}
const order=[2,0,3,1,4], inversions=[]
for(const [i,t] of order.entries())for(const s of order.slice(0,i))
  if(s>t)inversions.push(''+t+s)
assert.deepEqual(inversions,['02','12','13'])
assert(order.every((x,i)=>x===(2+3*i)%5))

// Normalize the constant vector away at coordinate four.
const mod = k => (k%5+5)%5
const key = a => a.map(t=>mod(t-a[4])).join('')
const space=new Set()
for(let n=0;n<5**5;n++) {
  const a=digits.map(i=>Math.floor(n/5**i)%5)
  if(mod(a.reduce((x,y)=>x+y))===0)space.add(key(a))
}
assert.equal(space.size,125)
for(const r of digits)for(const d of digits.slice(1)) {
  const plane=new Set()
  for(const x of digits)for(const y of digits) {
    const a=Array(5).fill(0)
    a[r]=-x-y
    a[(r+d)%5]=x
    a[(r+2*d)%5]=y
    assert(space.has(key(a)))
    plane.add(key(a))
  }
  assert.equal(plane.size,25)
  assert.equal(space.size/plane.size,5)
}
const pairs=digits.flatMap(i=>digits.slice(i+1).map(j=>[i,j])).length
assert.equal(pairs*(pairs*5)**2,25000)
let max=0
for(let n=0;n<6**5;n++) {
  const sizes=digits.map(i=>Math.floor(n/6**i)%6)
  if(sizes.filter(k=>k>=2).length<=1)max=Math.max(max,sizes.reduce((a,b)=>a+b))
}
assert.equal(max,9)
const energy=4*digits.reduce((s,i)=>s+i+1,0)
assert.deepEqual([energy,4*energy,2*energy,pairs*5/5],[60,240,120,10])
const denominator = 1 + Math.floor(120000/10)/(2*energy)
assert.equal(denominator,101)
assert(4*5**2 < denominator)
console.log('25 free cancellations, 32 blocks, 125 classes, 20 planes and list counts verified.')
