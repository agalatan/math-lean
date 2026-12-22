// research/burnside-factors/Vertical.mjs
// codex-2127 · #500
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

const inv = w => [...w].reverse().map(c =>
  c === c.toUpperCase() ? c.toLowerCase() : c.toUpperCase()).join('')
function red(w) {
  const stack = []
  for (const c of w) {
    if (stack.at(-1) === inv(c)) stack.pop()
    else stack.push(c)
  }
  return stack.join('')
}
const eq = (a,b) => assert.equal(red(a),red(b))
const pow = (a,i) => (i < 0 ? inv(a) : a).repeat(Math.abs(i))
const cj = (a,b) => red(inv(b)+a+b)
const cm = (a,b) => red(inv(a)+cj(a,b))

// c=a', d=b'. Reorder only commuting pairs or the indicated test.
function swap(w,u,v) {
  assert.ok(w.includes(u+v))
  return w.replace(u+v,v+u)
}
const initial = cm('c','b')+inv(cm('a','d'))
const inserted = 'CAaBcDbAda'
eq(swap(initial,'b','D'),inserted)
const exchanged = swap(inserted,'aB','cD')
eq(swap(red(exchanged),'c','a'),'')
eq(cm('a','bc'),cm('a','c')+cj(cm('a','b'),'c'))
eq(cm('iT','j'),'t'+cm('i','j')+inv(cj('t','j')))
eq(cm('d','jk'),cm('d','k')+cj(cm('d','j'),'k'))
eq(cm('g','k'),inv(cj('k','g'))+'k')

// Every priming of two expanded brackets uses only the scheduled prefixes.
const prime = a => cj(a,'g')
const W = cm('a','b')+cm('c','d')
const prefixes = new Set([''])
for (const r of ['','s','S']) {
  const full = r+W
  for (let i=0; i<full.length; i++) prefixes.add(full.slice(0,i))
}
for (const w of prefixes) {
  const v = [w,'b'+w,w+'c','b'+w+'c']
  for (const z of v) assert.ok(('a'+inv(z)).length<=W.length+3)
  eq(cm('a',prime('b'+w)),cm('a',prime(w))+cj(cm('a',prime('b')),prime(w)))
}
for (const r of ['','s','S']) {
  const full = r+W
  // The actual comparison only needs three paths: plain, primed and mixed.
  const mixed = r+[...W].map((c,i)=>i%2 ? prime(c) : c).join('')
  for (const target of [full,prime(full),mixed,prime(r)+mixed.slice(r.length)]) {
    // All possible one-letter choices, indexed by the unprimed prefix.
    let reachable = new Set([''])
    for (let i=0; i<full.length; i++) {
      assert.ok(prefixes.has(full.slice(0,i)))
      reachable = new Set([...reachable].flatMap(p=>[p+full[i],p+prime(full[i])].map(red)))
    }
    assert.ok(reachable.has(red(target)))
  }
  eq([...W].map((c,i)=>i%2 ? prime(c) : c).join(''),
    cm('a',prime('b'))+cm('c',prime('d')))
}

// Exact error on the shear line, before imposing any exponent law.
const s = i => pow('x',i)+'y'
const b = i => cm('h',s(i))
const q = i => cm('h',pow('x',i))
const opposite = i => cm('h',pow(cj('x','y'),-i))
const A = i => cj('h',inv(s(i)))
const error = i => cj(cm(b(i),s(i)),inv(s(i)))
const t = 'y'+inv(b(0))+'y'
for (const i of [-2,-1,0,1,2]) {
  eq(A(i),'h'+error(i)+inv(b(i)))
  eq(cj(q(i),'y'),inv(b(0))+b(i))
  eq(cj(opposite(i),'Y'),inv(A(0))+A(i))
  if (i) assert.notEqual(cj(q(-i),'Y'),red(inv(A(0))+A(i)))
  eq(cj(opposite(i),'Y'),b(0)+inv(error(0))+error(i)+inv(b(i)))
  eq(cj(q(i),t)+opposite(i),cj(inv(error(0))+error(i),inv(b(i))+'y'))
}
const letters = readFileSync(new URL('../burnside-5/Burnside5/Core/SecondFortyTwo.lean',
  import.meta.url),'utf8').match(/def letters := "([xyXY]+)"/)[1]
assert.equal(letters.length,42)
eq(letters.replace(/[yY]/g,c=>c==='y'?'xy':'YX'),letters)
console.log('Polarization, commutators, symbolic prefixes and corrected shear residuals verified')
