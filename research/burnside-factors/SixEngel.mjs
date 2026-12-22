// research/burnside-factors/SixEngel.mjs
// codex-2127 · #506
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
const cj = (a,b) => red(inv(b)+a+b)
const cm = (a,b) => red(inv(a)+cj(a,b))

const prime = a => cj(a,'g')
const key = w => [w,inv(w)].sort()[0]
const tests = new Set(['x','y','xy','xY','Xy','XY'].map(key))
assert.equal(tests.size,6)
function swap(w,u,v) {
  assert.ok(w.includes(u+v))
  return w.replace(u+v,v+u)
}
for (const [x,y] of [['x','y'],['y','x']]) {
  const delta = cm('g',x)
  eq(delta,inv(prime(x))+x)
  eq(prime(x)+delta,x)
  eq(cj(prime(x),inv('g')),x)
  for (const b of [y,inv(y)]) {
    for (const a of [x,inv(x)]) {
      for (const w of [a,b,a+inv(b)]) assert.ok(tests.has(key(w)))
      // Use independent letters c,d for a',b' during the three swaps.
      const c='c', d='d'
      const start = inv(c)+inv(b)+c+b+inv(d)+inv(a)+d+a
      eq(start,cm(c,b)+inv(cm(a,d)))
      const inserted = inv(c)+inv(a)+a+inv(b)+c+inv(d)+b+inv(a)+d+a
      eq(swap(start,b,inv(d)),inserted)
      eq(swap(inserted,a+inv(b),c+inv(d)),inv(c)+inv(a)+c+a)
      eq(swap(inv(c)+inv(a)+c+a,c,a),'')
    }
    for (const [u,v] of [[prime(x),b],[x,prime(b)]])
      eq(cm(inv(u),v),cj(inv(cm(u,v)),inv(u)))
    eq(cj(cj('r',inv(prime(x))),x),cj('r',delta))
    eq(prime(x)+cm(prime(x),b),cj(prime(x),b))
  }
}
eq(cm('g','xy'),cm('g','y')+cj(cm('g','x'),'y'))

// Formal coefficients on delta, epsilon, t. Check all possible word
// sums, central offsets, and products, including negative residues.
const mod = i => (i%5+5)%5
const vals = [-2,-1,0,1,2]
const act = ([a,b,c],i,j) => [a,b,mod(c+a*j-b*i)]
for (const i of vals) for (const j of vals) for (const c of vals) {
  const v=[i,j,mod(c)]
  assert.deepEqual(act(v,i,j),v)
  for (const p of vals) for (const q of vals)
    assert.deepEqual(act(act(v,i,j),p,q),act(v,i+p,j+q))
}
const letters=readFileSync(new URL('../burnside-5/Burnside5/Core/SecondFortyTwo.lean',
  import.meta.url),'utf8').match(/def letters := "([xyXY]+)"/)[1]
for (const step of ['xy','Xy']) {
  const shear = a => a.replace(/[yY]/g,c=>c==='y'?step:inv(step))
  eq(shear(letters),letters)
  eq(shear(cm(cm(letters,'y'),'y')),cm(cm(letters,step),step))
}
console.log('Six tests, both polarizations, alternating action and two shear placements verified')
