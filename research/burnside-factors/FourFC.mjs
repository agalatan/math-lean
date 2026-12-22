// research/burnside-factors/FourFC.mjs
// codex-2127 · #516. Exact free reductions, outside Lean.
import assert from 'node:assert/strict'
const inv = u => [...u].reverse().map(c => c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(u) {
  const stack=[]
  for(const c of u) {
    if(stack.at(-1)===inv(c)) stack.pop()
    else stack.push(c)
  }
  return stack.join('')
}
const eq = (a,b) => assert.equal(reduce(a),reduce(b))
const cj = (u,v) => inv(v)+u+v
const br = (u,v) => inv(u)+cj(u,v)
const a=cj('x','g'), delta=br('g','x'), D=cj(delta,'y')
eq(delta,inv(a)+'x')
eq(br(delta,cj(a,'Y')),cj(br(D,a),'Y'))
eq(br(a,cj(a,'y')),inv(cj(br(a,cj(a,'Y')),'y')))
eq(cj(br('k',cj('k','w')),'W'),inv(br('k',cj('k','W'))))
const literal='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
const s='baa'+inv(cj('b','a')).repeat(2)+'bb'
const w=cj(literal,s)
const flip=u=>u.replace(/[bB]/g, c=>inv(c))
// Retain the fifth power of b as an explicit conjugator before imposing it.
const reflected=cj(inv(w),'BBBBB')
eq(flip(w),reflected)
for(let i=1;i<5;i++) for(let j=1;j<5;j++) {
  const x='b'.repeat(i), y='a'.repeat(j), k=x+y
  eq(flip(br(k,cj(k,w))),br(inv(x)+y,cj(inv(x)+y,reflected)))
}
console.log('Adjacent centralizers, row bracket and 16 literal reflections verified.')
