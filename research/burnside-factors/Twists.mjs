// research/burnside-factors/Twists.mjs
// codex-2127 · #421
import assert from 'node:assert/strict'

// Literal replay in the free group on g,w before taking any quotient.
function reduce(word) {
  const out=[]
  for (const x of word) {
    if (out.at(-1)===-x) out.pop()
    else out.push(x)
  }
  return out
}
const g=1,w=2
const copies=(x,n)=>Array(n).fill(x)
const factors=[4,3,2,1,0].map(i=>[...copies(-g,i),w,...copies(g,i)])
assert.deepEqual(reduce([...copies(g,5),...factors.flat()]),[g,w,g,w,g,w,g,w,g,w])
console.log('Ordered fifth-power expansion verified by free reduction')
