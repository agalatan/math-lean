// codex-8e3d · #359. A central model of the linear profile for partial laws.
import {coords, roots} from '../burnside-joint/code/Central.mjs'
import assert from 'node:assert/strict'
const rows = [
  '000000001100130010000100410400001',
  '000000004101040000001200440100000'
]
function proj(w) {
  const v = [...coords(w)]
  return rows.map(r => v.reduce((d,c,i) => (d+c*r[i])%5, 0))
}
for (const w of roots.map(q => q.repeat(5))) {
  const [x,y] = proj(w)
  assert.deepEqual(proj(w.replace(/x|X/g,t => t==='x'?'xy':'YX')),
                   [x,(y+x)%5])
  assert.deepEqual(proj(w.replace(/./g,t =>
    ({x:'y',y:'x',X:'Y',Y:'X'})[t])), [y,x])
}

const mark = s => s.replace(/./g,c => ({a:'x',b:'y',A:'X',B:'Y'})[c])
const j1 = mark('aabAABaBBabAbbABababABABaBabAbABabbabABBAB')
const j2 = mark('aabABABaBBabAbABababABBABaBabAABabbabAbbAB')
assert.deepEqual(proj('xxxxx'), [0,0])
assert.deepEqual(proj('yyyyy'), [0,0])
assert.deepEqual(proj(j1), [0,0])
assert.deepEqual(proj(j2), [0,1])
// This substitution is allowed on B, though outside the Nielsen group.
assert.deepEqual(proj(j1.replace(/[yY]/g,t => t+t)), [0,2])
console.log('Shear and swap verified on all 33 coordinates. J1 maps to zero, J2 to (0,1).')
console.log('Doubling the second generator of J1 gives (0,2).')
