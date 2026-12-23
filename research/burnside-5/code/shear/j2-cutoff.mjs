// codex-8e3d, #742. Use the existing 33-coordinate HWW central collector.
import assert from 'node:assert/strict'
import {roots, tail, coords} from '../../../burnside-joint/code/Central.mjs'
const target = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
const xy = w => w.replace(/[abAB]/g, c => 'xyXY'['abAB'.indexOf(c)])
const vector = coords(xy(target))
console.log("J2",vector)
assert.equal(vector,'244111212322324341100024401413100')
const flip = c => c<'a'?c.toLowerCase():c.toUpperCase()
const ranks=[0,2,4,8,13,23,32,33]
for(let n=1;n<=7;n++){
  let count=0
  function visit(w){
    if(w.length<n){
      for(const c of 'xyXY') if(!w || w.at(-1)!==flip(c)) visit(w+c)
      return
    }
    if(w[0]===flip(w.at(-1)) || (w+w).slice(1,-1).includes(w)) return
    for(const v of [w,[...w].reverse().map(flip).join('')])
      for(let i=0;i<n;i++) if(v.slice(i)+v.slice(0,i)<w) return
    count++
    assert(!/[1-4]/.test(coords(w.repeat(5)).slice(ranks[n])))
  }
  visit('')
  assert.equal(count,[0,2,2,4,9,24,58,156][n])
  assert.equal(roots.filter(w=>w.length<=n).length,ranks[n])
  assert(roots.slice(0,ranks[n]).every(w=>w.length<=n))
  console.log("length, types at length, cumulative rank",n,count,ranks[n])
}
for(const j of [23,32]){
  assert.equal(tail[35+34][j],0)
  assert.equal(tail[70+34][j],0)
  console.log("class at most 12, coordinate",j+1,roots[j],"target",vector[j])
}
const support=['ABBaB','ABaBB','ABaB','AABaaB','ABBaBB','ABab','ABBabb','B']
const coeff=[2,3,3,2,2,2,2,2]
let residue=[...vector].map(Number)
for(const [i,w] of support.entries()){
  const p=coords(xy(w).repeat(5))
  residue=residue.map((v,j)=>(v+25-coeff[i]*p[j])%5)
  if(i===6) assert.equal(residue.join(''),'02'+'0'.repeat(31))
}
assert(!residue.some(Boolean))
console.log("Eight signed types suffice in the central test")
