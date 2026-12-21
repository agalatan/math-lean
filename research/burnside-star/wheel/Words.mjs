// codex-2f29. An independent replay using the existing JS HWW collector.
import assert from 'node:assert/strict'
import {a,b,zero,inv,product,bracket} from '../code/Hww.mjs'

const inverse = w => [...w].reverse().map(c => 'abAB'['ABab'.indexOf(c)]).join('')
function reduce(w) {
  const out=[]
  for(const c of w){
    if(out.length && out.at(-1)===inverse(c)) out.pop()
    else out.push(c)
  }
  return out.join('')
}
const z=zero()
z[34]=1
const read = w => product([...w].map(c=>({a,b,A:inv(a),B:inv(b)})[c]))
let u=a, w='a'
const lengths=[1,5,17,53,161,485]
for(let i=1;i<=25;i++){
  u=product([u,inv(b),u,b,inv(u)])
  if(i<25)assert.notDeepEqual(u,a)
  if(i<=5){
    w=reduce(w+'B'+w+'b'+inverse(w))
    assert.equal(w.length,lengths[i])
    assert.deepEqual(read(w),u)
  }
  if(i===5)assert.deepEqual(u,product([a,z]))
}
assert.deepEqual(u,a)
const defect=reduce('A'+w)
assert.equal(defect.length,484)
assert.deepEqual(read(defect),z)
const law=reduce(inverse(defect)+'B'+defect+'b')
assert.equal(law.length,968)
assert.deepEqual(read(law),zero())
let standard=b
for(const i of [1,2,2,1,2,1,2,2,1,1,1])standard=bracket(standard,i===1?a:b)
assert.deepEqual(standard,z)
console.log('HWW marked orbit has period 25. Fifth term is a g34.')
console.log('Freely reduced lengths',lengths.join(', '),'defect',defect.length,'commutator',law.length)
console.log('Defect =',defect)
