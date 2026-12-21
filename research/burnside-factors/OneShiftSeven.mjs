// codex-8e3d, #341. Tensor routines shared with TripleNorms.mjs.
import assert from 'node:assert/strict'
import {zero,close,first,reset,ranks,five,inv,bpow,line,sub,comm,value} from './ShiftTensors.mjs'

const mixed = sub('bDDCdAccddBADABadbaCDcACbaBa',{a:'a',b:'b',c:'Cac',d:'Cbc'})
const row22 = 'aCBAcACabcABcbaBCabcAC'
const row24 = 'AcaCabcAcACaCabcAcaCCBBA'
const u = 'abAABabaBAAbaB'
const by = w=>sub(w,{b:'a',y:'b'})
assert.equal(u,by('byBBYbybYBBybY'))
const witness = by('bbybyBYYBBYYbbYbYByyBByy')
let E = 'a'
for(let i=0;i<4;i++) E=comm(E,'b')
const goals = ['C'+u+'c'+inv(witness),comm(u,'cb')+inv(E.repeat(2))].map(value)
for(const x of 'abc') assert.deepEqual(value(x+inv(x)),zero())
const units = five.slice(1)
const families = [row22,row24,mixed].map(w=>{
  const rows = []
  // Conjugating all three by a power of b changes the two offsets equally.
  for(const i of units) for(const j of five) for(const swap of [false,true]) {
    const x=bpow(j)+'a'.repeat(i)+bpow(-j), z='c'.repeat(i)
    rows.push(value(sub(w,{a:swap?z:x,b:bpow(i),c:swap?x:z})))
  }
  return rows
})
const lines = five.map(q=>units.map(i=>
  value(sub(line(q),{a:'a'.repeat(i),b:bpow(i),c:'c'.repeat(i)}))))
function impose(skip) {
  reset()
  families.forEach((rows,i)=>{if(i!==skip) for(const w of rows) close(w)})
}

// Positive assertions. No missing line or HWW quotient is imposed.
for(const q of [0,1,2]) {
  impose(-1)
  close(lines[q][0])
  assert.deepEqual(ranks(),[4,41,110,312])
  assert.deepEqual(goals.map(first),[-1,-1])
  console.log('Through class seven, single line',q,ranks(),'both identities')
}

// Negative assertions use the same truncated algebra through class six.
// Higher terms cannot affect a lower pivot. After the group relations,
// project away the two-letter space without closing it under conjugation.
for(const [skip,slot,expected] of [
  [0,759,[3,39,107]], [1,759,[3,39,107]],
  [2,426,[2,33,84]], [3,765,[4,41,109]]
]) {
  impose(skip)
  for(const q of five) if(skip!==3||q>=3) for(const w of lines[q]) close(w)
  assert.deepEqual(ranks().slice(0,3),expected)
  for(let j=40;j<1093;j++) {
    let i=j
    while(i>0 && i%3!==0) i=Math.floor((i-1)/3)
    if(i===0) {
      const v=zero()
      v[j]=1
      close(v,false)
    }
  }
  for(const i of units) for(const j of units) {
    const v=sub(u,{a:'a'.repeat(i),b:bpow(j)})
    assert.equal(value(v).findIndex(Boolean),131)
    for(const k of units) assert.equal(first(value(comm(v,'c'.repeat(k)))),slot)
  }
  console.log('Class six, omitted', ['22','24','mixed','known lines'][skip],
    expected,'first surviving slot',slot,'for all 64 tests')
}
