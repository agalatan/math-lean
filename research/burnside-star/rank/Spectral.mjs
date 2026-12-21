// research/burnside-star/rank/Spectral.mjs
// codex-2127. Uses the same HWW central corrections as ZeroPair.mjs.
import assert from 'node:assert/strict'
import { centralData } from '../lifts/ZeroPair.mjs'
const { overlaps, fifth, collect, table } = centralData
const mod = n => (n%5+5)%5
let basis = new Map(overlaps)
assert.equal(basis.size, 595-31)
const addColumn = w => addVector(fifth(w))
function addVector(column) {
  const v = [...column]
  for (let j=0; j<v.length; j++) if (v[j]) {
    const row = basis.get(j)
    if (!row) {
      const t = [0,1,3,2,4][v[j]]
      basis.set(j,v.map(x=>mod(x*t)))
      return true
    }
    const t = v[j]
    assert.equal(row[j],1)
    for (let k=j; k<v.length; k++) v[k] = mod(v[k]-t*row[k])
  }
  return false
}

// Row alphabet abcde = y_0,...,y_4. Collector alphabet a,b = x,y.
const residues = [0,1,2,3,4], letters = 'abcdeABCDE'
const xp = j => ['', 'a', 'aa', 'AA', 'A'][mod(j)]
function ambient(w,k) {
  let prev = 0, out = ''
  for (const t of w) {
    const j = letters.indexOf(t)
    assert(j>=0)
    out += xp(prev-j)+(j<5?'b':'B')
    prev = j%5
  }
  return out+xp(prev-k)
}
// X-conjugation shifts all row indices without changing the column.
function short(steps) {
  for (const a of 'aA') for (const b of ['',...letters]) {
    if (b && b.toLowerCase()==='a' && b!==a) continue
    for (const k of steps) addColumn(ambient(a+b,k))
  }
}
short(residues)
const allLen2 = new Map(basis)
assert.equal(basis.size,595-13)
console.log('All row lengths through two span 18 of 31 dimensions.')

const extra = [
  ['aab',3], ['Bcc',2], ['CDD',3], ['Cdd',3], ['CCd',3],
  ['CCB',1], ['CCb',1], ['Cbb',1], ['cdd',3], ['BCb',1],
  ['BAe',4], ['CDC',2], ['CDc',2]
]
for (const [w,k] of extra) {
  assert(w.length===3 && k>0 && k<5)
  for (let i=1;i<3;i++)
    assert.notEqual(Math.abs(letters.indexOf(w[i])-letters.indexOf(w[i-1])),5)
  assert(addColumn(ambient(w,k)),w)
}
assert.equal(basis.size,595)
console.log('The 13 extra root families span the remaining 13 dimensions.')

// A basis can be chosen entirely outside Y, so Y and D give the same coinvariants.
basis = new Map(overlaps)
short([1,2,3,4])
for (const [w,k] of [...extra,['aac',1],['aba',2]]) {
  assert(mod(k)!==0)
  addColumn(ambient(w,k))
}
assert.equal(basis.size,595)
console.log('Nonzero-step powers span all 31 dimensions.')

// Normalize vertical roots through weight five by conjugating by g_3,...,g_7.
// Check the leading terms of [g_j,y] at the stated weights.
for (const [j,slot,m,last] of [[3,5,1,5],[4,7,1,8],[5,8,1,8],[6,9,3,10],[7,10,2,10]])
  assert.deepEqual(table[2][j].filter(i=>i<=last),Array(m).fill(slot))
function pcPower(w) {
  const [g,v] = collect(Array(5).fill(w).flat())
  assert(!g.some(Boolean))
  return v
}
basis = new Map(overlaps)
for (let l=4;l<=34;l++) assert(!addVector(pcPower([l])))
basis = new Map(allLen2)
for (const i of residues) for (const j of residues) {
  const w=[2,...Array(i).fill(4),...Array(j).fill(6)]
  addVector(pcPower(w))
  for (let l=11;l<=34;l++) addVector(pcPower([...w,l]))
}
assert.equal(basis.size,595-5)
console.log('AllLen2 and all internal powers span 26 dimensions.')
for (const i of [0,2,3,5,9]) {
  const [w,k]=extra[i]
  assert(addColumn(ambient(w,k)),w)
}
assert.equal(basis.size,595)
console.log('The five extra families complete the rank with the internal law.')
