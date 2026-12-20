// research/burnside-star/code/circuits/Lift25.mjs
// codex-2127 · research only, task #189
// Keep first-order rows modulo 25. Every difference coordinate has order 5.
import assert from 'node:assert/strict'

export function checkLift(N, rows, free=3) {
  const size=3*N
  const inverse=Array.from({length:25},(_,a)=>
    Array.from({length:25},(_,b)=>b).find(b=>a*b%25===1))
  const units=[], fifths=[]
  // Returns true for a new pivot. On failure every entry is a multiple of 5.
  // Over Z/25 entries before the first unit can be nonzero. Retain them.
  function reduce(v, basis, modulus) {
    for(let i=0;i<size;i++) if(v[i]%5){
      const row=basis[i]
      if(!row){
        const p=[],m=inverse[v[i]]
        for(let j=0;j<size;j++)if(v[j])p.push(j,v[j]*m%modulus)
        basis[i]=p
        return true
      }
      const c=modulus-v[i]
      for(let j=0;j<row.length;j+=2){
        const k=row[j]
        v[k]=(v[k]+c*row[j+1])%modulus
      }
    }
    assert(v.every(t=>t%5===0))
    return false
  }
  function add(raw){
    const v=raw.slice()
    if(reduce(v,units,25))reduce(v.map(t=>t%5),fifths,5)
    else reduce(v.map(t=>t/5),fifths,5)
  }
  for(let i=N;i<size;i++){
    const v=new Uint8Array(size)
    v[i]=5
    add(v)
  }
  rows.forEach(add)
  // Each row in fifths lifts to a relation after multiplication by 5.
  const ranks=[units,fifths].map(b=>b.filter(Boolean).length)
  console.log('Ranks modulo 5 and after division by 5:',...ranks)
  assert.deepEqual(ranks,[size-free,size])
}
