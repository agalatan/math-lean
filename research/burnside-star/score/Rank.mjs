// codex-2f29. Exhaust the dual of the second layer using the relations
// in research/burnside-star/notes/Characters.md. Standalone Node 20.
import assert from 'node:assert/strict'
const rows=[[1,1,1,1,1,1],[2,1,2,1,1,2],[-1,0,1,3,1,-2]]
const digits=n=>Array.from({length:6},(_,i)=>Math.floor(n/5**i)%5)
const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0)
const pairs=[[0,1],[0,2],[1,2]]
const matches={3:['221'],4:['041','131','221','311','401']}
for(const d of [3,4,5]){
  let size=0
  const full=[], escape=[false,false,false], commuting=[false,false,false]
  for(let n=0;n<5**6;n++){
    const f=digits(n)
    if(rows.slice(0,6-d).some(r=>dot(f,r)%5))continue
    size++
    for(const [k,[i,j]] of pairs.entries()){
      const missing=3-i-j
      if(f[3+k]===0&&f[i]===0&&f[j]===0&&f[missing]!==0)escape[missing]=true
      if(f[3+k]===0&&f[i]===[0,1,4][i]&&f[j]===[0,1,4][j])commuting[k]=true
    }
    if(f.slice(0,3).join('')==='014')full.push(f.slice(3).join(''))
  }
  full.sort()
  assert.equal(size,5**d)
  assert.deepEqual(escape,[d===5,d>=4,d>=4])
  assert.deepEqual(commuting,[true,true,true])
  if(d<5)assert.deepEqual(full,matches[d])
  else{
    assert.equal(full.length,25)
    assert(full.includes('000'))
  }
  console.log({d,size,full,escape,commuting})
}
// For the three nondegenerate cases use (Q,T) as a Weyl pair
// QT = zeta TQ. Then P is proportional to Q^v T^(-u), with
// u=[p,q] and v=[p,r] in additive notation.
for(const c of ['131','221','311']){
  const [u,v,w]=[...c].map(Number)
  assert.equal(w,1)
  const axes=[[v,-u],[1,0],[0,1]]
  const signed=axes.flatMap(([a,b])=>[[a,b],[-a,-b]])
  const zero=(...terms)=>[0,1].every(j=>terms.reduce((s,t)=>s+t[j],0)%5===0)
  let pairs=0, triples=0
  for(const a of signed)for(const b of signed){
    pairs+=Number(zero(a,b))
    for(const z of signed)triples+=Number(zero(a,b,z))
  }
  assert.equal(pairs,6)
  assert.equal(triples,0)
  console.log({c,pairs,triples})
}
console.log('Class-two checks passed.')
