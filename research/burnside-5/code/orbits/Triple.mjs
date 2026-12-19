// codex-8e3d, #90. Rank test for the three outside roots in notes/ORBITS.md.
import assert from 'node:assert/strict'

// Each choice lists the positions of two independent Frattini vectors
// among u_0,...,u_4. Other positions are zero.
function test(cases) {
  function rankTwo(a,[left,right]) {
    const row=(indices,j)=>indices.reduce((s,i)=>s+a[(i-j+5)%5],0)
    const col=j=>[row(left,j),row(right,j)]
    const vs=[1,2,3].map(col)
    return vs.some(([a,b])=>vs.some(([c,d])=>(a*d-b*c)%5!==0))
  }
  let survivors=0
  for (let n=0;n<625;n++) {
    const a=Array.from({length:4},(_,j)=>Math.floor(n/5**j)%5)
    a.push((20-a.reduce((s,v)=>s+v))%5)
    const survives=!cases.some(indices=>rankTwo(a,indices))
    assert.equal(survives,a.every(v=>v===a[0]))
    if (survives) survivors++
  }
  assert.equal(survivors,5)
  console.log('625 zero-sum rows, only the five constant rows survive')
}
test([[[0],[1]],[[0,4],[1,2]]])
test([[[4],[1]],[[3,4],[1,2]]])
