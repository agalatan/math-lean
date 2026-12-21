// research/burnside-factors/Horizontal.mjs
// codex-2127 · #455
import './FiveRows.mjs'
import assert from 'node:assert/strict'
const inv=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(w) {
  const s=[]
  for(const c of w) if(s.at(-1)===inv(c)) s.pop()
  else s.push(c)
  return s.join('')
}
const conj=(u,v)=>inv(v)+u+v
const comm=(u,v)=>inv(u)+conj(u,v)
const eq=(a,b)=>assert.equal(reduce(a+inv(b)),'')
for(let delta=0;delta<=4;delta++) {
  assert(2*(25-delta)>25)
  assert(150*delta<625)
  assert(625**2 < 5**5*(625-100*delta))
}
assert.equal(5*20,100)
assert.equal(5*25,125)
assert.equal(25*125,5**5)
// g = D^{-1} D^z, u = g^(y inverse)
const D=conj('h','y'), z=conj('x','y'), g=comm(D,z)
eq(conj(g,'Y'),comm('h','x'))
eq(conj(comm(g,conj(D,'y')),'Y'),comm(comm('h','x'),D))
// Strip DA from DgAt and AD from AtDg before identifying DA with AD.
eq(inv('da')+'dgat',conj('g','a')+'t')
eq(inv('ad')+'atdg',conj('t','d')+'g')
// Strip XY and YX from the recurrence products in section 4.
eq(inv('xy')+'xcyC',conj('c','y')+'C')
eq(inv('yx')+'yCxc',inv(conj('c','x'))+'c')
const F=[0,1,2,3,4],nz=F.slice(1)
for(const l of F) for(const q of F) {
  if((l+q)%5===0 && (q-l)%5===0) assert(l===0 && q===0)
}
for(const a of nz) {
  if(a**5%5===1) assert.equal(a,1)
  for(const b of nz) {
    if((a*a-b*b)%5===0) assert(a===b || a+b===5)
  }
}
console.log('Horizontal overlap, conjugation, cancellation and scalar checks passed')
