// research/burnside-factors/Increments.mjs
// codex-2127 · #466
import './Horizontal.mjs'
import assert from 'node:assert/strict'
const inv=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(w) {
  const s=[]
  for(const c of w) if(s.at(-1)===inv(c)) s.pop()
  else s.push(c)
  return s.join('')
}
const eq=(a,b)=>assert.equal(reduce(a+inv(b)),'')
const conj=(u,v)=>inv(v)+u+v
const comm=(u,v)=>inv(u)+conj(u,v)
const pow=(u,i)=>i<0?inv(u).repeat(-i):u.repeat(i)
const F=[0,1,2,3,4], mod=i=>((i%5)+5)%5

// Flip after commuting X,U and y,v in the outside factors.
eq('UX'+'xYuV'+'vy',comm('u','y'))
eq('XU'+'uVxY'+'yv',comm('x','v'))
const offset=(i,j)=>[3,4].includes(mod(j-i))
for(const i of F) {
  assert(offset(i,i+3) && offset(i+2,i+1))
  assert.equal(mod(i+2*2),mod(i-1))
  for(const k of [1,2,3]) {
    assert(offset(i+k,i)||offset(i+k,i+1))
    assert(offset(i,i-k)||offset(i-1,i-k))
  }
}
assert(offset(2,0))
assert.equal(mod(2+1),3)
assert.equal(mod(4-1),3)

// Free marking and transfer identities. Powers of x and y here are
// integral. The group-theoretic collection in H_i is on paper.
const z=conj('x','y'), y=i=>pow('x',i)+'y'
const D=i=>conj('h',y(i)), g=conj(comm('h','x'),'y')
for(let i=-2;i<=2;i++) {
  eq(y(i),'y'+pow(z,i))
  eq(conj(g,y(i)),conj(conj(g,'y'),pow(z,i)))
  for(let r=-2;r<=2;r++) {
    eq(conj(D(i-r),pow(z,r)),D(i))
    eq(conj(conj(D(i-r),y(i-r)),pow(z,r)),conj(D(i-r),y(i)))
  }
}
// b = (g^x)^-1 g and a = L^-1 L^z.
eq(conj(inv(conj(g,'x'))+g,'y'),inv(comm(conj(g,'y'),z)))

// Strip PQ and QP before cancellation in (2). For s=1 compare
// the right sides after replacing Y by YE and after appending E.
for(const s of F) {
  eq('QP'+'p'+pow('x',s)+'q'+pow('y',s),pow(conj('x','q'),s)+pow('y',s))
  eq('PQ'+'q'+pow('y',s)+'p'+pow('x',s),pow(conj('y','p'),s)+pow('x',s))
  if(mod(2*s)===mod(4*s)) assert.equal(s,0)
}
eq(inv('ey')+'eyex','ex')
eq(inv('ey')+'eyxe','xe')

// Coordinates h,D,A,g,t,v,L,a in the formal action table.
function Z([h,d,p,g,t,v,l,a]) {
  return [h,d,p,g+d,t+p,v+h+3*p,l-p,a+l-p-t].map(mod)
}
function shift([h,d,p,g,t,v,l,a]) {
  return [h,d,p,g+d,t+p,v,l,a+l].map(mod)
}
for(let j=0;j<8;j++) {
  const e=Array.from({length:8},(_,k)=>Number(k===j))
  assert.deepEqual(Z(shift(e)),shift(Z(e)))
  let w=e
  for(const i of F) w=Z(w)
  assert.deepEqual(w,e)
}
for(const i of F) for(const r of F) {
  let w=[0,0,1,0,mod(i-r),0,0,0]
  for(let k=0;k<r;k++) w=Z(w)
  assert.deepEqual(w,[0,0,1,0,i,3*r,-r,-r*i].map(mod))
}
console.log('Increment offsets, free cancellations, action table and 25 transfers passed')

// For y_i = x^i y, b is fixed by x and b^y = -a.
// The first two offsets use g, the third uses g = u^y.
eq(comm(conj('u','y'),conj('b','yy')),conj(comm('u',conj('b','y')),'y'))
for(const i of F) for(const j of F) if(i!==j) {
  eq(y(i)+inv(y(j)),pow('x',i-j))
  assert(F.some(k=>mod(k*(i-j))===1))
}
assert.equal(3+3*4,15)
