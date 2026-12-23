// codex-8e3d, #637. Exact finite part of ADIANLIFT.md.
import assert from 'node:assert/strict'
import { a as x, h as y, apply, extend, checkImages, basis, bracket, first, inv, mul, one, pow }
  from '../../../burnside-pentagon/collect.mjs'

const act=(g,t)=>mul(inv(t),g,t)
const s=mul(act(x,y),inv(x)), d=bracket(s,x)
const target=t=>mul(act(y,t),act(y,pow(t,2)))
const vs=Array.from({length:5},(_,i)=>target(act(d,pow(s,i))))
const psi=extend(pow(x,2),y), theta=extend(x,pow(y,2))
const psi2=extend(inv(x),y), theta2=extend(x,inv(y)), both=extend(pow(x,2),pow(y,2))
const twist=extend(mul(x,y,x,x),y)
for(const A of [psi,theta,psi2,theta2,both,twist])checkImages(A)
function anti(z) {
  for(const A of [psi2,theta2,both]) z=mul(pow(mul(z,inv(apply(A,z))),2),z)
  return pow(mul(z,inv(apply(psi,z))),3)
}

const c=bracket(x,y), a=bracket(c,x), b=bracket(c,y)
const u=bracket(a,x), v=bracket(a,y), w=bracket(b,y)
const low=g=>g.slice(0,9)
const weights=extend(1,1,(i,j)=>i+j)
assert(weights.slice(9).every(i=>i>=5))
for(let i=1;i<=34;i++) for(let j=1;j<i;j++) {
  const comm=bracket(basis(i),basis(j))
  if(first(comm)<0) continue
  assert(first(comm)>i)
  if(weights[i]+weights[j]>=5) assert(first(comm)>=9)
  else assert(weights[first(comm)]>=weights[i]+weights[j])
}
for(const [i,t] of [c,a,b,u,v,w].entries()) assert.deepEqual(low(t),low(inv(basis(i+3))))
for(const V of vs) assert.deepEqual(low(V),low(mul(pow(y,2),pow(v,2))))
assert.deepEqual(apply(psi2,d),act(d,inv(s)))
const joint=[]
for(let i=1;i<=34;i++) {
  for(const A of [psi,theta]) assert.equal(first(A[i]),i)
  if(psi[i][i]===4 && theta[i][i]===4) joint.push(i)
}
assert.deepEqual(joint,[7,34])
console.log('joint inverse positions',joint)

// Only a membership witness is needed. A pivot is a product of known
// elements or produced using an allowed substitution or bracket.
function witnesses(p) {
  const piv=new Map(), rows=[]
  function reduce(g) {
    while(first(g)>0 && piv.has(first(g))) {
      const i=first(g)
      g=mul(pow(piv.get(i),5-g[i]),g)
      assert(first(g)===-1 || first(g)>i)
    }
    return g
  }
  function add(g) {
    g=reduce(g)
    const i=first(g)
    if(i<0) return
    const t=pow(g,[0,1,3,2,4][g[i]])
    assert.equal(t[i],1)
    piv.set(i,t)
    rows.push(t)
  }
  add(y)
  add(p)
  for(let i=0;i<rows.length;i++) {
    for(const A of [theta,twist]) add(apply(A,rows[i]))
    for(let j=0;j<i;j++) add(bracket(rows[i],rows[j]))
  }
  for(const V of vs) assert.deepEqual(reduce(V),one)
  return rows.length
}

const seed=anti(basis(7))
for(let j=0;j<5;j++) {
  const p=mul(seed,pow(basis(34),j))
  for(const A of [psi,theta]) assert.deepEqual(apply(A,p),inv(p))
  assert.deepEqual(low(p),low(basis(7)))
  const n=witnesses(p)
  console.log('central exponent',j,'rows',n,'targets',vs.length)
}
