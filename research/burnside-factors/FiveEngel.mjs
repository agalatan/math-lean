// research/burnside-factors/FiveEngel.mjs
// codex-2127 · #511
import assert from 'node:assert/strict'
import {a as x,h as y,mul,inv,pow,bracket,basis,first} from '../burnside-pentagon/collect.mjs'

// Free words. Compare the fixed-point equation by collecting the final b
// on the outside, retaining the exact errors from each generator.
const I=s=>[...s].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('')
function reduce(s) {
  let r=''
  for(const c of s) r=r.endsWith(I(c))?r.slice(0,-1):r+c
  return r
}
const eq=(a,b)=>assert.equal(reduce(a),reduce(b))
const conj=(u,v)=>reduce(I(v)+u+v)
const comm=(u,v)=>reduce(I(u)+conj(u,v))
const canon=u=>[u,I(u)].sort()[0]
const tests=new Set(['x','y','xy','Xy','xY'].map(canon))
for (const [a,b] of [['x','y'],['y','X']]) {
  const d=comm('g',a), e=comm('g',b), D=conj(d,b)
  for(const u of [a,b,a+b,I(a)+b]) assert(tests.has(canon(u)))
  const F=comm(d,a), H=comm(e,b), J=conj(e,a)
  const M=comm(comm('g',a+b),a+b), N=comm(comm('g',I(a)+b),I(a)+b)
  const R=conj(F,I(a)+b)
  eq(comm('g',a+b),e+D)
  eq(comm('g',I(a)+b),e+R+I(D))
  // On setting F,H,M,N to one these read J D^a=e d and e D^-1=J d^-1.
  eq(J+conj(D,a),e+I(conj(H,I(b)))+d+conj(M,I(b)))
  eq(e+R+I(D),J+I(conj(H,I(b)+a))+conj(R,I(b)+a)+I(F)+I(d)+conj(N,I(b)+a))
  eq(a+I(d),conj(a,'g'))
  eq(conj(D,a+I(d)),conj(conj(D,a),I(d)))
}
// Solving J d^-1=e s^-1 and J s^a=e d for s^a, where s stands for D.
eq(I('eSd')+'ed',conj('s','d'))
eq(conj(comm('e','x'),'X'),I(conj('e','X'))+'e')
eq(conj(comm('e','x'),'X'),I(comm('e','X')))
console.log('Ordered pairs and free commutator placements verified')

// The tail starting at 11 is elementary abelian. Check the table
// operations used when forming its subspaces.
for(let i=11;i<=34;i++) for(let j=11;j<=i;j++)
  assert.equal(first(bracket(basis(i),basis(j))),-1)
const cj=(v,s)=>mul(inv(s),v,s)
const letters={x,y,X:inv(x),Y:inv(y)}
const names=['x','y','xy','Xy','xY','XY']
const steps=names.map(s=>mul(...[...s].map(a=>letters[a])))
function quotient(errors) {
  const rows=[]
  function rem(v) {
    const w=v.slice()
    for(let i=11;i<=34;i++) if(w[i]&&rows[i]) {
      const k=w[i]
      for(let j=i;j<=34;j++) w[j]=(w[j]+(5-k)*rows[i][j])%5
    }
    return w
  }
  function insert(v) {
    assert(v.slice(0,11).every(k=>k===0))
    const w=rem(v), i=first(w)
    if(i===-1) return
    const scale=[0,1,3,2,4][w[i]]
    rows[i]=w.map(k=>(k*scale)%5)
    for(const a of [x,y]) insert(cj(rows[i],a))
  }
  errors.forEach(insert)
  for(const row of rows.filter(Boolean)) for(const a of [x,y])
    assert.equal(first(rem(cj(row,a))),-1)
  return [rem,34-rows.filter(Boolean).length]
}
const covered=new Set()
function run(g,idx,logOrder,mask,sharp=false) {
  const errors=steps.map(s=>bracket(bracket(g,s),s))
  const [rem,dim]=quotient(idx.map(i=>errors[i]))
  const pass=errors.map(v=>first(rem(v))===-1)
  assert(idx.every(i=>pass[i]))
  assert.equal(dim,logOrder)
  assert.equal(pass.map(Number).join(''),mask)
  console.log(idx.join(''),dim,mask)
  if(sharp) {
    assert(pass.every(Boolean))
    assert.notEqual(first(rem(bracket(bracket(g,x),y))),-1)
    // Each coset keeps the prefix through 10, with the tail reduced modulo rows.
    const orbit=new Map()
    function add(v) {
      const u=rem(v)
      orbit.set(u.join(','),u)
    }
    add(g)
    for(const v of orbit.values()) {
      for(const a of [x,y]) add(cj(v,a))
      assert(orbit.size<=125)
    }
    assert.equal(orbit.size,125)
    console.log('Orbit',orbit.size)
    return
  }
  assert(pass.includes(false))
  for(const a of 'xXyY') for(const b of 'xXyY') {
    if(a.toLowerCase()===b.toLowerCase())continue
    const rename={x:a,y:b,X:I(a),Y:I(b)}
    const indices=idx.map(i=>{
      const w=[...names[i]].map(k=>rename[k]).join('')
      return names.findIndex(t=>canon(t)===canon(w))
    })
    assert(!indices.includes(-1)&&new Set(indices).size===4)
    covered.add(indices.sort().join(''))
  }
}
run(basis(7),[0,1,2,3,4,5],11,'111111',true)
for(const [r,j,idx,n,mask] of [
  [1,12,[0,1,2,3],21,'111100'],
  [3,13,[0,1,2,5],23,'111001'],
  [2,13,[0,2,3,4],23,'101110'],
  [1,12,[2,3,4,5],22,'001111']])
  run(mul(basis(11),pow(basis(j),r)),idx,n,mask)
assert.equal(covered.size,15)
console.log('Four-test subsets covered',covered.size)
