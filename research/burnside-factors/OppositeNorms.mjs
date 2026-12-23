// codex-8e3d, #786. Free cancellations first, then the HWW tests of OppositeNorms.md.
import assert from 'node:assert/strict'
import {subgroup,derived} from './FifthCharacter.mjs'
import {a,h as x,mul,inv,pow,bracket as comm,first} from '../burnside-pentagon/collect.mjs'

const flip=s=>s===s.toLowerCase()?s.toUpperCase():s.toLowerCase()
const reverse=w=>[...w].reverse().map(flip).join('')
function reduce(w) {
  const stack=[]
  for(const s of w) {
    if(stack.at(-1)===flip(s)) stack.pop()
    else stack.push(s)
  }
  return stack.join('')
}
const at=i=>'B'.repeat(i)+'a'+'b'.repeat(i)
const [p,q,t,v]=[1,2,3,4].map(at)
const U=p+t, W=q+reverse(t)+reverse(q)+t
const C='A'+reverse(U)+'a'+U
const conjugate=(g,r)=>reduce(g+r+reverse(g))
const roots=[
  conjugate(q+v,'B'),
  conjugate(q+v,'bA'),
  conjugate('A','aBB'),
  conjugate('A','b'),
  conjugate('A'+reverse(U),'b')
]
assert.equal(reduce(roots.map(r=>r.repeat(5)).join('')),reduce(W+reverse(C)))
console.log('Free bridge, five roots:',roots.join(' '))

// In the free group on y,x substitute the adjacent pair y,Xyx.
const adjacent=w=>reduce([...w].map(s=>({a:'y',A:'Y',b:'Xyx',B:'XYx'})[s]).join(''))
const original=(w,second)=>reduce([...w].map(s=>({a:'y',A:'Y',b:second,B:flip(second)})[s]).join(''))
const paired=[
  'aaBBaaBAbaBAbbAAbbABabAB',
  'aabABabABBAABBAbaBAbaabb',
  'baBabABAAbaBabABabaBAAbABa'
]
const guide=[
  'aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB',
  'aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB'
]
guide.forEach((w,i)=>assert.equal(original(w,'X'),adjacent(paired[i])))
const target='YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx'
assert.equal(original(target.replace(/[xX]/g, s=>s==='x'?'a':'A')
  .replace(/[yY]/g, s=>s==='y'?'b':'B'),'x'),adjacent(paired[2]))

const cj=(s,z)=>mul(inv(z),s,z)
function step(s,b,r) {
  const A=pow(s,r)
  const [p,q,t,v]=[1,2,3,4].map(i=>cj(A,pow(b,i)))
  const U=mul(p,t), W=mul(q,inv(t),inv(q),t)
  assert.equal(first(mul(A,q,v,U)),-1)
  assert.deepEqual(W,comm(A,U))
  const Z=comm(s,cj(s,W))
  const E=comm(comm(comm(U,A),s),s)
  assert.deepEqual(E,cj(inv(Z),mul(inv(W),inv(cj(s,inv(W))),s)))
  return {W,Z,E,c:comm(s,W)}
}
const layer=z=>{
  assert.ok(first(z)===-1 || first(z)>=15)
  return Array.from(z.slice(15,19)).join('')
}
const evaluate=w=>mul(...[...w].map(s=>({a,A:inv(a),b:x,B:inv(x)})[s]))
assert.deepEqual(paired.map(w=>layer(evaluate(w))),['2421','3121','0000'])
function row29(s,t) {
  for(let i=0;i<3;i++) [s,t]=[mul(s,t),mul(t,s)]
  return mul(s,t,inv(s),inv(t))
}
const normal=g=>subgroup([g,...derived([g],[a,x])])
const zs=[],Ds=[]
for(const r of [1,2,3,4]) {
  const {W,Z,E,c}=step(a,cj(a,x),r)
  assert.deepEqual([W,c,comm(c,x)].map(first),[6,11,15])
  const tests=[Z,E,comm(c,cj(c,x)),step(c,cj(c,x),r).c,step(c,cj(c,mul(a,x)),r).c]
  assert.deepEqual(tests.map(first),[-1,-1,-1,-1,-1])
  const independent=step(a,x,r)
  console.log('r',r,'marked tests vanish, independent E layer',layer(independent.E))
  assert.equal(layer(independent.E),['','0200','0300','0300','0200'][r])
  const row=row29(x,pow(mul(pow(x,2),inv(pow(a,r))),2))
  const N=normal(independent.Z), M=normal(row)
  assert.deepEqual([N.length,M.length,subgroup([...N,...M]).length],[10,10,10])
  const z=independent.Z
  const D=derived([z],[a,x])
  assert.equal(D.length,9)
  zs.push(z)
  Ds.push(D)
  const A=pow(a,r), g=mul(A,independent.W,A)
  // The reflection uses A in both commutator positions.
  const hat=step(A,x,1).Z
  const reflected=step(inv(A),inv(x),1).Z
  assert.deepEqual(reflected,cj(inv(hat),inv(g)))
  assert.equal(subgroup([...N,...normal(hat)]).length,10)
  assert.equal(subgroup([g,x]).length,34)
}
const D=subgroup(Ds.flat())
assert.equal(D.length,9)
for(let i=0;i<4;i++) {
  const others=zs.filter((_,j)=>i!==j)
  assert.equal(subgroup([...D,...others]).length,12)
}
assert.equal(subgroup([...D,...zs]).length,12)
const relation=mul(...zs.map((z,i)=>pow(z,[1,3,2,4][i])))
assert.equal(subgroup([...D,relation]).length,9)
console.log('Row 29 closures coincide, common commutator subgroup log order 9,',
  'any three independent modulo it, relation 1324')
