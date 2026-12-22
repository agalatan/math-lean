// research/burnside-factors/InvertibleRows.mjs
// codex-2127 · #559
import assert from 'node:assert/strict'
import {a,h as b,basis,first,pow,inv,mul,bracket,one} from '../burnside-pentagon/collect.mjs'

const f=x=>(x%5+5)%5, recip=x=>[0,1,3,2,4][f(x)]
const add=(A,B)=>A.map((v,i)=>f(v+B[i]))
const scale=(u,A)=>A.map(x=>f(x*u))
const tr=([x,,,w])=>f(x+w), det=([x,y,z,w])=>f(x*w-y*z)
const I=[1,0,0,1]
const times=([x,y,z,w],[p,q,r,s])=>[x*p+y*r,x*q+y*s,z*p+w*r,z*q+w*s].map(f)
function inverse(A){
  assert(det(A))
  const [x,y,z,w]=A
  return scale(recip(det(A)),[w,-y,-z,x])
}
function *matrices(){
  for(let i=0;i<625;i++)yield [125,25,5,1].map(m=>Math.floor(i/m)%5)
}
const irr=A=>[2,3].includes(f(tr(A)**2-4*det(A)))
const indices=(h,k)=>[...h.slice(k,k+4)]
const C=([i,j,k,l])=>[4*j,i,3*l,2*k].map(f)
const lift=([x,y,z,w])=>mul(pow(basis(11),y),pow(basis(12),f(4*x)),
    pow(basis(13),f(3*w)),pow(basis(14),f(2*z)))
const D=A=>scale(3,add(A,scale(tr(A),I)))
function split(w){
  assert(first(w)===-1||first(w)>=15)
  const [x,y,z,t]=indices(w,15)
  return [4*x,3*(t-z),y-x,2*z-t].map(f)
}
function columns(u,v){
  const [x,y,z,w]=split(u),[p,q,r,s]=split(v)
  return [[x,p,y,q],[z,r,w,s]]
}
const bracketCols=(h,k)=>columns(bracket(h,a),bracket(k,b))
function engel(x,y,n){return n ? bracket(engel(x,y,n-1),y) : x}
for(const [v,row] of [[bracket(basis(4),basis(5)),'0430'],[engel(a,mul(a,b),4),'3344']]){
  assert(first(v)>=11)
  assert.equal(indices(v,11).join(''),row)
}
const shared=new Map(),types=new Map()
for(const A of matrices()){
  const h=lift(A)
  assert.deepEqual(C(indices(h,11)),A)
  assert.deepEqual(bracketCols(h,h),[A,D(A)])
  if(det(A)){
    const T=times(D(A),inverse(A))
    assert.equal(det(T),f(tr(T)+3))
    if(irr(T))shared.set(T.join(''),T)
  }
  if(irr(A)&&tr(A)){
    const key=tr(A)+','+det(A)
    if(!types.has(key))types.set(key,[])
    types.get(key).push(A)
  }
}
assert.equal(shared.size,40)
assert.equal([...shared.values()].filter(T=>tr(T)!==0).length,20)
assert.equal(types.size,8)
const M=T=>scale(3,inverse(add(T,scale(-3,I))))
let tests=0
for(const orbit of types.values()){
  assert.equal(orbit.length,20)
  for(const B of matrices()){
    const d=tr(B)
    if(!d)continue
    const T=orbit.find(t=>f(M(t)[0]+tr(M(t))-1-B[0]*recip(d))===0)
    assert(T)
    const U=times(M(T),[f(2*d),0,0,d])
    const A=add(U,scale(-1,times(B,[1,0,0,0])))
    assert.equal(tr(A),d)
    const h=lift(A),delta=lift(B)
    assert.deepEqual(bracketCols(mul(h,delta),h),[U,times(T,U)])
    tests++
  }
}
assert.equal(tests,4000)
console.log('Verified all bracket maps and', tests, 'nonzero trace / orbit pairs')

const letters={a,b,A:inv(a),B:inv(b)}
const value=w=>mul(one,...[...w].map(c=>letters[c]))
for(const line of `20 babAABBabAAbbABabbAb 0201
20 BABBabABBAABabbAABaB 0204
27 AABAbABabbaBabbABAABaBABAbb 1324
27 AABAbabAAbbABAABBAbaBabbaBB 1311
31 AABAAbAbbaaBBAbabaababABBaabbAb 0103
31 AABAAbbAbaBBaababAAbabaaBBabAbb 3111
31 AABAAbbabAAbaBabaBBabaBabAAbabb 4032
31 AABAbABAABaBabaaBBAbbABBaabaBaB 1430
31 AABAbaBBabAAbbABaBAbbAAbaBBabAB 1011
31 AABAbaabAbbAbaabABAABabbaBabbaB 2021
31 AABAbbABaaBBabaBBaaBAbbABAABaaB 3420
31 AABBAbbABBAAbaaBAbbABaBAbbABaab 3103`.split('\n')){
  const [len,w,row]=line.split(' ')
  assert.equal(w.length,+len)
  const z=+len===20?bracket(value(w),a):value(w)
  const k=+len===27?11:15
  assert(first(z)>=k)
  assert.equal(indices(z,k).join(''),row)
  if(k===15)assert(det(split(z)))
  else{
    const A=C(indices(z,11)),T=times(D(A),inverse(A))
    assert.deepEqual([tr(T),det(T)],[4,2])
  }
}
const reverse=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
const free=w=>[...w].reduce((r,c)=>r.endsWith(reverse(c))?r.slice(0,-1):r+c,'')
const factors=[4,3,2,1,0].map(i=>'H'.repeat(i)+'d'+'h'.repeat(i)).join('')
assert.equal(free('hhhhh'+factors),'hd'.repeat(5))
console.log('Verified 11 shortest representatives and the free norm telescoping')
