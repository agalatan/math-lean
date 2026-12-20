// research/burnside-star/code/Origin.mjs
// codex-2127. Free reductions, lattice crossings, finite images and an affine test.
import assert from 'node:assert/strict'
import { a,b,mod,times,inv,product,zero,v } from './Hww.mjs'

const w='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
const inverse=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
const pw=(x,i)=>i<0?inverse(x).repeat(-i):x.repeat(i)
const conj=(x,y)=>x+y+inverse(x)
const comm=(x,y)=>inverse(x)+inverse(y)+x+y
function reduce(str,periodic=false){
  const stack=[]
  for(const c of str){
    if(stack.at(-1)===inverse(c))stack.pop()
    else if(periodic && c.toLowerCase()==='b' && stack.slice(-2).join('')===c+c){
      stack.splice(-2,2,inverse(c),inverse(c))
    }else stack.push(c)
  }
  return stack.join('')
}
const c='abAB',ks=[0,-2,1,-1,2],X=k=>conj('a'+pw('b',k),c)
assert.equal(w.length,42)
assert.equal(reduce(ks.map((k,j)=>X(k)+(j===4?'abbbbbA':'')+'B').join('')),w)
const orbit=times(5,i=>conj('B'.repeat(i)+'a'+pw('b',3*i),c))
assert.equal(reduce(orbit.join(''),true),reduce(w,true))
const L='abA',C='Aba'
const lifts=times(5,j=>pw(C,-j)+pw('b',-j)+L+pw('b',j-1)+pw(C,j+1))
const evalR=s=>product([...s].map(x=>({a,b,A:inv(a),B:inv(b)})[x]))
assert.deepEqual(lifts.map(evalR),v)
assert.deepEqual(evalR(w),zero())
const F=k=>times(5,i=>lifts[mod(k*i)]).join('')
assert.equal(reduce('A'+w+'a',true),reduce(F(2),true))
const other='abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB'
assert.equal(other.length,47)
assert.equal(reduce(F(-2),true),reduce(conj('abABABBabbabAbbABBaB',other),true))
for(const k of [1,2,3,4])assert.deepEqual(product(times(5,i=>v[mod(i*k)])),zero())
// Eliminate v4 by the forward pentagon and work in a free group on a..d.
const v4=inverse('abcd')
const p='D',q='A',r=inverse('c'+v4),s='C'
assert.equal(reduce('ac'+v4+'bd'),reduce(comm(q,r)+comm(s,inverse(p))))
// Signed crossings of horizontal rays. The path never leaves the strip.
let x=0,y=0
const wind=times(5,()=>[0,0])
for(const ch of w){
  if(ch==='a')x++
  if(ch==='A')x--
  if(ch==='b'||ch==='B'){
    const sign=ch==='b'?1:-1
    for(let i=0;i<x;i++)wind[4+Math.min(y,y+sign)][i]+=sign
    y+=sign
  }
  assert(0<=x&&x<=2&&-4<=y&&y<=1)
}
assert.deepEqual([x,y],[0,0])
assert.deepEqual(wind,times(5,()=>[1,1]))
console.log('J2 and L47 checked, winding 2 by 5 with all entries +1, both trivial in R.')

// An affine map z -> zeta^i z + u has coefficients in Z[zeta], zeta^5=1.
// Keep five coefficients, subtracting the last via 1+...+zeta^4=0.
const normalize=u=>u.map(n=>n-u[4])
const plus=(u,v)=>normalize(u.map((n,i)=>n+v[i]))
const shift=(u,k)=>times(5,i=>u[mod(i-k)])
const compose=([i,u],[j,v])=>[mod(i+j),plus(u,shift(v,i))]
const invert=([i,u])=>[mod(-i),normalize(shift(u,-i).map(n=>-n))]
const identity=[0,[0,0,0,0,0]]
const delta= [[4,1,-1],[0,3,1],[1,2,-1],[3,2,1],[0,2,1],[0,3,-1],[0,1,1],[4,2,-1]]
  .map(([i,j,k])=>pw(conj(pw(lifts[0],i),lifts[j]),k)).join('')
assert.deepEqual(evalR(delta),zero())
for(let t=0;t<5;t++){
  const a=[mod(-t),[1,0,0,0,0]],b=[1,identity[1]]
  const image=[...delta].map(c=>({a,b,A:invert(a),B:invert(b)})[c]).reduce(compose,identity)
  assert.deepEqual(image,[0,normalize([0,0,0,5,-5])])
}
console.log('Delta gives translation 5 zeta^3 (1-zeta) for each omitted finite slope.')
