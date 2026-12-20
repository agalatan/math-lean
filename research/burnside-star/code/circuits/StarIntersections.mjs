// research/burnside-star/code/circuits/StarIntersections.mjs
// codex-2127 · research only, task #189
// Run with Node.js >=20 using ../Hww.mjs. All operations are in the HWW group.
import assert from 'node:assert/strict'
import {zero,mul,bracket,power,a,b,v,closure} from '../Hww.mjs'

const lead=g=>g.findIndex(c=>c!==0)
const basis=i=>{const g=zero();g[i]=1;return g}
const H=closure(v)
const P=new Map(H.map(g=>[lead(g),g]))
const I=[2,5,8,10,14,17,20,22,26,28,31,34]
const tags=[3,7,12,13,18,25,24,27,30,-1,33,-1]
assert.deepEqual([...P.keys()].sort((i,j)=>i-j),I)
assert(tags.every(i=>!P.has(i)))
function residue(g){
  for(const i of I)while(g[i])g=mul(g,P.get(i))
  return g
}
for(const [i,t] of [[28,[4,0,0,0,0,3,3]],[31,[2,0,1,1]],[34,[4]]])assert.deepEqual(P.get(i).slice(i),t)
const lower=W=>closure(W.flatMap(g=>v.map(t=>bracket(g,t))),v)
const W3=lower(lower(H))
assert.equal(W3.length,5)
for(const i of [28,31,34])assert.equal(closure([...W3,P.get(i)]).length,W3.length)
for(const i of [28,31])for(const j of [28,31,34])assert.deepEqual(bracket(P.get(i),P.get(j)),zero())
for(const x of [1,2,3,4]){
  const Q=new Map(P)
  Q.set(17,mul(P.get(17),power(P.get(20),1-x)))
  Q.set(28,mul(P.get(28),power(P.get(31),2-x)))
  for(const [n,i] of I.entries()){
    const p=Q.get(i),t=tags[n],k=t<0?34:t
    assert.equal(lead(p),i)
    for(let j=3;j<=34;j++){
      const d=lead(bracket(p,basis(j)))
      assert(d===-1||d>k)
    }
    for(let y=0;y<5;y++){
      const h=mul(power(a,x),power(b,y))
      assert.equal(lead(residue(bracket(p,h))),t)
    }
  }
  console.log('x =',x,'tags',tags.join(' '),'survivors P28 P31^'+((7-x)%5)+', P34')
}
for(const i of [28,31,34])console.log('P'+i,P.get(i).flatMap((z,j)=>z?['g'+j+'^'+z]:[]).join(' '))
console.log('All tests passed.')
