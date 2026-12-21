// codex-8e3d, #422. The two alphabets of Twice.md.
import assert from 'node:assert/strict'
import {a,h as b,inv,mul,pow,bracket as comm,first,one} from '../burnside-pentagon/collect.mjs'
import {v,D,subgroup,derived} from './FifthCharacter.mjs'
const diff=(g,t)=>mul(g,t,inv(g),inv(t))
function data(V,r){
  const m=diff(V,r),n=diff(V,m),s=diff(V,n)
  const u=comm(r,m),j=comm(r,n)
  return {m,n,s,u,j,X:comm(u,r),Y:mul(s,inv(j))}
}
const marked=data(v,D[0])
assert.deepEqual(marked.X,one)
assert.deepEqual(marked.Y,one)
const G=subgroup([v,D[0]])
assert.equal(G.length,6)
assert.equal(subgroup([marked.u,marked.j]).length,2)
const complete=subgroup([a,b])
const lower=[null,complete]
for(let i=2;i<=8;i++)lower.push(derived(lower.at(-1),complete))
assert.deepEqual(lower.slice(1).map(l=>l.length),[34,32,31,29,26,24,20,16])
for(const i of [7,8])assert(lower[i].every(x=>first(x)>34-lower[i].length))

// Free marks for the second pair, V=a and r=b. Verify both relations
// occupy independent fourth-layer lines and compute the commutator ranks.
const {X,Y}=data(a,b)
assert.equal(subgroup([...lower[5],X,Y]).length,28)
const normal=[X,Y]
const deltas=derived(normal,complete)
assert.equal(deltas.length,26)
assert.equal(subgroup([...deltas,...lower[5]]).length,26)
const ranks=[]
for(let i=0;i<5;i++){
  const h=mul(Y,pow(X,i))
  ranks.push(subgroup([...lower[6],...derived([h],complete)]).length-24)
}
assert.deepEqual(ranks,[2,1,2,2,2])

// Free first pair. Read layer seven with both orders of the marks.
const layer=x=>[...x].slice(15,19)
const expected=[[1,4,0,0],[4,4,0,0],[0,0,4,1],[0,0,3,1]]
for(const [i,V,Z] of [[0,a,b],[2,b,a]]){
  const t=data(V,diff(V,inv(Z)))
  assert(first(t.X)>=15 && first(t.Y)>=15)
  assert.deepEqual(layer(t.X),expected[i])
  assert.deepEqual(layer(t.Y),expected[i+1])
  const c=comm(Z,V),p=comm(comm(comm(c,Z),comm(c,V)),V)
  assert.deepEqual(layer(p),layer(mul(pow(t.X,2),t.Y)))
}
for(const i of [0,2]) {
  const x=expected[i],y=expected[i+1]
  assert((x[i]*y[i+1]-x[i+1]*y[i])%5)
}
console.log('Two fourth-layer relations, marked pair and full seventh-layer span checked.')
