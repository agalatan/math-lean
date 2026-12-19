// codex-8e3d, #74. Partition the minimum spellings using the marked quotient.
import assert from 'node:assert/strict'
import {mul,inv,bracket} from '../../../burnside-collision/checks/Pair.mjs'
import {solutions} from './shortest.mjs'
const by=(g,h)=>mul(inv(h),g,h)
const a=[1],b=by(a,[2]),c=by(b,[2])
const letters={a,b,c,A:inv(a),B:inv(b),C:inv(c)}
const read=w=>mul(...[...w].map(t=>letters[t]))
const d=read("abAB"),q=by(d,inv(a)),h=bracket(c,b)
const E=by(d,c),V=mul(inv(E),by(inv(q),c))
const W=bracket(E,V),E1=by(E,h),V1=by(V,h),P=by(E1,V1)
const g=bracket(bracket(by(a,mul(inv(q),c,h)),P),P)
assert.deepEqual(by(P,g),P)
const vals=new Map(),acted=new Map(),distinct=new Map()
function add(m,x,t){
 const k=x.join(',')
 if(!m.has(k))m.set(k,[])
 m.get(k).push(t)
}
for(const t of solutions){
 const T=read(t),U=by(P,T)
 if(!vals.has(T.join(",")))add(distinct,U,t)
 add(vals,T,t)
 add(acted,U,t)
 assert.deepEqual(bracket(P,U),[])
 assert.deepEqual(bracket(E1,mul(V1,bracket(P,T))),W)
}
function histogram(m){
 const h={}
 for(const a of m.values())h[a.length]=(h[a.length]??0)+1
 return h
}
console.log("T images",vals.size,histogram(vals),"P^T images",acted.size,histogram(acted))
assert.equal(vals.size,586)
assert.deepEqual(histogram(vals),{1:526,2:60})
assert.equal(acted.size,386)
assert.deepEqual(histogram(acted),{1:204,2:120,3:48,4:12,5:2})

// Every doubleton is a genuine ordinary identity. Its differing block
// is half of a fifth power (ab)^5, allowing reversal and inversion.
const block=(t,i)=>t.slice(i,i+5)
function equalByFifths(u,v){
 for(let i=0;i<=u.length-5;i++){
  if(u.slice(0,i)!==v.slice(0,i)||u.slice(i+5)!==v.slice(i+5))continue
  const w=block(u,i)+[...block(v,i)].reverse().map(c=>
    c===c.toUpperCase()?c.toLowerCase():c.toUpperCase()).join('')
  if(w===w.slice(0,2).repeat(5))return w.slice(0,2)
 }
}
const roots=new Set()
for (const pair of vals.values())if(pair.length===2){
 const word=equalByFifths(...pair)
 assert.ok(word)
 roots.add(word)
}
export const tests=[]
for(const [u,...rest] of distinct.values())for(const v of rest)tests.push([u,v])
assert.deepEqual(histogram(distinct),{1:232,2:110,3:42,4:2})
assert.equal(tests.length,200)
console.log("Ordinary pairs from fifth powers", [...roots].sort())
console.log("P^T on 586 representatives",histogram(distinct),"tests",tests.length)
if(process.argv.includes("--pairs"))for(const [u,v] of tests)console.log("compare",u,v)
