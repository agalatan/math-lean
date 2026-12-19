// Burnside-Collision/Seed.mjs
// Emit short equations for a mixed sum of squares search. Signed integers
// 1..25 are edges, 26..30 name the five U-generators. Zero is never used.
import {alphabet, inv, inverse, norm, weight, t, rels, U} from './Index25.mjs'
import {mul, power, conj, inv as invert, q, y, bracket} from './Pair.mjs'
import assert from 'node:assert/strict'
import fs from 'node:fs'
const arr=Array.from({length:5},(_,i)=>i), next=(j,c)=>(5+j+weight(c))%5
function trace(j,w){
  const out=[]
  for(const c of w){
    const l=alphabet.indexOf(c), k=next(j,c)
    out.push(l<5?5*j+l+1:-(5*k+l-4))
    j=k
  }
  return out
}
const tree=new Set(t.slice(1,5).map(w=>Math.abs(trace(0,w)[0])))
const omit=s=>s.filter(z=>!tree.has(Math.abs(z)))
const markers=U.map((w,i)=>[...omit(trace(0,w)),-26-i])
const sources=[...rels,norm('aD',2),norm('ac',1),norm('aC',1),norm('ad',2)]
const rows=sources.flatMap(w=>arr.map(i=>({i,w,word:omit(trace(i,w))})))
const rowVal=w=>mul(...[...w].map(c=>{const i=alphabet.indexOf(c),z=conj(y,i%5);return i<5?z:invert(z)}))
const values=[[]]
for(const i of arr)for(const j of arr){
  const l=alphabet[j],g=t[i]+l+inverse(t[next(i,l)])
  values.push(rowVal(g))
}
values.push(...U.map(rowVal))
const val=s=>mul(...s.map(i=>i>0?values[i]:invert(values[-i])))
for(const j of tree)assert.deepEqual(values[j],[])
for(const w of [...markers,...rows.map(o=>o.word)])assert.deepEqual(val(w),[])
assert.deepEqual(values[28],conj(q,2));assert.deepEqual(values[29],conj(q,3))
const laplacian=[{w:[],n:8}]
for(const i of [28,29])for(const w of [[i],[-i],[i,i],[-i,-i]])laplacian.push({w,n:-1})
const data={tree:[...tree],markers,rows,laplacian,polynomial:[0,-8,3]}
console.log({tree,markers,count:rows.length,maxLength:Math.max(...rows.map(o=>o.word.length))})
if(process.argv[2])fs.writeFileSync(process.argv[2],JSON.stringify(data,null,2)+'\n')
export {values,val,markers,laplacian,rows}
