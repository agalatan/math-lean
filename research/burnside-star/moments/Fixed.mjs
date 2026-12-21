// research/burnside-star/moments/Fixed.mjs
// codex-2127 · #223. Retain only tail differences for the proposed roots.
import assert from 'node:assert/strict'
import { candidates, parameters } from './Boundary.mjs'
import { log } from './Target.mjs'
import { prefix, fifth, suffix, cols } from '../lifts/FullCubicLabels.mjs'
const mod=x=>(x%5+5)%5, inv=[0,1,3,2,4]
const pivots=[]
// All coefficients through ten, then a prefix ending at degree nine.
const cap=cols.findIndex(x=>x>=2048), nine=cols.findIndex(x=>x>=1024)
function reduce(row){
 for(let j=0;j<row.length;j++)if(row[j]){
  if(!pivots[j])return j
  const v=5-row[j]
  for(let i=j;i<row.length;i++)row[i]=(row[i]+pivots[j][i]*v)%5
 }
 return -1
}
const cache=new Map()
function info(v){
 const key=v.join('')
 if(cache.has(key))return cache.get(key)
 const a=prefix(v), b=fifth(a).slice(0,cap)
 const out=[]
 // No two tails fit. A single exponent enters linearly.
 if(v[0]||v[1])for(const [w,c] of suffix)if(c<=5)
  out.push(fifth(a+w).slice(0,cap).map((x,j)=>mod(x-b[j])))
 const value=[b,out]
 cache.set(key,value)
 return value
}
// Direct dual certificate. Each key is a leading 1 followed by monomial bits.
const keys=[263,267,271,281,283,287,295,303,315,535,539,541,551,555,563,565,567,569,571,573,599,615,629,1079,1083,1085,1111,1115,1117,1127,1131,1133,1139,1141,1145]
const ids=keys.map(x=>cols.indexOf(x))
assert(ids.every(x=>x>=0))
function certificate({a,b,f,j,r}){
 const coeff=[
  4+4*j+2*r+a*a+2*a*b,2+2*a+r+3*a*a,4+2*a+b,3*a+b+j+3*a*b,3*b,3,4+2*a+b+2*f,1,4,
  4+4*a,4+4*a,2+2*a,4,4+a,a+4*b,3*a+2*b,1,4*b,3,1,4,1,3,
  3,4,3,3,4,3,3,2,1,2,1,1
 ].map(mod)
 assert.equal(coeff.length,ids.length)
 return x=>mod(coeff.reduce((v,t,i)=>v+t*x[ids[i]],0))
}
const outcomes=new Set()
for(const list of candidates){
 const dot=certificate(parameters.get(list))
 pivots.length=0
 let tar=log.slice(0,cap)
 for(const [s,v] of list){
  const [b,out]=info(v)
  tar=tar.map((x,j)=>mod(x-s*b[j]))
  for(const a of out){
   assert.equal(dot(a),0)
   const row=a.slice(), i=reduce(row)
   if(i>=0)pivots[i]=row.map(x=>x*inv[row[i]]%5)
  }
 }
 assert.equal(dot(tar),2)
 const i=reduce(tar)
 assert(i>=nine)
 outcomes.add([pivots.filter(Boolean).length,i,cols[i].toString(2).slice(1),tar[i]].join('/'))
}
assert.deepEqual([...outcomes],['127/174/0001111001/2'])
console.log('No list survives. Rank, pivot, monomial and residue',...outcomes)
