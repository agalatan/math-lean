// product24/patch.mjs
import assert from 'node:assert/strict'
import {readFileSync, writeFileSync} from 'node:fs'
import * as G from './group.mjs'
import {root,fifth,unit,mul,residue,mod} from './support.mjs'

const {Z,first}=JSON.parse(readFileSync('low3seed.json'))
const target=G.word(Z)
const ly=w=>[...w].every((_,i)=>!i||w<w.slice(i))
const memo=new Map()
function bracket(w) {
  if(w.length===1)return G.word(w)
  if(memo.has(w))return memo.get(w)
  let i=1
  while(!ly(w.slice(i)))i++
  const v=G.br(bracket(w.slice(0,i)),bracket(w.slice(i)))
  memo.set(w,v)
  return v
}
const collect=r=>r.reduce((u,[w,k])=>G.prod(u,G.pw(bracket(w),k)),G.unit())
const product=R=>R.reduce((p,r)=>G.prod(p,G.pw(r,5)),G.unit())
const d='xxxxxyxyyy',e='xxyyyxyyy'
const patch=[[16,d,2],[18,d,2],[4,e,1],[3,e,-1]]
first[4]=Array.from({length:6},()=>first[4]).flat()
first[7].push(["x",25])
const roots=first.map(collect)
const initial=product(roots)
const goal=G.prod(G.inv(initial),target)
console.log('Initial central discrepancy P^-1 Z',G.show(goal))
for(const [i,w,k] of patch){
  const copy=roots.slice()
  copy[i-1]=G.prod(copy[i-1],bracket(w))
  const change=G.prod(G.inv(initial),product(copy))
  console.log('Root',i,'bracket',w,'exponent',k,'unit response',G.show(change))
  first[i-1].push([w,k])
}
assert.deepEqual(product(first.map(collect)),target)
const magnus=first.reduce((p,r)=>{
  const v=fifth(root(r))
  v[1]=1
  return mul(p,v)
},unit)
assert(magnus.every((v,i)=>!mod(v-residue[i])))
console.log('All 104 coordinates and all Magnus coefficients through degree 13 modulo five verified.')
writeFileSync('lowMseed.json',JSON.stringify({Z,first}))
