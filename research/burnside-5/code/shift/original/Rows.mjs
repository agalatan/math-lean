// Burnside-Shift/Rows.mjs
// Enumerate possible Gram blocks in the five-generator marking of U.
import {mul,power,conj,inv,q,y,bracket} from './Pair.mjs'
import assert from 'node:assert/strict'
const [a,b,c,d,e]=[y,bracket(bracket(y,[1]),y),conj(q,2),conj(q,3),conj(q,4)]
const abc='abcdeABCDE', letter=[a,b,c,d,e,a,b,c,d,e].map((w,i)=>i<5?w:inv(w))
let pivots=[c,mul(inv(c),d),bracket(c,d)]
const exp=(w,l)=>w.filter(j=>j===l).length
const piv=pivots.map(w=>[w[0],Array.from({length:5},(_,i)=>power(w,( i*(5-[0,1,3,2,4][exp(w,w[0])]))%5))])
assert.deepEqual(piv.map(w=>w[0]),[4,6,19])
const coset=w=>{let r=[];for(let [l,p] of piv){const z=p[exp(w,l)];r.push(...z);w=mul(w,z);assert.equal(exp(w,l),0)}return [w.join(","),mul(r)]}
const levels=new Map()
function enumerate(s,g,n){
  const [k,v]=coset(g)
  const words=levels.get(k)??[]
  words.push([s,v]);levels.set(k,words)
  if(!n)return
  for(let i=0;i<10;i++){
    const ch=abc[i]
    if(s.endsWith(abc[(i+5)%10])||s.endsWith(ch+ch))continue
    enumerate(s+ch,mul(g,letter[i]),n-1)
  }
}
const radius=Number(process.argv[2]??4)
enumerate('',[],radius)
import fs from 'node:fs'
const K=new Map()
for(const x of levels.values())for(const w of x){
  const k=w[1].join(',')
  if(!K.has(k))K.set(k,K.size)
  w[1]=K.get(k)
}
const keys=[...K.keys()].map(s=>s?s.split(',').map(Number):[])
const prod=keys.map(z=>keys.map(w=>mul(z,inv(w)).join(',')))
assert.equal([...levels.values()].reduce((s,w)=>s+w.length,0),71381)
const stubs=[...levels.values()].filter(z=>z.length>=2)
const compact=new Map(prod.flat().map((v,i)=>[v,i]))
let t=0
for(const key of compact.keys())compact.set(key,t++)
assert(t===125)
const data={levels:stubs,P:prod.map(row=>row.map(k=>compact.get(k)))}
console.log('blocks',levels.size,stubs.length,'non-trivial',stubs.reduce((s,w)=>s+w.length*w.length,0),'entries',K.size)
fs.writeFileSync('radius'+radius+'.json',JSON.stringify(data))
