// Burnside-Collision/Blocks.mjs
// Enumerate possible Gram blocks in the five-generator marking of U.
import {mul,power,conj,inv,q,y,bracket} from './Pair.mjs'
import assert from 'node:assert/strict'
const [a,b,c,d,e]=[y,[5],conj(q,2),conj(q,3),conj(q,4)]
const abc='abcdeABCDE', letter=[a,b,c,d,e,a,b,c,d,e].map((w,i)=>i<5?w:inv(w))
let pivots=[c,mul(inv(c),d),bracket(c,d)]
const exp=(w,l)=>w.filter(j=>j===l).length
const piv=pivots.map(w=>[w[0],Array.from({length:5},(_,i)=>power(w,( i*(5-[0,1,3,2,4][exp(w,w[0])]))%5))])
assert.deepEqual(piv.map(w=>w[0]),[4,6,19])
const coset=w=>{for(let [l,p] of piv){w=mul(w,p[exp(w,l)]);assert.equal(exp(w,l),0)}return w.join(',')}
const levels=new Map()
function enumerate(s,g,n){
  const k=coset(g)
  const words=levels.get(k)??[]
  words.push(s);levels.set(k,words)
  if(!n)return
  for(let i=0;i<10;i++){
    const ch=abc[i]
    if(s.endsWith(abc[(i+5)%10])||s.endsWith(ch+ch))continue
    enumerate(s+ch,mul(g,letter[i]),n-1)
  }
}
const radius=Number(process.argv[2]??4)
enumerate('',[],radius)
function diff(s,t){
  while(s.length&&t.length&&s[0]===t[0]){s=s.slice(1);t=t.slice(1)}
  let w=[...s].reverse().map(c=>abc[(abc.indexOf(c)+5)%10]).join('')+t
  return w.replace(/(.)\1\1(\1)?/g,m=>abc[(abc.indexOf(m[0])+5)%10].repeat(5-m.length))
}
const mix=new Set(),sizes={}
let count=0,pairs=0
for(const list of levels.values()){
  const n=list.length
  count+=n;sizes[n]=(sizes[n]??0)+1
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const w=diff(list[j],list[i])
    if(/[abe]/i.test(w)){pairs++;mix.add(w)}
  }
}
console.log({radius,count,sizes,mixedPairs:pairs,uniqueOriented:mix.size})
const short=[...mix].sort((a,b)=>a.length-b.length||a.localeCompare(b))
console.log('First mixed differences surviving the R filter',short.slice(0,24))
const outside=short.filter(w=>/[ab]/i.test(w))
console.log('Mixed differences using a or b',outside.length,outside.slice(0,20))
