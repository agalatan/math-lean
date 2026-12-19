// Burnside-Shift/Profiles.mjs
import fs from 'node:fs'
import assert from 'node:assert/strict'
const flip=c=>String.fromCharCode(c.charCodeAt(0)^32)
const inverse=w=>[...w].reverse().map(flip).join('')
const reduce=w=>{let s=[];for(let i of w){if(s.at(-1)===flip(i))s.pop();else if(s.at(-1)===i&&s.at(-2)===i){s.pop();s.pop();s.push(flip(i),flip(i))}else s.push(i)}return s.join('')}
function cyclic(w){
  w=reduce(w)
  while(w.length>1&&w[0].toLowerCase()===w.at(-1).toLowerCase()){
    const k=w[0]===w[1]?2:1;if(k===w.length)break;w=reduce(w.slice(k)+w.slice(0,k))
  }
  return w
}
function canon(w){
 let t=w;
 for(const z of [w,inverse(w)])for(let i=0;i<z.length;i++){
  const h=z.slice(i)+z.slice(0,i)
  if(h<t)t=h
 }
 return t
}
const ids=process.argv[2]??'4'
const rows=fs.readFileSync('classes'+ids+'.txt','utf8').trim().split('\n').map(l=>l.split(' ').map(s=>s==='-'?'':s))
const links=fs.readFileSync(ids==='4'?'four.txt':'five.txt','utf8').trim().split('\n')
const words=new Map(),types=new Map()
for(const l of links){
 const [a,b,k]=l.split(' ').map(Number)
 assert.equal(rows[a][0],rows[b][0])
 const key=canon(cyclic(rows[a][1]+inverse(rows[b][1])))
 const s=cyclic(rows[a][2]+inverse(rows[b][2]))
 assert.equal(k,s.length)
 const t=canon(s)
 if(words.has(key)){let q=words.get(key);assert.equal(q[2],t);q[0]++;continue}
 words.set(key,[1,key,t,k,k])
 if(!types.has(t))types.set(t,[])
 types.get(t).push(key)
}
console.log(words.size,types.size)
for(const [w,L] of types)console.log(w.length,w,L.length,L.slice(0,8))
console.log('marker types', [...words.values()].slice(0,12))
const hard=['CdEcDe','CddEDceD','CCDcddcD','CDCdcDcd','CDcDCdcd']
const flip2=s=>[...s].reverse().map(flip).join('')
const p='YXyx', q=flip2(p)+'X'+p+'x'
const xy=[ 'y',flip2(p)+'Y'+p+'y', ...[2,3,4].map(i=>'X'.repeat(i)+q+'x'.repeat(i)) ]
const evalxy=z=>canon(cyclic([...z].map(c=>{const t=xy['abcde'.indexOf(c.toLowerCase())];return c>='a'?t:flip2(t)}).join('')))
const H=new Set(hard.map(evalxy))
assert.equal(H.size,5)
for(const v of H)assert(types.has(v))
const must=new Set(),other=new Set()
for(const [v,ll] of types){
 if(!H.has(v))assert(v.slice(0,v.length/5).repeat(5)===v)
 for(const w of ll){
   const z=canon(cyclic(w.replace(/[abeABE]/g,'')))
   if(!H.has(v))must.add(z)
   else other.add(z)
 }
}
console.log('all easy projections',must,'all hard projections',other.size)
assert.equal(links.length,459552)
assert.equal(words.size,3088)
assert.equal(types.size,14)
assert.deepEqual(must,new Set(['','CDCDCDCDCD']))
// Verify the literal differences. Do not expand a cyclically simplified
// marker relator here, because c^5 need not vanish in the ambient free product.
for(const [,w,s] of rows){
 const a=reduce([...w].map(c=>{const t=xy['abcde'.indexOf(c.toLowerCase())];return c>='a'?t:flip2(t)}).join(''))
 assert.equal(a,s)
}
console.log('Verified all literal expansions and all short profiles.')
