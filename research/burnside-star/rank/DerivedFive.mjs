// research/burnside-star/rank/DerivedFive.mjs
// codex-2127. Universal third derived quotient at length five.
// Collector and overlap equations adapted from score/Layer.mjs.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const height=41,stride=height+1
const rules=Array.from({length:stride*stride},()=>[])
for(let line of readFileSync(new URL('FiveTable.txt',import.meta.url),'utf8').trim().split('\n')){
 const [i,j,...w]=line.split(' ').map(Number)
 assert(Number.isInteger(i) && 1<=i && i<=8 && i<j && Number.isInteger(j) && j<=41)
 assert(w.length && w.every(t=>Number.isInteger(t) && t>j && t<=41))
 if(i>=3)assert(w.every(t=>t>=9))
 assert.equal(rules[i*stride+j].length,0)
 rules[i*stride+j]=w
}

function collect(w,initial=[]){
  const exp=new Uint8Array(stride),extras=new Uint8Array(stride*stride)
  function add(t,r=1){extras[t]=(extras[t]+5+r)%5}
  for(const t of initial)add(t)
  function insert(i){
    const displaced=[]
    for(let j=height;j>i;j--)if(exp[j]){
      const t=i*stride+j
      add(t,exp[j])
      if(rules[t].length)displaced.push(j)
    }
    const carry=++exp[i]===5
    if(carry){exp[i]=0;add(i*stride+i)}
    if(!displaced.length&&!carry)return
    const start=carry?i+1:displaced.at(-1),suffix=exp.slice(start)
    exp.fill(0,start)
    if(carry)for(const k of rules[i*stride+i])insert(k)
    for(let j=start;j<=height;j++)for(let r=0;r<suffix[j-start];r++){
      insert(j)
      for(const k of rules[i*stride+j])insert(k)
    }
  }
  for(const i of w)insert(i)
  return [exp.join(''),extras]
}
const rows=new Map()
function row(a){
  for(let i=0;i<a.length;i++)if(a[i]){
    const b=rows.get(i)
    if(!b){
      const f=[0,1,3,2,4][a[i]]
      for(let j=i;j<a.length;j++)a[j]=a[j]*f%5
      rows.set(i,a);return
    }
    const f=5-a[i]
    for(let j=i;j<a.length;j++)a[j]=(a[j]+f*b[j])%5
  }
}
function overlap(a,b){
  assert.equal(a[0],b[0])
  row(a[1].map((t,j)=>(t+5-b[1][j])%5))
}
const defs=new Set()
for(let i=1;i<=41;i++)for(let j=i+1;j<=41;j++){
  const t=i*stride+j,w=rules[t]
  if(w.length!==1||defs.has(w[0]))continue
  defs.add(w[0]);const a=new Uint8Array(stride*stride);a[t]=1;row(a)
}
assert.equal(rows.size,39)
for(let i=9;i<=41;i++)for(let j=i+1;j<=41;j++){
  const a=new Uint8Array(stride*stride);a[i*stride+j]=1;row(a)
}
let count=0
for(let i=1;i<=height;i++){
  const ii=i*stride+i
  // Self-overlap of a fifth power.
  overlap(collect([...rules[ii],i],[ii]),collect([i,...rules[ii]],[ii]))
  for(let j=i+1;j<=height;j++){
    const ij=i*stride+j,jj=j*stride+j
    overlap(collect([j,...rules[ii]],[ii]),collect([i,j,...rules[ij],i,i,i,i],[ij]));count++
    overlap(collect([...rules[jj],i],[jj]),collect([j,j,j,j,i,j,...rules[ij]],[ij]));count++
    for(let k=j+1;k<=height;k++){
      const jk=j*stride+k
      overlap(collect([j,k,...rules[jk],i],[jk]),collect([k,i,j,...rules[ij]],[ij]));count++
    }
  }
}
assert.equal(count,12300)
assert.equal(rows.size,845)
console.log(count,'mixed overlaps. Rank after overlaps',rows.size)
function read(w){
 return collect([...w].flatMap(c=>({a:[1],b:[2],A:[1,1,1,1],B:[2,2,2,2]})[c]))
}
function scan(w){
 const [base,a]=read(w)
 assert.equal(base,'0'.repeat(stride))
 row(a)
}
const flip=c=>({a:'A',A:'a',b:'B',B:'b'})[c]
const cyclic=new Set()
function visit(w){
 if(w.length && flip(w[0])!==w.at(-1)){
   const v=[...w].reverse().map(flip).join('')
   const rr=[...w].flatMap((_,i)=>[(w+w).slice(i,i+w.length),(v+v).slice(i,i+v.length)])
   cyclic.add(rr.sort()[0])
 }
 if(w.length===5)return
 for(let c of ['a','b','A','B'])if(c!==flip(w.at(-1)))visit(w+c)
}
visit('')
assert.equal(cyclic.size,51)
for(let w of cyclic) scan(w.repeat(5))
assert.equal(rows.size,861)
scan('aabABABaBBabAbABababABBABaBabAABabbabAbbAB')
console.log('Through five letters:',cyclic.size,'types, full rank',rows.size,'and J2 is trivial.')

// Normal closure inside the elementary abelian tail, slots 9 through 41.
function close(words){
 rows.clear()
 function add(v){
   const before=rows.size
   row(v.slice())
   if(before===rows.size)return
   for(let i=1;i<=2;i++){
     const d=new Uint8Array(stride)
     for(let j=9;j<=41;j++)if(v[j])for(let t of rules[i*stride+j])d[t]=(d[t]+v[j])%5
     add(d)
   }
 }
 for(const v of words)add(v)
 return height-rows.size
}
const lists=[]
function roots(w,blocks){
 if(w.length>8 || (w.length===8 && blocks!==4))return
 if(blocks>0 && blocks%2===0 && w.length>5){
   const v=[...w].reverse().map(flip).join('')
   if([w,v].every(u=>[...u].every((_,i)=>u[i].toLowerCase()!=='a'||u.at(i-1).toLowerCase()!=='b'||(u+u).slice(i,i+u.length)>=w))){
     const s=read(w.repeat(5))[0]
     assert.equal(s.slice(0,9),'0'.repeat(9))
     lists.push({length:w.length,blocks,row:Uint8Array.from(s,Number)})
   }
 }
 if(blocks===4 && w.length>=6)return
 if(blocks>=6)return
 for(let c of blocks%2?['b','B']:['a','A'])for(let n of [1,2])roots(w+c.repeat(n),blocks+1)
}
roots('',0)
for(const [l,count,dimension] of [[6,38,32],[7,118,31],[4,47,33]]){
 const selected=lists.filter(x=>l===4?x.blocks<=4:x.length<=l)
 const log=close(selected.map(x=>x.row))
 assert.equal(selected.length,count)
 assert.equal(log,dimension)
 console.log(l===4?'Four syllables':l+' letters',selected.length,'added types, log order',log)
}
