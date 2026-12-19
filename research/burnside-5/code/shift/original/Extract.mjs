// Burnside-Shift/Extract.mjs
// Test the explicitly witnessed equalities and square rows of CheckSOS.mjs.
// A successful shift below 625/179 forces a collision even without extra splits.
import './CheckSOS.mjs'
import fs from 'node:fs'
import assert from 'node:assert/strict'
const cert=process.argv[2]?JSON.parse(fs.readFileSync(process.argv[2],'utf8')):{equalities:[],factors:[]}
const flip=c=>String.fromCharCode(c.charCodeAt(0)^32)
const inv=w=>[...w].reverse().map(flip).join('')
function reduce(w){
 const s=[]
 for(const x of w){
  if(s.at(-1)===flip(x))s.pop()
  else if(s.at(-1)===x && s.at(-2)===x){s.pop();s.pop();s.push(flip(x),flip(x))}
  else s.push(x)
 }
 return s.join('')
}
const p=['c','C','cc','CC','d','D','dd','DD']
const probes=['']
let shell=['']
for(let j=1;j<=4;j++){
 shell=shell.flatMap(w=>p.filter(a=>!w||a[0].toLowerCase()!==w.at(-1).toLowerCase()).map(a=>w+a))
 probes.push(...shell)
}
assert.equal(probes.length,681)
const M=169
const tests=probes.slice(0,M)
function run(equations){
 const rows=new Set(['',...p])
 const pairs=[]
 function record(s,t,u,v){
  const words=[s,t,u,v].map(reduce)
  for(const a of words)rows.add(a)
  pairs.push(words)
 }
 for(const [,r] of cert.factors)for(const [w] of r)rows.add(reduce(w))
 for(const [w,z] of equations){
  record('',w,'',z)
  for(const h of [w,z])for(let i=1;i<=h.length;i++)record('',h,inv(h.slice(0,i)),h.slice(i))
 }
 // Include decompositions of all Gram entries. This also handles two
 // marker expressions that expand to the very same ambient free word.
 const pp='YXyx',qq=inv(pp)+'X'+pp+'x'
 const mark=['y',inv(pp)+'Y'+pp+'y',...[2,3,4].map(i=>'X'.repeat(i)+qq+'x'.repeat(i))]
 function ambient(w){
  return reduce([...w].map(c=>{const r=mark['abcde'.indexOf(c.toLowerCase())];return c>='a'?r:inv(r)}).join(''))
 }
 const seen=new Map()
 const add=(s,t)=>{
  const k=ambient(inv(s)+t)
  if(seen.has(k))record(s,t,...seen.get(k))
  else seen.set(k,[s,t])
 }
 // Use original row strings for expansion, then pass to marker normal forms.
 for(const h of equations)for(const w of h.slice(0,2))add('',w)
 for(const [,r] of [...cert.factors,[0,['',...p].map(w=>[w])]])for(const [s] of r)for(const [t] of r)add(s,t)
 for(const s of rows)record(s,s,'','')
 const idx=new Map([...rows].map((s,i)=>[s,i*M]))
 const rules=pairs.map(row=>row.map(w=>idx.get(w)))
 const n=rows.size*M,parent=Int32Array.from({length:n},(_,i)=>i)
 function find(x){while(parent[x]!==x)x=parent[x]=parent[parent[x]];return x}
 let merges=0
 function unite(a,b){
  a=find(a);b=find(b)
  if(a===b)return
  parent[Math.max(a,b)]=Math.min(a,b)
  merges++
 }
 const names=new Map()
 for(const [s,i] of idx)for(let j=0;j<M;j++){
  const h=reduce(s+tests[j])
  if(names.has(h))unite(i+j,names.get(h))
  else names.set(h,i+j)
 }
 function collision(){
  const m=new Map()
  for(const w of probes){
   assert(names.has(w))
   const t=find(names.get(w))
   if(m.has(t))return [m.get(t),w]
   m.set(t,w)
  }
  return null
 }
 let prior=-1,passes=0
 while(prior!==merges&&!collision()){
  passes++;prior=merges
  for(const [s,t,u,v] of rules)for(let i=0;i<M;i++)for(let j=0;j<M;j++){
   if(find(s+i)===find(t+j))unite(u+i,v+j)
   else if(find(u+i)===find(v+j))unite(s+i,t+j)
  }
 }
 return {rows:rows.size,names:n,rules:rules.length,passes,merges,collision:collision()}
}
const result=run(cert.equalities)
console.log(result)
// Synthetic positive control, separate from the witnessed equations.
assert(run([['CDcd','']]).collision!==null)
