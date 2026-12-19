// Burnside-Mixed/Fold.mjs
// Test equations imposed on a common subspace by folding labelled loops.
import {norm,alphabet,inv,weight} from './Index25.mjs'
import fs from 'node:fs'
import assert from 'node:assert/strict'
const seed=JSON.parse(fs.readFileSync('seed.json','utf8')),F=[0,1,2,3,4]
const words=[...alphabet,...[...alphabet].flatMap(a=>[...alphabet].filter(b=>b!==inv(a)).map(b=>a+b))]
if(process.argv.includes('--long'))for(let k=3;k<=4;k++){
 const level=words.filter(w=>w.length===k-1)
 for(const w of level)for(const c of alphabet)if(c!==inv(w.at(-1)))words.push(w+c)
}
const longSet=new Set()
const rels=[...seed.markers]
const inTree=new Set(seed.tree)
for(const w of words)for(const k of F)for(const i of F){
 let p=i;const r=[]
 for(const c of norm(w,k)){
  const j=alphabet.indexOf(c),q=(p+weight(c)+5)%5,e=j<5?5*p+j+1:-(5*q+j-4)
  if(!inTree.has(Math.abs(e)))r.push(e)
  p=q
 }
 assert.equal(p,i);rels.push(r);if(w.length>2)longSet.add(r)
}
for(let j=1;j<=30;j++)if(!inTree.has(j))rels.push(Array(5).fill(j))
const link=JSON.parse(fs.readFileSync('link.json','utf8')).equalities[0]
const flip=w=>!w?'':[...w].reverse().map(c=>inv(c)).join('')
const markers=s=>[...s].map(c=>{const i=alphabet.indexOf(c);return (i<5?1:-1)*(26+i%5)})
rels.push(markers(link[0]+flip(link[1])))
function red(w){
 if(w.length<=1)return w
 const s=[]
 for(const c of w){
  if(s.at(-1)===inv(c))s.pop()
  else if(s.at(-1)===c&&s.at(-2)===c){s.pop();s.pop();s.push(inv(c),inv(c))}
  else s.push(c)
 }
 return s.join('')
}
const parent=[],pot=[]
let edges=[]
function make(){const a=parent.length;parent.push(a);pot.push('');return a}
function edge(a,g,b,x=''){edges.push([a,g,b,x],[b,-g,a,flip(x)])}
make();edge(0,28,0,'c');edge(0,29,0,'d')
function loop(w,base=0){
 let a=base
 for(let j=w.length-1;j>=0;j--){
  const b=j?make():base
  edge(a,w[j],b);a=b
 }
}
const all=new Map(),short=new Map()
for(const w of rels)for(let i=0;i<w.length;i++){
 const u=w.slice(i).concat(w.slice(0,i))
 all.set(u.join(','),u);if(!longSet.has(w))short.set(u.join(','),u)
}
const offsets=[0]
for(let j=1;j<=30;j++)if(!inTree.has(j)&&j!==28&&j!==29)offsets.push(j,-j)
const r1=process.argv.includes('--one')
for(const w of all.values()){
 loop(w)
 if(r1&&short.has(w.join(',')))for(const e of offsets)if(e)loop([-e,...w,e])
}
function root(a){
 if(parent[a]!==a){
  const b=parent[a];parent[a]=root(b);if(pot[b])pot[a]=red(pot[b]+pot[a])
 }
 return parent[a]
}
function fold(){
 const map=new Map(),res=new Set()
 let changes=0
 for(const [a,g,b,x] of edges){
  const s=root(a),t=root(b),z=!x&&!pot[a]?pot[b]:red(pot[b]+x+flip(pot[a]))
  const key=s*64+g
  if(!map.has(key)){map.set(key,[t,z]);continue}
  const [u,h]=map.get(key),v=root(u),r=z===h?pot[u]:red(pot[u]+h+flip(z))
  // T_t = T_v r. A key whose source ceased to be a root cannot be reused.
  if(t===v){if(r)res.add(r);continue}
  if(t>v){parent[t]=v;pot[t]=r}else{parent[v]=t;pot[v]=flip(r)}
  changes++
 }
 return {changes,res,map}
}
const key=(a,g)=>64*a+g
function trivial(w){
 w=red(w)
 if(!w)return true
 if(!process.argv.includes('--long'))return false
 // Deletions use only cyclic rotations of (cd)^5 and its inverse.
 for(;;){
  const u=w.replace(/(cd){5}|(dc){5}|(CD){5}|(DC){5}/,'')
  if(u===w)return false
  w=red(u)
  if(!w)return true
 }
}
let out,passes=0,repairs=0
for(;;){
do{
 out=fold();passes++
}while(out.changes)
const bad=[]
for(const [k] of out.map){
 const a=Math.round(k/64)+0,g=k-64*a
 if(g<0)continue
 const w=[g,g,g,g,g],q=trace(a,w)
 if(q&&(q[0]!==a||!trivial(q[1])))bad.push([a,w])
}
if(bad.length===0)break
// Retain the checked transition table for the next round.
edges=[]
for(const [k,[b,z]] of out.map){
 const a=Math.round(k/64)+0
 edges.push([a,k-64*a,b,z])
}
out=null
for(const [a,w] of bad)loop(w,a)
repairs+=bad.length
assert(repairs<100000)
}
console.log({repairs,relations:rels.length,rotations:all.size,names:parent.length,passes,vertices:parent.filter((v,i)=>i===v).length,edges:out.map.size,rest:out.res.size})
console.log([...out.res].slice(0,20))
for(const w of out.res)assert(trivial(w),w)
const gens=Array.from({length:30},(_,i)=>1+i).filter(i=>!inTree.has(i))
function trace(a,w){
 let z=''
 for(let i=w.length-1;i>=0;i--){
  const e=out.map.get(key(a,w[i]))
  if(!e)return null
  a=e[0];z=red(e[1]+z)
 }
 return [a,z]
}
function verify(){
 for(const [k,[b,z]] of out.map){
  const a=Math.round(k/64)+0,g=k-64*a
  const back=out.map.get(key(b,-g));assert.equal(back[0],a);assert(trivial(back[1]+z))
 }
 assert.deepEqual(trace(0,[28]),[0,'c'])
 assert.deepEqual(trace(0,[29]),[0,'d'])
 let checked=0
 for(const offset of r1?[0,...gens,...gens.map(i=>-i)]:[0]){
  const a=offset?trace(0,[offset])[0]:0
  for(const w of (offset?short:all).values()){
   const q=trace(a,w);assert.equal(q[0],a);assert(trivial(q[1]),q[1])
   checked++
  }
 }
 console.log('Verified all inverse edges, both root actions and',checked,'loops')
}
verify()
let errors=0,steps=0
for(const [k] of out.map){
 const a=Math.round(k/64)+0,g=k-64*a
 if(g<0)continue
 const q=trace(a,[g,g,g,g,g])
 if(q){steps++;if(q[0]!==a||!trivial(q[1]))errors++}
}
console.log({errors,steps});assert.equal(errors,0)
// Look at arbitrary mixed two-letter powers with all ten transitions already
// present in the partial graph. This is diagnostic only. Do not complete one.
if(process.argv.includes('--scan')){
 const keys=new Map()
 for(const k of out.map.keys()){
  const a=Math.round(k/64)+0
  if(!keys.has(a))keys.set(a,[])
  keys.get(a).push(k-64*a)
 }
 let choices=0,complete=0,closed=0,nonzero=0
 const samples=new Set()
 for(const [a,ls] of keys)for(const g of ls)for(const h of keys.get(out.map.get(key(a,g))[0])){
  if(Math.abs(g)===Math.abs(h))continue
  choices++
  const q=trace(a,[h,g,h,g,h,g,h,g,h,g])
  if(!q)continue
  complete++
  if(q[0]!==a){console.log('unclosed',a,g,h,q);continue}
  closed++
  if(!q[1])continue
  nonzero++;samples.add(q[1])
 }
 console.log({choices,complete,closed,nonzero,distinct:samples.size})
 console.log([...samples].slice(0,20))
}
const idx=new Map()
for(const [k,[b,z]] of out.map){
 const a=Math.round(k/64)+0
 if(!idx.has(a))idx.set(a,idx.size)
 if(!idx.has(b))idx.set(b,idx.size)
}
assert.equal(idx.get(0),0)
let lines=[]
for(const [k,[b,z]] of out.map){
 const a=Math.round(k/64)+0,g=k-64*a
 if(g>0)lines.push([idx.get(a),g,idx.get(b),z||'-'].join(' '))
}
fs.writeFileSync('initial.txt',[idx.size+' '+lines.length,...lines].join('\n')+'\n')
