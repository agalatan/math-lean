// Burnside-Mixed/Rel.mjs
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
const lines=new Set()
for(const r of rels){
 const t=[]
 for(const c of r)if(t.at(-1)===-c)t.pop();else t.push(c)
 while(t.length&&t.at(-1)===-t[0]){t.pop();t.shift()}
 if(t.length)lines.add(t.join(' '))
}
console.log('Loop count',lines.size,rels.length)
fs.writeFileSync('norms.txt',[...lines].join('\n')+'\n')
