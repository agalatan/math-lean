// codex-8e3d, #72. Extra cyclic cutoffs in the projected Membership model.
// In the temporary directory created by width.py, use only checked inputs.
import assert from 'node:assert/strict'
import {ideals,target} from './Sift.mjs'
import {coords} from './Central.mjs'
const project=v=>v.slice(23,29).concat(v.slice(30))
assert(ideals.every(v=>project(v).every(x=>!x)))
const z=project(target)
assert.equal(z.join(''),'113021200')
const inverse=s=>[...s].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('')
const subtract=(a,b)=>a.map((x,i)=>(5+x-b[i])%5)
const dict=new Map(), seen=new Set()
function visit(s,k){
  if(s.length===k){
    for(const t of [s,inverse(s)])for(let i=0;i<t.length;i++)
      if(t[i].toLowerCase()==='x' && t.at(i-1).toLowerCase()==='y' &&
         t.slice(i)+t.slice(0,i)<s)return
    assert(!seen.has(s))
    seen.add(s)
    const v=project([...coords(s.repeat(5))].map(Number))
    if(v.some(Boolean)){
      dict.set(v.join(''),s)
      dict.set(v.map(x=>(5-x)%5).join(''),inverse(s))
    }
    return
  }
  for(const a of ['x','X','xx','XX'])for(const b of ['y','Y','yy','YY'])
    if(s.length+a.length+b.length<=k)visit(s+a+b,k)
}
function test(){
  if(dict.has(z.join('')))return [dict.get(z.join(''))]
  const vectors=[...dict.keys()].map(s=>[...s].map(Number))
  for(const v of vectors){
    const t=dict.get(subtract(z,v).join(''))
    if(t)return [dict.get(v.join('')),t]
  }
  for(const v of vectors){
    const r=subtract(z,v)
    for(const w of vectors){
      const t=dict.get(subtract(r,w).join(''))
      if(t)return [dict.get(v.join('')),dict.get(w.join('')),t]
    }
  }
  const pair=new Map()
  for(const v of vectors)for(const w of vectors){
    const u=v.map((x,i)=>(x+w[i])%5)
    const t=pair.get(subtract(z,u).join(''))
    const a=[dict.get(v.join('')),dict.get(w.join(''))]
    if(t)return [...t,...a]
    pair.set(u.join(''),a)
  }
  return []
}
for(let k=2;k<=10;k++){
  visit('',k)
  if(k<=5)assert.equal(dict.size,0)
  if(k<8)continue
  const ans=test()
  assert(ans.length && ans.reduce((r,s)=>subtract(r,project([...coords(s.repeat(5))].map(Number))),z).every(x=>!x))
  console.log(k,seen.size,dict.size,ans)
}
