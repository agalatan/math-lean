// Burnside-Membership/LengthSix.mjs
import assert from "node:assert/strict"
import {coord,vs,sift,ideals,target,zero,lead,plus,pairing} from './Sift.mjs'
import {inv,reduce,conj,B,x,y,p,q,b,c,d,w,T,rhs,val} from './target.mjs'
import {roots,coords} from './Central.mjs'
const t=Date.now()
function normal(a,rows){for(const b of rows){let i=lead(b);if(a[i])a=plus(a,b,-a[i])}return a}
function insert(a,rows){
 a=normal(a,rows);if(lead(a)===-1)return false
 const k=[0,1,3,2,4][a[lead(a)]];rows.push(a.map(v=>v*k%5));rows.sort((a,b)=>lead(a)-lead(b));return true
}
function dict(k,letter,both=false){
 const seen=new Set()
 let a=letter,t=letter==='x'?'y':'x'
 function r(u,z){
  if(u){
    let h=u,l=h;for(let i=0;i<2;i++){
      for(let j=0;j<h.length;j++)l=[l,h.slice(j)+h.slice(0,j)].sort()[0]
      h=inv(h)
    }
    seen.add(l)
  }
  for(const s of [a,inv(a),a+a,inv(a+a)])for(const v of [t,inv(t),t+t,inv(t+t)]){
   let m=s.length+(both?v.length:0)
   if(z>=m)r(u+s+v,z-m)
  }
 }
 r('',k);return seen
}
const memo=new Map()
function image(w){if(!memo.has(w))memo.set(w,[...coords(w.repeat(5))].map(Number));return memo.get(w)}
function calc(L){
 const v=ideals.map(a=>[...a]);insert(image('x'),v);insert(image('y'),v)
 for(const w of L)insert(image(w),v)
 console.log('dict',L.size,v.length,normal(target,v).join(''),Date.now()-t)
}
const rows=ideals.map(u=>u.slice())
for(const e of roots.slice(0,23))insert(image(e),rows)
const short=dict(5,'x',true)
for(const e of short)insert(image(e),rows)
const a=normal(target,rows)
const piv=new Set(rows.map(r=>lead(r)))
const proj=v=>normal(v,rows).filter((_,j)=>!piv.has(j))
const z=proj(a)
assert.equal(z.join(""),"113021200");assert.deepEqual([...piv],[...Array.from({length:23},(_,i)=>i),29]);for(const r of rows)assert(!r.some((c,i)=>!piv.has(i)&&c))
console.log('piv',Array.from(piv).map(x=>x+1),'target',z)
const best=new Map()
function en(s,B){
 let v=proj(image(s));if(!v.some(Boolean))return
 for(const sign of [1,4]){let w=v.map(i=>sign*i%5)
 if(!B.has(w.join('')))B.set(w.join(''),[w,[sign===1?s:inv(s)]])}
}
const classes=new Map()
for(const w of dict(6,'x',true)){
 if(short.has(w))continue
 const u=proj(image(w)),i=lead(u)
 if(i<0)continue
 const v=u[i]>2?u.map(t=>(5-t)%5):u
 if(!classes.has(v.join('')))classes.set(v.join(''),[])
 classes.get(v.join('')).push(u[i]>2?inv(w):w)
}
console.log(classes)
const columns=[...classes.keys()].map(s=>[...s].map(Number))
const pivots=[]
for(const u of columns)insert(u,pivots)
console.log('rank',pivots.length)
let W=100,K=100,n=0,all=[],sups=[]
function dfs(i,left,s,w,k){
 if(i===columns.length){
   if(!left.some(Boolean)){
    n++
    if(w<W){W=w;all=[]}
    if(w===W)all.push(s)
    if(k<K){K=k;sups=[]}
    if(k===K)sups.push(s)
   }return
 }
 const next=columns[i]
 const j=lead(next)
 for(let t=0;t<5;t++){
   const h=plus(left,next,-t)
   if(!normal(h,later[i]).some(Boolean))dfs(i+1,h,s+t,w+Math.min(t,5-t),k+(t!==0))
 }
}
const later=columns.map((c,i)=>{const a=[];for(const u of columns.slice(i+1))insert(u,a);return a})
dfs(0,z,'',0,0)
console.log({n,W,K,a:all.length,b:sups.length},all.slice(0,20),sups.slice(0,6))
assert.deepEqual([n,W,K,all.length,sups.length],[125,8,6,2,6])
assert.deepEqual(all,['00102044111','00111404024'])
