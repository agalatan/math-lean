// Burnside-Membership/Sparse.mjs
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
function lower(B){
 const f=new Map(B);
 for(let k=1;k<=4;k++){
   let l=Infinity,ans
   for(const [w,u] of f.values()){
     if(!w.some((s,i)=>s!==z[i]))return u
     const h=f.get(plus(z,w,-1).join(''))
     if(h&&u.length+h[1].length<l){l=u.length+h[1].length;ans=[...u,...h[1]]}
   }
   if(ans)return ans
   console.log(k,f.size)
   if(f.size>100000||k===4)break
   const add=new Map()
   for(const [w,u] of f.values())if(u.length===k)for(const [v,s] of B.values()){
     let y=plus(w,v),r=y.join('')
     if(!f.has(r))add.set(r,[y,[...u,...s]])
   }
   for(const [j,g] of add)f.set(j,g)
 }
}
for(const k of [6,7,8]){
 const D=dict(k,'x',true)
 for(const s of D)if(!short.has(s))en(s,best)
 const ans=lower(best);console.log(k,D.size,best.size,ans)
 assert.deepEqual([D.size,best.size,ans.length],[[67,22,8],[147,74,5],[347,212,4]][k-6]);assert.deepEqual(ans.reduce((a,s)=>plus(a,proj(image(s))),Array(9).fill(0)),z)
}
