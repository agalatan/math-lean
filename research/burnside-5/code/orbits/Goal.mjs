// Burnside-Orbits/Goal.mjs
import {writeFileSync} from 'node:fs'
import {error} from './Lift20.mjs'
const add=(m,w,n)=>{let v=(m.get(w)??0)+n; if(v)m.set(w,v);else m.delete(w)}
function times(a,b){
 let r=new Map()
 for(let [w,i] of a)for(let [z,j] of b)add(r,w+z,i*j)
 return r
}
function plus(a,b,n=1){for(let [w,k] of b)add(a,w,k*n);return a}
const unit=new Map([['',1]])
const X=new Map([['x',1]]),T=new Map([['t',1]])
const br=(a,b)=>plus(times(a,b),times(b,a),-1)
const B=br(T,X)
function expand(m){
 let r=new Map()
 for(let [w,k] of m){
   let a=unit
   for(let c of w)a=times(a,c==='x'?X:B)
   plus(r,a,Number(k))
 }
 return r
}
const mod=k=>(k%5+5)%5
const seed=expand(error.filter(([w,k])=>k%5n!==0n).map(([w,k])=>[w,Number(k%5n)]))
writeFileSync('Goal.txt',[...seed].map(([w,k])=>w+' '+mod(k)).join('\n'))
