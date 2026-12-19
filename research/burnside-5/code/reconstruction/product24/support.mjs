// product24/support.mjs
import fs from 'node:fs'
const n=13,N=2<<n,L=2<<(n-4)
const mod=a=>(a%5+5)%5,least=a=>mod(a+2)-2
const one=Array(L).fill(0);one[1]=1
const unit=Array(N).fill(0);unit[1]=1
const l=Array.from({length:N},(_,i)=>31-Math.clz32(i))
function mul(a,b,n=a.length) {
 const o=Array(n).fill(0)
 for(let i=1;i<Math.min(n,a.length);i++)if(a[i]){
  for(let j=1;j<Math.min(n>>l[i],b.length);j++)if(b[j])
   o[((i-1)<<l[j])+j]+=a[i]*b[j]
 }
 for(let i=0;i<n;i++)o[i]=mod(o[i])
 return o
}
const x=one.slice(),y=one.slice();x[2]=y[3]=1
const inv=a=>{
 const v=a.map((u,i)=>i?i===1?0:mod(-u):0)
 let r=one.slice()
 for(let j=0;j<l[a.length-1];j++){r=mul(r,v,a.length);r[1]=1}
 return r
}
const gen={x,y,X:inv(x),Y:inv(y)}
const word=w=>[...w].reduce((a,c)=>mul(a,gen[c]),one)
const power=(a,k)=>{
 if(k<0)return power(inv(a),-k)
 let r=one
 while(k){if(k%2)r=mul(r,a);k=k>>1;if(k)a=mul(a,a)}
 return r
}
const ly=w=>[...w].every((_,i)=>!i||w<w.slice(i))
const labels=n=>Array.from({length:2**n},(_,i)=>i.toString(2).padStart(n,'0').replaceAll("0","x").replaceAll("1","y")).filter(ly)
const memo=new Map()
function Lyndon(w){
 if(w.length===1)return gen[w]
 if(memo.has(w))return memo.get(w)
 let i=1;while(!ly(w.slice(i)))i++
 const a=Lyndon(w.slice(0,i)),b=Lyndon(w.slice(i))
 let c=mul(inv(mul(b,a)),mul(a,b))
 memo.set(w,c);return c
}
const idx=w=>parseInt('1'+w.replaceAll('x','0').replaceAll('y','1'),2)
const Z="YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx"
const whole={x:unit.slice(),y:unit.slice()};whole.x[2]=whole.y[3]=1;whole.X=inv(whole.x);whole.Y=inv(whole.y)
const residue=[...Z].reduce((a,c)=>mul(a,whole[c]),unit)
const words=Array.from({length:n-4},(_,i)=>i+5).flatMap(labels)
const Ix=words.map(idx)
const project=a=>Uint8Array.from(Ix,i=>a[i])
const target=project(residue)
const root=r=>r.reduce((u,[w,k])=>mul(u,power(Lyndon(w),k)),one)
function fifth(u){
 let v=u.slice();v[1]=0
 let q=v
 for(let j=1;j<=4;j++)q=mul(q,v,L<<j)
 return q
}
const logarithm=p=>project(mul(p,p).map((w,i)=>mod(p[i]+2*w)))
const log=u=>logarithm(fifth(u))
const plus=(a,b,t)=>a.map((v,i)=>mod(v+t*b[i]))
const rep=(v,k)=>Array.from({length:Math.abs(k)},()=>k>0?v:v.slice().reverse().map(([w,t])=>[w,-t])).flat()
class Echelon{
 constructor(){this.piv=[];this.rank=0}
 reduce(u,z=new Map()){
  u=u.slice()
  for(let j=0;j<u.length;j++)if(u[j]&&this.piv[j]){
   const t=5-u[j],s=this.piv[j]
   for(let i=j;i<u.length;i++)u[i]=(u[i]+t*s.u[i])%5
   if(z)for(const [a,b] of s.z)z.set(a,mod((z.get(a)||0)+t*b))
  }
  return u
 }
 insert(w,u){
  const z=new Map([[w,1]])
  u=this.reduce(u,z)
  const j=u.findIndex(Boolean)
  if(j>=0){
   const t=[0,1,3,2,4][u[j]]
   this.piv[j]={u:u.map(a=>a*t%5),z:[...z].map(([a,b])=>[a,b*t%5]).filter(([a,b])=>b)}
   this.rank++
  }
 }
 solve(y=target){
  const z=new Map();const a=this.reduce(y,z)
  const e=a.findIndex(Boolean)
  const terms=[...z].map(([a,b])=>[a,least(-b)]).filter(([a,b])=>b)
  return {e,w:words[e],terms,rank:this.rank}
 }
 clone(){
  const o=new Echelon();o.piv=this.piv.slice();o.rank=this.rank;return o
 }
}
const pitch=[2,3,4,5,6,7,8].flatMap(labels)
const basis=pitch.map(w=>[w,Lyndon(w)])
const slopes=['x','y','xy','xY','xyy','xYY']
const fromWord=s=>[...s].map(c=>[c.toLowerCase(),c===c.toLowerCase()?1:-1])
export {mod,least,one,unit,x,y,word,power,ly,labels,Lyndon,idx,Z,residue,words,Ix,project,target,root,fifth,logarithm,log,plus,rep,Echelon,pitch,basis,slopes,fromWord,mul}
