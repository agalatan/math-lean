// codex-2f29, two-sided span using the run ordering from left-norms.mjs
import assert from "node:assert/strict"
const L=+process.argv[2]||7, miss=process.argv[3]||"1122", extra=+process.argv[4]||0;
const W=[""], R=[0], ix=new Map([["",0]]);
for(let i=0;i<W.length;i++)for(let a of "ab"){
 const t=W[i]+a,r=R[i]+(W[i].at(-1)!==a)
 if(r<=L&&!t.endsWith(a.repeat(4))){ix.set(t,W.length);W.push(t);R.push(r)}
}
const ord=W.map((_,i)=>i).sort((a,b)=>R[a]-R[b]||a-b)
const n=W.length
const words=ord.map(i=>W[i]),lev=ord.map(i=>R[i])
words.forEach((v,i)=>ix.set(v,i))
const go=[0,1,2,3].map(j=>Int32Array.from(words,w=>{
 const a="ab"[j%2], t=j<2?a+w:w+a;
 return /aaaa|bbbb/.test(t)?-1:(ix.get(t)??-2)
}))
const row=Array(n), q=[], buf=new Int32Array(n)
let entries=0
function insert(hi){
 for(let i=hi;i>=0;--i){
  const t=buf[i]%5;buf[i]=0
  if(!t)continue
  const p=row[i]
  if(p){for(let j=0;j<p.length;j+=2)buf[p[j]]+=(5-t)*p[j+1];continue}
  const out=[],c=[0,1,3,2,4][t]
  for(let j=0;j<i;j++){
   let f=buf[j]*c%5
   if(f)out.push(j,f)
   buf[j]=0
  }
  row[i]=Int32Array.from(out);entries+=out.length/2;q.push(i);return
 }
}
function close(bound){
 let nq=0
 for(const i of q){
   let wait=false
   for(const g of go){
     const u=row[i];let hi=g[i]
     if(hi===-2||lev[hi]>bound){wait=true;continue}
     let ok=true
     for(let j=0;j<u.length;j+=2)if(g[u[j]]===-2||lev[g[u[j]]]>bound){ok=false;break}
     if(!ok){wait=true;continue}
     if(hi>=0)buf[hi]=1
     for(let j=0;j<u.length;j+=2){
        let t=g[u[j]];if(t<0)continue;buf[t]+=u[j+1];if(t>hi)hi=t
     }
     insert(hi)
   }
   if(wait)q[nq++]=i
 }
 q.length=nq
 let gaps=Array(L+1).fill(0)
 for(let i=0;i<n;++i)if(!row[i])gaps[lev[i]]++
 console.log(miss,bound,gaps.join(' '),entries)
 if(gaps.includes(0))process.exit(0)
}
function term(h,factor){
 let p=new Map([[0,1]])
 for(const a of h){const u=new Map(p),g=go[a==='a'?2:3]
  for(const [i,t] of p){
   const b=g[i];assert(b!==-2)
   if(b>=0)u.set(b,((u.get(b)||0)+t)%5)
  }p=u
 }
 for(const [i,t] of p) buf[i]+=t*factor
}
for(let i=1;i<=4;i++)for(let j=1;j<=4;j++){
 let skip=miss.match(/../g)?.some(t=>(i==t[0]&&j==t[1])||(5-i==t[0]&&5-j==t[1]))
 const h='a'.repeat(i)+'b'.repeat(j), z='b'.repeat(5-j)+'a'.repeat(5-i)
 if(!skip){for(const w of ["",h,z,h+h,z+z])term(w,1)}
 else if(extra){
   term(h.repeat(3),1);term(z.repeat(2),4)
 }
 insert(n-1)
}
for(let b=extra?6:4;b<=L;b++) close(b)
