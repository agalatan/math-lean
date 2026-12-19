// loops.mjs
import assert from "node:assert/strict";
export const roots="X Y Xy XY XXy XXY Xyy XYY XXyy XXYY XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY".split(" ");
export const target="YxyXYXyxYxyxYXyXYxyxYXyxYxyXYXyyxYYxyxYXyXYxyXYXyxYxyXYXyXYxyxYXyXXyxxYxyxxYxxyxYxyxYXXyxYxxyxYXXyxY";
export const seq=n=>Array.from({length:n},(_,i)=>i);
export const mod=x=>((x%5)+5)%5;
export const inv=[0,1,3,2,4];
const loc=(a,b)=>mod(a)+5*mod(b);
export const trans=(v,w)=>loc(v%5+w%5,Math.floor(v/5)+Math.floor(w/5));
export const tree=(v,k)=>k===0? v<4 : v<20;
export const chord=seq(50).filter(i=>!tree(i>>1,i%2));
export const step=(v,k,s)=>loc(v%5+(!k?s:0),Math.floor(v/5)+(k?s:0));
export function read(w,v=0,all=false){
 const l=[],z=v;
 for(const c of w){
  const k="yY".includes(c)?1:0,s="xy".includes(c)?1:-1;
  if(s<0)v=step(v,k,-1);
  const a=2*v+k,j=all?a:chord.indexOf(a);
  if(j>=0)l.push(s*(j+1));
  if(s>0)v=step(v,k,1);
 }
 assert.equal(v,z);
 return l;
}
export const loops=roots.flatMap(w=>seq(25).map(v=>read(w.repeat(5),v)));
export const arc=v=>"x".repeat(v%5)+"y".repeat(Math.floor(v/5));
export const inverse=w=>[...w].reverse().map(c=>c.toUpperCase()===c?c.toLowerCase():c.toUpperCase()).join("");
export const cw=chord.map(a=>arc(a>>1)+"xy"[a%2]+inverse(arc(step(a>>1,a%2,1))));
export function count(w,n=26){
 const v=seq(n).fill(0);
 for(let e of w)v[Math.abs(e)-1]+=Math.sign(e);
 return v;
}
export const rowVec=loops.map(w=>count(w));
export function kernel(M,n){
 const R=Array(n);
 for(const u of M){
  let a=u.map(mod);
  for(let i=0;i<n;i++)if(a[i]){
   if(R[i])a=a.map((t,j)=>mod(t-a[i]*R[i][j]));
   else {R[i]=a.map(t=>mod(inv[a[i]]*t));break;}
  }
 }
 return seq(n).filter(i=>!R[i]).map(j=>{
  let v=seq(n).fill(0);v[j]=1;
  for(let i=n-1;i>=0;i--)if(R[i])v[i]=mod(-R[i].reduce((s,t,k)=>s+t*v[k],0));
  return v;
 });
}
export const powers=kernel(rowVec,26);
export const evalRow=(w,phi)=>mod(w.reduce((s,e)=>s+Math.sign(e)*phi[Math.abs(e)-1],0));
export const translate=seq(25).map(v=>cw.map(x=>read(x,v)));
export function orbits(){
 const seen=new Set(), reps=[];
 const reduce=(phi,m)=>phi.map(t=>mod(t*m));
 for(let k=1;k<5**powers.length;k++){
  const phi=seq(26).map(i=>mod(powers.reduce((s,p,j)=>s+Math.floor(k/5**j)%5*p[i],0)));
  if(seen.has(phi.join("")))continue;
  const old=seen.size;
  for(const z of translate){
   const b=z.map(w=>evalRow(w,phi));
   for(let m=1;m<5;m++)seen.add(reduce(b,m).join(""));
  }
  reps.push({phi,size:seen.size-old});
 }
 assert.equal(seen.size,5**powers.length-1);
 return reps;
}
