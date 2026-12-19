// Audit22.mjs
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
const N=22,seq=n=>Array.from({length:n},(_,i)=>i);
const tab=seq(N+1).map(()=>seq(N+1).map(()=>[]));
for(const [[j,i],w] of JSON.parse(readFileSync("HWW.json","utf8")))
 if(j<=N)tab[j][i]=w.filter(k=>k<=N);
function append(v,i){
 v[i]=(v[i]+1)%5;
 let j=i+1;while(j<=N&&(!v[j]||!tab[j][i].length))j++;
 if(j>N)return;
 const t=v.slice();v.fill(0,j);
 for(;j<=N;j++)for(let r=0;r<t[j];r++){
   append(v,j);for(let z of tab[j][i])append(v,z);
 }
}
// In the class-eight quotient, the only nontrivial pairs on the tail are (7,6),(8,6),(8,7).
// A suffix right-translated by a syllable contributes its conjugate.
const letters=[1,4,2,3], table=[];
for(let g=1;g<=2;g++)for(let e of letters){
 const parts=[];
 for(let i of [1,6,9,12,15,18,21]){
   const rows=[];
   for(let h of seq(i===1?3125:i===21?25:125)){
     let v=new Uint8Array(N+1);
     for(let q=h,k=i;q;q=Math.floor(q/5),k++)v[k]=q%5;
     for(let j=0;j<e;j++)append(v,g);
     if(i!==1){assert.equal(v[g],e);v[g]=0;}
     rows.push(v);
   }
   parts.push(rows);
 }
 table.push(parts);
}
const three=(w,i)=>w[i]+5*w[i+1]+25*w[i+2];
function step(w,c,v){
 const t=table[c],a=t[0][three(w,1)+125*w[4]+625*w[5]],
    b=t[1][three(w,6)],d=t[2][three(w,9)],e=t[3][three(w,12)],f=t[4][three(w,15)],g=t[5][three(w,18)],h=t[6][w[21]+5*w[22]];
 for(let i=1;i<=5;i++)v[i]=a[i];
 for(let i=6;i<=N;i++)v[i]=(a[i]+b[i]+d[i]+e[i]+f[i]+g[i]+h[i])%5;
 v[19]=(v[19]+4*a[7]*b[6])%5; v[20]=(v[20]+4*a[8]*b[6])%5; v[21]=(v[21]+3*a[8]*b[6])%5; v[22]=(v[22]+2*a[8]*b[7])%5;
}
const check22=w=>{
 let a=new Uint8Array(N+1),b=a.slice();
 for(let c of w){step(a,'aA--bB'.indexOf(c),b);[a,b]=[b,a];}
 return !a.some(Boolean);
}
const inv=w=>[...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join("");
function flip(w,i){return [...w].map(c=>String.fromCharCode((c.charCodeAt(0)^(i&(c.toLowerCase()==='a'?1:2)?32:0))^(i&4?3:0))).join("")}
function canonical(w){
 if(!w)return "";
 if(!/a/i.test(w)||!/b/i.test(w))return "a".repeat(w.length);
 let best="~";
 for(let u of [w,inv(w)])for(let k=0;k<u.length;k++){
   if(k&&u[k].toLowerCase()===u[k-1].toLowerCase())continue;
   let t=u.slice(k)+u.slice(0,k), f=t[0].toLowerCase()==="b"?4:0;
   if(t.match(/a/i)[0]==="A")f|=1;
   if(t.match(/b/i)[0]==="B")f|=2;
   let s=flip(t,f);if(s<best)best=s;
 }
 return best;
}
function red(w){
 let s="";
 for(let c of w){
   if(s.endsWith(inv(c)))s=s.slice(0,-1);
   else if(s.endsWith(c+c))s=s.slice(0,-2)+inv(c+c);
   else s+=c;
 }
 return s;
}
function cyclic(w){
 let s=red(w);
 while(s.length>2&&s[0].toLowerCase()===s.at(-1).toLowerCase()){
   let i=s[0]===s[1]?2:1;
   s=red(s.slice(i)+s.slice(0,i));
 }
 return s;
}
function collector(n){
 const T=seq(n+1).map(()=>seq(n+1).map(()=>[]));
 for(const [[j,i],w] of JSON.parse(readFileSync("HWW.json","utf8")))
    if(j<=n)T[j][i]=w.filter(k=>k<=n);
 function insert(v,i){
   v[i]=(v[i]+1)%5;
   let j=i+1;while(j<=n&&(!v[j]||!T[j][i].length))j++;
   if(j>n)return;
   const t=v.slice();v.fill(0,j);
   for(;j<=n;j++)for(let r=0;r<t[j];r++){
     insert(v,j);for(let z of T[j][i])insert(v,z);
   }
 }
 return s=>{
   const v=Array(n+1).fill(0);
   for(let c of s)for(let k=c===c.toUpperCase()?4:1;k;k--)
      insert(v,c.toLowerCase()==="a"?1:2);
   return !v.some(Boolean);
 };
}
const collectors=[22,28,31,34].map(collector);
function cut(w){
 let n=w.length, y=w+w;
 for(let k=1;5*k<2*n;k++){
   let c=0,p=Math.floor(3*k/2)+1;
   for(let j=0;j<n+p-1;j++){
      if(y[j]===y[j+k]){if(++c>=p)return true;}
      else c=0;
   }
 }
 return false;
}

let d=1;
function rand(){d=(Math.imul(d,1664525)+1013904223)>>>0;return d}
for(let n=0;n<2000;n++){
 const a=Uint8Array.from({length:23},()=>rand()%5);a[0]=0;
 const v=a.slice(),c=rand()%8;
 step(a,c,v);
 for(let i=0;i<letters[c%4];i++)append(a,c<4?1:2);
 assert.deepEqual(a,v);
}
console.log("2000 arbitrary normal forms, class eight agree");
for(let s of readFileSync(process.argv[2]||"raw","utf8").trim().split("\n")){
 if(!cut(s))continue;
 const n=s.length,u=s+s;
 let yes=false;
 for(let k=1;5*k<2*n&&!yes;k++){
   let l=Math.floor(2.5*k)+1
   for(let j=0;j<n&&!yes;j++)yes=u.slice(j,j+l)===u.slice(j,j+k).repeat(5).slice(0,l)
 }
 assert(yes);
}
console.log("all raw cuts sound");
