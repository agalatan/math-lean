// Short.mjs
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
const N=14,seq=n=>Array.from({length:n},(_,i)=>i);
const tab=seq(N+1).map(()=>seq(N+1).map(()=>[]));
for(const [[j,i],w] of JSON.parse(readFileSync("HWW.json","utf8")))
 if(j<=N)tab[j][i]=w.filter(k=>k<=N);
for(let j=6;j<=N;j++)for(let i=6;i<j;i++)assert.equal(tab[j][i].length,0);
function append(v,i){
 v[i]=(v[i]+1)%5;
 let j=i+1;while(j<=N&&(!v[j]||!tab[j][i].length))j++;
 if(j>N)return;
 const t=v.slice();v.fill(0,j);
 for(;j<=N;j++)for(let r=0;r<t[j];r++){
   append(v,j);for(let z of tab[j][i])append(v,z);
 }
}
// In the class-six quotient, positions 6 through 14 commute pairwise.
// A suffix right-translated by a syllable contributes its conjugate.
const letters=[1,4,2,3], table=[];
for(let g=1;g<=2;g++)for(let e of letters){
 const parts=[];
 for(let i of [1,6,9,12]){
   const rows=[];
   for(let h of seq(i===1?3125:125)){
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
    b=t[1][three(w,6)],d=t[2][three(w,9)],e=t[3][three(w,12)];
 for(let i=1;i<=5;i++)v[i]=a[i];
 for(let i=6;i<=N;i++)v[i]=(a[i]+b[i]+d[i]+e[i])%5;
}
const inv=w=>[...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join("");
function flip(w,i){return [...w].map(c=>String.fromCharCode((c.charCodeAt(0)^(i&(c.toLowerCase()==='a'?1:2)?32:0))^(i&4?3:0))).join("")}
function canonical(w){
 let best="~";
 for(let u of [w,inv(w)])for(let k=0;k<u.length;k++){
   if(k&&u[k].toLowerCase()===u[k-1].toLowerCase())continue;
   let t=u.slice(k)+u.slice(0,k), f=t[0].toLowerCase()==="b"?4:0;
   if(t.includes('a')&&(!t.includes('A')||t.indexOf("a")<t.indexOf("A"))){}else f|=1;
   if(t.includes('b')&&(!t.includes('B')||t.indexOf("b")<t.indexOf("B"))){}else f|=2;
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
function shrink(w){
 if(!w)return 0;
 for(let i=0;i<w.length;i++){
    let t=w.slice(i)+w.slice(0,i);
    for(let k=1;5*k<=2*t.length;k++){
       const p=t.slice(0,k).repeat(5);
       let j=k;
       while(j<p.length&&j<t.length&&t[j]===p[j])j++;
       if(j*2<=5*k)continue;
       let n=shrink(cyclic(inv(p.slice(j))+t.slice(j)));
       if(n!==Infinity)return n+1;
    }
 }
 return Infinity;
}
function decode(code,last){
 let s="";
 while(code>1){
   let i=code%4;code=Math.floor(code/4);
   let c="aAbB"[2*last+i%2];
   s=c.repeat(1+(i>>1))+s;last=1-last;
 }
 return s;
}
const limit=+(process.argv[2]||24), R=Math.floor((limit+2)/2);
const count=[1,1];
for(let r=1;r<=R;r++)count[r]=1+2*count[r-1]+(r>=2?2*count[r-2]:0);
const key=new Float64Array(count[R]),link=new Uint32Array(count[R]),code=new Uint32Array(count[R]),
  phase=new Uint8Array(count[R]),head=new Uint32Array(2**Math.ceil(Math.log2(count[R])));
const store=seq(20).map(()=>new Uint8Array(N+1)),classes=new Map(),matches=new Map();
let totals=[0,0];
function search(depth,g,u,d,start){
 const w=store[depth];
 if(depth){
    const id=++totals[start];
    let x=0;for(let i=1;i<=N;i++)x=5*x+w[i];
    const h=(x>>>0)%head.length;
    if(!start){
      link[id]=head[h];head[h]=id;key[id]=x;code[id]=u;phase[id]=2*d+g;
    }else{
      for(let j=head[h];j;j=link[j]){
        if(x!==key[j]||phase[j]%2===g)continue;
        const cost=2*R-d-(phase[j]>>1);if(cost>limit)continue;
        const s=decode(code[j],g)+inv(decode(u,1-g)),t=canonical(s);
        let len=s.length;
        assert.equal(len,cost);
        matches.set(cost,1+(matches.get(cost)||0));
        classes.set(t,cost);
      }
    }
 }
 for(let r=0;r<4;r++){
    let e=d-1-(r>>1);if(e<0)continue;
    step(w,4*g+r,store[depth+1]);search(depth+1,1-g,4*u+r,e,start);
 }
}
for(let g=0;g<2;g++)search(0,g,1,R,g);
console.log("halfwords",totals,"matches",Array.from(matches.values()).reduce((a,b)=>a+b,0),"classes",classes.size);
const hist={};
for(const [w,n] of classes){
 let k=shrink(w);
 hist[n]??={};hist[n][k]=(hist[n][k]??0)+1;
 if(k===Infinity)console.log(n,w);
}
console.log(hist);
if(limit===24){
 assert.deepEqual(totals,[587732,587732]);assert.equal(classes.size,32);
 assert.deepEqual([...classes].filter(([s])=>shrink(s)===Infinity).map(([s])=>s).sort(),
  ["aabABabABBAABBAbaBAbaabb","abABAbABAbaBAbaBabaBabAB"]);
 const v="aBAbbAAbbABabABaaBBaaBAb";
 assert.equal(canonical(v),"aabABabABBAABBAbaBAbaabb");
 const f={a:"b",A:"B",b:"bA",B:"aB"};
 assert.equal(canonical(cyclic([...v].map(c=>f[c]).join(""))),"abABAbABAbaBAbaBabaBabAB");
}
