// CheckTen.mjs
import {writeFileSync,readFileSync} from "node:fs";
import assert from "node:assert/strict";
import {roots,target,seq} from "./loops.mjs";
const proof=JSON.parse(readFileSync("proof.json"));
const go=seq(4).map(()=>[]);
for(let q=0;q<125;q++){
 const a=q%5,b=Math.floor(q/5)%5,c=Math.floor(q/25);
 go[0][q]=(a+1)%5+5*b+25*((c+b)%5);
 go[1][q]=a+5*((b+1)%5)+25*c;
 go[2][go[0][q]]=q; go[3][go[1][q]]=q;
}
const pow=[1,3,9,5,4],all=[];
for(const {id,k,e,d} of proof){
 const a=[...e].map(Number),b=d.map(r=>[...r].map(x=>parseInt(x,11)));
 function value(q,w){
   const u=b.map(()=>0);let r=q,t=0;
   for(const c of w){
     const x="xyXY".indexOf(c),s=go[x][r],i=2*(x<2?r:s)+x%2;
     if(x>=2)t=(5+t-a[i])%5;
     for(let j=0;j<u.length;j++)u[j]+=pow[t]*b[j][i]*(x<2?1:-1);
     if(x<2)t=(t+a[i])%5;r=s;
   }
   assert.equal(q,r);assert.equal(t,0);
   return u.map(x=>(x%11+11)%11);
 }
 const rows=[...roots.map(s=>s.repeat(5)),target].map(w=>seq(125).map(q=>value(q,w)));
 for(const R of rows.slice(0,10))for(const u of R)assert(u.every(x=>x===0));
 all.push(rows);
}

function rank(rows){
 const pivots=[];
 for(const a of rows){
   const v=a.slice();
   for(let j=0;j<v.length;j++)if(v[j]){
     const x=v[j];
     if(pivots[j])for(let t=j;t<v.length;t++)v[t]=(v[t]+110-x*pivots[j][t])%11;
     else{const u=[0,1,6,4,3,9,2,8,7,5,10][x];pivots[j]=v.map(y=>u*y%11);break;}
   }
 }
 return pivots.filter(Boolean).length;
}
assert.equal(all.length,24);
const dead=seq(21).fill(false);
for(let h=0;h<24;h+=4)for(let k=0;k<4;k++){
 const w=proof[h+k];assert.equal(w.k,k+1);
 assert.equal(w.e.length,250);assert.match(w.e,/^[0-4]+$/);
 for(let j=0;j<250;j++)assert.equal(+w.e[j],(k+1)*proof[h].e[j]%5);
 const d=h<8?3:2;
 assert.equal(w.d.length,d);
 for(const u of w.d){assert.equal(u.length,250);assert.match(u,/^[0-9a]+$/);}
 const U=all[h+k];assert.equal(rank(U[31]),d);
 const extra=U.slice(10,31).map(rank);
 extra.forEach((v,j)=>{if(v<d)dead[j]=true;});
 console.log(w.id,w.k,"T rank",d,"extra ranks",extra.join(""));
}
assert(dead.every(Boolean));

const encode=v=>v.map(t=>t.toString(11)).join("");
const active=[];
for(let h=0;h<24;h+=4){
 const j=h===4?2:0, q=h===16?0:10;
 // The five starts q+25b are simultaneous. Both letters commute with +25.
 const A=[{r:q,t:seq(5).fill(0)}],seen=new Set([3125*q]);
 for(const {r,t} of A)for(let x=0;x<2;x++){
   const u=t.map((a,b)=>(a+Number(proof[h].e[2*((r+b*25)%125)+x]))%5);
   const s=go[x][r],c=u.reduce((a,b)=>a*5+b,s);
   if(!seen.has(c)){seen.add(c);A.push({r:s,t:u});}
 }
 assert.equal(A.length,3125);
 function path(i,{r,t}){
   const v=[];
   for(let b=0;b<5;b++)for(let k=1;k<=4;k++)
     v.push(all[h+k-1][i][(r+25*b)%125][j]*pow[k*t[b]%5]%11);
   return v;
 }
 const list=[],S=new Map();
 for(let i=10;i<31;i++){
   let visible=false;
   for(const a of A){
     const u=path(i,a);if(u.some(Boolean))visible=true;
     const v=u.map(x=>(11-x)%11);
     S.set(encode(u),u);S.set(encode(v),v);
   }
   if(visible)list.push(i+1);
 }
 active.push(list);
 const H=path(31,A[0]),B=[...S.values()];
 assert(S.has("0".repeat(20)));
 const rem=new Set(B.map(u=>encode(H.map((x,j)=>(x-u[j]+11)%11))));
 // Base 11 projection on the first 14 coordinates fits in an exact JS integer.
 const hints=new Set([...rem].map(x=>parseInt(x.slice(0,14),11)));
 for(let l=0;l<B.length;l++)for(let k=0;k<=l;k++){
   let z=0;for(let m=0;m<14;m++)z=z*11+(B[l][m]+B[k][m])%11;
   if(hints.has(z))assert(!rem.has(encode(B[l].map((x,j)=>(x+B[k][j])%11))));
 }
 console.log(proof[h].id,"states",A.length,"summands",S.size,"active",list.join(","));
}
const counts=[-2,1,-2,-2,1,-2,0,0,-2,0,0,0,0,0,0,0,0,0,0,-2,0];
const ok=seq(6).fill(0);
function rec(i,room,L){
 if(i===21){
   const j=active.findIndex(W=>L.filter(x=>W.includes(x)).length<4);
   assert(j>=0);ok[j]++;return;
 }
 const m=Math.abs(counts[i]);
 for(let k=m;k<=m+room;k++)for(let p=0;p<=k;p++){
   if((2*p-k-counts[i])%5===0)rec(i+1,room-(k-m),L.concat(Array(k).fill(i+11)));
 }
}
rec(0,5,[]);console.log("Profiles excluded through 19",ok);

// Prepare the common-displacement test. Inputs refer to all 125 possible displacements.
const cases=seq(125);
const shift=cases.map(p=>cases.map(r=>(p+r)%5+5*((Math.floor(p/5)+Math.floor(r/5))%5)+25*((Math.floor(p/25)+Math.floor(r/25)+Math.floor(p/5)*r)%5)));
for(const p of cases)for(const r of cases)for(let i=0;i<2;i++)assert.equal(shift[p][go[i][r]],go[i][shift[p][r]]);
const omitted=[[20,21,23],[15,17,18],[26,28],[29,31],[24,27],[25]];
const U=omitted.flat().sort((x,y)=>x-y);
assert.equal(new Set(U).size,13);
for(const h of [0,4,8,12,16,20]){
 const basis=h===4?2:0;
 const lab=(i,q,v)=>seq(4).map(j=>all[h+j][i][q][basis]*pow[(j+1)*v%5]%11);
 const active=U.filter(i=>!omitted[h/4].includes(i)).map(i=>i-1);
 assert.deepEqual(active,seq(31).filter(i=>all.slice(h,h+4).some(R=>R[i].some(v=>v[basis]))));
 const out=[active.length,active.map(i=>i+1).join(' ')];
 for(const z of [10,0,20,5,15,11,12,13,14]){
  const seen=new Set(),A=[{r:0,t:seq(5).fill(0)}];seen.add(0);
  for(const {r,t} of A)for(let x=0;x<2;x++){
    const u=t.map((a,b)=>(a+Number(proof[h].e[2*((shift[z][r]+25*b)%125)+x]))%5);
    const s=go[x][r],c=u.reduce((a,b)=>a*5+b,s);
    if(!seen.has(c)){seen.add(c);A.push({r:s,t:u});}
  }
  assert.equal(A.length,3125);
  const path=(i,r,u)=>seq(5).flatMap(t=>lab(i,(shift[z][r]+25*t)%125,u[t]));
  out.push(z,encode(path(31,0,seq(5).fill(0))));
  for(let i of active){
    const b=cases.map(()=>[]);
    for(let {r,t} of A)b[r].push(encode(path(i,r,t)));
    assert(b.every(v=>v.length===25));
    const a=b.map(v=>v.sort().join(' ')),w=[...new Set(a)];
    assert.equal(w.length,5);
    out.push(a.map(t=>w.indexOf(t)).join(' '),...w);
  }
 }
 writeFileSync('case'+h,out.join('\n')+'\n');
}

// The third coordinate of character 3790, with all four scalars.
const phases=[seq(125).fill(0)],order=[0];
for(const r of order)for(let x=0;x<2;x++){
 const s=go[x][r],v=cases.map(p=>(phases[r][p]+Number(proof[4].e[2*shift[p][r]+x]))%5);
 if(!phases[s]){phases[s]=v;order.push(s);}
 const d=v.map((t,j)=>(t+5-phases[s][j])%5);
 const a=d[25]-d[0],b=d[30]-d[5]-a;
 assert.equal(seq(5).reduce((u,k)=>u+d[5*k],0)%5,0);
 for(let y=0;y<5;y++)for(let c=0;c<5;c++)assert.equal((d[5*y+25*c]-d[5*y]-c*(a+y*b)+500)%5,0);
}
assert.equal(order.length,125);
const live=U.filter(i=>!omitted[1].includes(i));
const lines=[];
const disp=live.map(i=>{
 const seen=new Set(),a=[];
 for(const p of cases)if(!seen.has(p)){
   a.push(p);let r=p;
   for(let j=0;j<5;j++){
     assert(!seen.has(r));seen.add(r);
     for(const c of roots[i-1])r=go["xyXY".indexOf(c)][r];
   }
   assert.equal(r,p);
 }
 assert.equal(a.length,25);return a;
});
lines.push(live.join(" "));
for(let b=0;b<5;b++){
 const labp=(i,r,u,v)=>encode(seq(5).flatMap(c=>{
  const z=5*b+25*c;
  return seq(4).map(j=>all[4+j][i-1][shift[z][r]][2]*pow[(j+1)*(phases[r][z]+u+c*v)%5]%11);
 }));
 lines.push(labp(32,0,0,0));
 for(const [t,i] of live.entries())for(const r of disp[t])for(let u=0;u<5;u++)for(let v=0;v<5;v++)lines.push(labp(i,r,u,v));
}
writeFileSync("phaseinput",lines.join("\n")+"\n");
