// CheckSix.mjs
import assert from "node:assert/strict";
const base="X Y Xy XY XXy XXY Xyy XYY XXyy XXYY XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY".split(" ");
const counts=[1,3,2,-2,2,3,1,1,2,-1,-2,1,-2,-2,1,-2,0,0,-2,0,0,0,0,0,0,0,0,0,0,-2,0];
const T="YxyXYXyxYxyxYXyXYxyxYXyxYxyXYXyyxYYxyxYXyXYxyXYXyxYxyXYXyXYxyxYXyXXyxxYxyxxYxxyxYxyxYXXyxYxxyxYXXyxY";
const inv=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('');
const R=counts.map((e,i)=>(e<0?inv(base[i]):base[i]).repeat(5*Math.abs(e))).join('');
const pairs=[["y","X"],["x","Y"],["y","Xy"],["y","XY"],["y","XXy"],["y","XXY"]];
function expand(w){
 const a=Array(256).fill(0n);a[1]=1n;
 for(const c of w){
  const k=Number(c.toLowerCase()==='y');
  if(c===c.toLowerCase()){for(let j=127;j>=1;j--)a[2*j+k]+=a[j];}
  else {for(let j=1;j<=127;j++)a[2*j+k]-=a[j];}
 }
 a[1]=0n;
 assert(a.slice(2,4).every(x=>x===0n));
 assert(a.slice(4,64).every(x=>x%5n===0n));
 return a.map((x,j)=>Number((j<64?x/5n:x)%5n));
}
const Z=expand(inv(R)+T);
const A=pairs.map(([h,s])=>expand(h+s.repeat(5)+inv(h)+inv(s).repeat(5)));
const range=(a,b)=>Array.from({length:b-a},(_,i)=>i+a);
const six=[...range(4,8),...range(64,128)],seven=[...range(8,16),...range(128,256)];
const hits=[];
for(let n=0;n<5**6;n++){
 const c=A.map((_,i)=>Math.floor(n/5**i)%5);
 const residue=j=>(Z[j]-A.reduce((t,a,i)=>t+c[i]*a[j],0))%5;
 if(six.every(j=>!residue(j))){
  const k=seven.find(j=>residue(j));
  hits.push([c,k?.toString(2).slice(1).replaceAll("0","x").replaceAll("1","y"),(residue(k)+5)%5]);
 }
}
console.log(hits);assert.equal(hits.length,1);assert(hits[0][1]);
for(const word of ["yx","yxxxxx","yyxxxx","yyyxxx","yyyyxx","yyyyyx","xxy"]){
 const j=Number.parseInt("1"+word.replaceAll("x","0").replaceAll("y","1"),2);
 console.log(word,[...A,Z].map(a=>(a[j]+5)%5).join(" "));
}
