// CheckThin.mjs
// Each pair [s,[[key,n],...]] is the fifth power of h*s*h^-1,
// where h is the ordered product of bracket(key)^n, brackets left-normed.
// Run node CheckThin.mjs thin12.json 12
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
const base="X Y Xy XY XXy XXY Xyy XYY XXyy XXYY XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY".split(" ");
const target="YxyXYXyxYxyxYXyXYxyxYXyxYxyXYXyyxYYxyxYXyXYxyXYXyxYxyXYXyXYxyxYXyXXyxxYxyxxYxxyxYxyxYXXyxYxxyxYXXyxY";
const counts=[1,3,2,-2,2,3,1,1,2,-1,-2,1,-2,-2,1,-2,0,0,-2,0,0,0,0,0,0,0,0,0,0,-2,0];
const file=process.argv[2]??"thin12.json",depth=Number(process.argv[3]??12);
assert(Number.isSafeInteger(depth)&&depth>=1&&depth<=14);
const factors=JSON.parse(readFileSync(file,"utf8"));
function one(){return Array.from({length:depth+1},(_,i)=>i?Array(2**i).fill(0n):[1n]);}
function mul(a,b){
  const z=one();
  const live=b.map(v=>v.some(Boolean));
  for(let i=1;i<=depth;i++){
    for(let k=0;k<z[i].length;k++)z[i][k]=a[i][k]+b[i][k];
  }
  for(let i=1;i<depth;i++)for(let j=1;j<=depth-i;j++)if(live[j]){
    const x=a[i],y=b[j],v=z[i+j];
    for(let p=0;p<x.length;p++)if(x[p])for(let q=0;q<y.length;q++)if(y[q])v[(p<<j)+q]+=x[p]*y[q];
  }
  return z;
}
function pow(a,n){
 let r=one();while(n>0n){if(n%2n)r=mul(r,a);n/=2n;if(n)a=mul(a,a);}
 return r;
}
function fastPow(a,k,n){
 if(k*2<=depth)return pow(a,n);
 const r=one();
 for(let j=k;j<=depth;j++)for(let i=0;i<r[j].length;i++)r[j][i]=n*a[j][i];
 return r;
}
function inv(w){return [...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join("");}
const gen={};
for(const i of [0,1]){
 const g=one(),h=one();g[1][i]=1n;
 for(let j=1;j<=depth;j++)h[j][i*(2**j-1)]=j%2?-1n:1n;
 gen["xy"[i]]=g;gen["XY"[i]]=h;assert.deepEqual(mul(g,h),one());
}
function evalWord(w){
 const a=one();
 for(const c of w){
  const k="yY".includes(c)?1:0;
  if(c===c.toLowerCase()){
   for(let j=depth;j>=1;j--)for(let i=0;i<a[j-1].length;i++)a[j][2*i+k]+=a[j-1][i];
  }else{
   for(let j=1;j<=depth;j++)for(let i=0;i<a[j-1].length;i++)a[j][2*i+k]-=a[j-1][i];
  }
 }
 return a;
}
const cache=new Map();
function bracket(k){
 assert(/^[xy]+$/.test(k));if(cache.has(k))return cache.get(k);
 if(k.length===1)return [gen[k],gen[inv(k)]];
 const [a,b]=bracket(k.slice(0,-1)),[c,d]=bracket(k.slice(-1));
 const x=mul(mul(b,d),mul(a,c)),y=mul(mul(d,b),mul(c,a));
 if(k.length<=9)cache.set(k,[x,y]);return [x,y];
}
let product=one(),vector=base.map(()=>0);
assert(factors.length>0);
for(const [w,h] of factors){
 if(base.includes(w))vector[base.indexOf(w)]++;
 else{assert(base.includes(inv(w)));vector[base.indexOf(inv(w))]--;}
 if(h.every(([key,n])=>key.length===1&&Math.abs(Number(n))===1)){
   const t=h.map(([key,n])=>BigInt(n)<0n?inv(key):key).join("");
   product=mul(product,evalWord(t+w.repeat(5)+inv(t)));
   continue;
 }
 let r=evalWord(w.repeat(5)),p=one(),q=one();
 for(const [key,n] of h){
   if(typeof n==="number")assert(Number.isSafeInteger(n));
   const [f,g]=bracket(key),e=BigInt(n);
   p=mul(p,fastPow(e<0n?g:f,key.length,e<0n?-e:e));
   q=mul(fastPow(e<0n?f:g,key.length,e<0n?-e:e),q);
 }
 r=mul(mul(p,r),q);
 product=mul(product,r);
}
assert.deepEqual(vector,counts);
const z=evalWord(target);
for(let d=0;d<=depth;d++){
 const i=z[d].findIndex((a,k)=>a!==product[d][k]);
 assert.equal(i,-1,"degree "+d+" index "+i+" mismatch "+(i<0?"":z[d][i]-product[d][i]));
 console.log("degree",d,"matches",z[d].length,"coefficients");
}
console.log("Verified",file,"with",factors.length,"fifth powers and",2**(depth+1)-1,"integral Magnus coefficients.");

