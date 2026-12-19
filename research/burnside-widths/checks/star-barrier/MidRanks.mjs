// MidRanks.mjs
import assert from "node:assert/strict";
import { readFileSync,writeFileSync } from "node:fs";
const n=34, N=595;
const T=Array.from({length:n+1},()=>Array.from({length:n+1},()=>[]));
for(const [[j,i],w] of JSON.parse(readFileSync(new URL("./HWW.json",import.meta.url)))) {
  assert(i>0&&i<j&&j<=n&&w.every(k=>k>j&&k<=n));
  T[j][i]=w;
}
const slot=(i,j)=>i*(i-1)/2+j-1;
const zero=()=>new Float64Array(N);
const one=()=>new Uint8Array(35);
const mod=x=>(x%5+5)%5;
const rows=Array(N);
function reduce(v,insert=false){
 for(let i=0;i<N;i++)if(v[i]=mod(v[i])){
   const u=rows[i];
   if(u){const c=v[i];for(let j=i;j<N;j++)v[j]-=c*u[j];}
   else if(insert){
     const c=[0,1,3,2,4][v[i]];
     for(let j=i;j<N;j++)v[j]=mod(c*v[j]);
     rows[i]=v;
     return i;
   }
 }
 return -1;
}
let u=zero();
function append(v,i){
 if(++v[i]===5){v[i]=0;u[slot(i,i)]++;}
 let j=i+1;
 for(;j<=n;j++)if(v[j]){
   u[slot(j,i)]+=v[j];if(T[j][i].length)break;
 }
 if(j>n)return;
 const t=v.slice();v.fill(0,j);
 for(;j<=n;j++)if(t[j]){
    for(let k=0;k<t[j];k++){
      append(v,j);
      for(const h of T[j][i])append(v,h);
    }
    if(j<n)u[slot(j+1,i)]+=t[j+1];
 }else if(j<n)u[slot(j+1,i)]+=t[j+1];
}
function collect(w){
 const v=one();u=zero();for(const i of w)append(v,i);for(let t of u)assert(t<1e12);return v;
}
function compare(a,s,b,t){
 const v=collect(a);u[s]++;const l=u;
 const w=collect(b);u[t]++;assert.deepEqual(v,w);
 for(let i=0;i<N;i++)l[i]-=u[i];
 reduce(l,true);
}
const power=(i,k)=>Array(k).fill(i);
const defined=new Set();
for(let j=2;j<=n;j++)for(let i=1;i<j;i++){
 const h=T[j][i],s=slot(j,i);
 if(h.length===1&&!defined.has(h[0])){
   defined.add(h[0]);const a=zero();a[s]=1;reduce(a,true);
 }
}
console.log("definitions",defined.size);
for(let j=2;j<=n;j++)for(let i=1;i<j;i++){
 const h=T[j][i],s=slot(j,i);
 compare([i,j,...h,...power(i,4)],s,[j],slot(i,i));
 compare([...power(j,4),i,j,...h],s,[i],slot(j,j));
 for(let k=j+1;k<=n;k++)
  compare([j,k,...T[k][j],i],slot(k,j),[k,i,j,...h],s);
}
const free=Array.from({length:N},(_,i)=>i).filter(i=>!rows[i]);
console.log("dimension",free.length);
function encode(w){
 const a=[];let x=0,y=0;
 for(const c of w){
  if(c==="x")a.push(1);
  else if(c==="y")a.push(2);
  else if(c==="X"){x++;a.push(1,1,1,1);}
  else{assert.equal(c,"Y"); y++;a.push(2,2,2,2);}
 }
 const v=collect(a);assert.deepEqual(v,one(),w);
 u[slot(1,1)]-=x;u[slot(2,2)]-=y;
 reduce(u);
 return free.map(i=>u[i]);
}
const exceptions=new Set([
 "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB",
 "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB",
 "aabAABaBBabAbbABababABABaBabAbABabbabABBAB",
 "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
]);
const roots='X Y Xy XY XXy XXY Xyy XYY XXyy XXYY XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY XYxyXy XYxYxyy'.split(' ');
const dict={a:'x',b:'y',A:'X',B:'Y'};
const ex=[...exceptions].map(w=>[...w].map(c=>dict[c]).join(''));
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const piv=[];
const plus=(a,b,k)=>a.map((u,j)=>mod(u+b[j]*k));
for(let i=0;i<33;i++){
 let a=[...encode(roots[i].repeat(5)),...seq(33,j=>Number(i===j))];
 for(let j=0;j<33;j++)if(a[j]){
   if(!piv[j]){piv[j]=a.map(t=>t*[0,1,3,2,4][a[j]]%5);break;}
   a=plus(a,piv[j],5-a[j]);
 }
}
assert.equal(piv.filter(Boolean).length,33);
function coords(s){
 let a=[...encode(s),...Array(33).fill(0)];
 for(let j=0;j<33;j++)a=plus(a,piv[j],5-a[j]);
 return a.slice(33).map(t=>mod(-t));
}
const inv = w => [...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('');
const by=(w,x)=>inv(x)+w+x;
const br=(w,x)=>inv(w)+by(w,x);
const t='a',y='b',d=br(y,t),c=(d+by(d,t)).repeat(2)+d,z=br(c,t),e=br(z,t),ee=br(br(d,t),t);
function ratio(i){
 let W=i=>by(ee,'A'.repeat(i))+by(ee,'a'.repeat(i));
 return W(i)+inv(W(5-i));
}
let vv=[br(e,z),br(e,t),ratio(1),ratio(2)];
for(let w of vv){
 let a=coords([...w].map(c=>dict[c]).join(''));
 console.log(w.length,a.join(''),a.reduce((s,t)=>s+Math.min(t,5-t),0));
}
const midRows=vv.map(w=>coords([...w].map(c=>dict[c]).join('')));
const cost=a=>a.reduce((s,t)=>s+Math.min(t,5-t),0);
assert.deepEqual(midRows.map(cost),[24,25,24,24]);
assert.deepEqual(midRows[0],midRows[2].map(x=>3*x%5));
assert.deepEqual(midRows[3],midRows[2].map(x=>2*x%5));
writeFileSync('MidRows.json',JSON.stringify(midRows));
