// checks/Targets.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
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
assert.equal(defined.size,32);
console.log("definitions",defined.size);
for(let j=2;j<=n;j++)for(let i=1;i<j;i++){
 const h=T[j][i],s=slot(j,i);
 compare([i,j,...h,...power(i,4)],s,[j],slot(i,i));
 compare([...power(j,4),i,j,...h],s,[i],slot(j,j));
 for(let k=j+1;k<=n;k++)
  compare([j,k,...T[k][j],i],slot(k,j),[k,i,j,...h],s);
}
const free=Array.from({length:N},(_,i)=>i).filter(i=>!rows[i]);
assert.equal(free.length,33);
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
const roots='X Y Xy XY XXy XXY Xyy XYY XXyy XXYY XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY XYxyXy XYxYxyy'.split(' ');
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
const inverse=w=>[...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('');
function freely(w){
 let t='';for(let c of w)t=t.at(-1)===inverse(c)?t.slice(0,-1):t+c;return t
}
function cyclic(w){let t=freely(w);while(t&&t.at(-1)===inverse(t[0]))t=t.slice(1,-1);return t}
const cj=(u,v)=>freely(inverse(v)+u+v),com=(u,v)=>freely(inverse(u)+cj(u,v));
const h='xyXY',w=freely(h+inverse(cj(h,'y'))),r=cj(w,h),t=freely(w+inverse(r));
console.log('inputs',h,w,r,t)
for(const j of [h,w]){
 let s=cyclic(com(t,cj(t,j))),a=coords(s); console.log(s,s.length,a.join(''),a.reduce((b,c)=>b+Math.min(c,5-c),0));
}
assert.equal(free.length,33);
assert.equal(coords(com(t,cj(t,h))).join(''),'320243323112024441004424401413100');
assert.equal(coords(com(t,cj(t,w))).join(''),'0'.repeat(33));
assert.deepEqual([h,w].map(j=>cyclic(com(t,cj(t,j))).length),[50,60]);
