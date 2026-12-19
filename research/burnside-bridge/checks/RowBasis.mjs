// checks/RowBasis.mjs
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
const S=[],basis=[];
function add(a,w){
 for(let j=0;j<a.length;j++)if(a[j]){
 if(S[j])a=plus(a,S[j],5-a[j]);else {S[j]=a.map(t=>t*[0,1,3,2,4][a[j]]%5);basis.push(w);break}
 }
}
const powerX=i=>['','x','xx','XX','X'][(i%5+5)%5];
const classes=new Set();
function test(p){
 const inv=[...p].reverse().map(([s,k],i)=>[-s,(5-p[(p.length-2-i+p.length)%p.length][1])%5]);
 const canonical=[p,inv].flatMap(a=>a.map((_,i)=>JSON.stringify(a.slice(i).concat(a.slice(0,i))))).sort()[0];
 if(classes.has(canonical))return;
 classes.add(canonical);
 const w=p.map(([s,k])=>(s===1?'y':'Y')+powerX(k)).join('');
 if(basis.length<33)add(coords(w.repeat(5)),w);
}
function visit(d,p=[]){
 if(d===0){test(p);return}
 for(let k=0;k<5;k++)for(let s of [1,-1])visit(d-1,[...p,[s,k]]);
}
add(coords('xxxxx'),'x');
for(let j=1;j<=3;j++){visit(j);console.log(j,basis.length,classes.size,basis);assert.equal(basis.length,[1,6,20,33][j]);assert.equal(classes.size,[0,5,33,203][j]);}
import {roots33} from './Roots.mjs';
assert.equal(basis.map(w=>w.replace(/x/ig,'').length).reduce((a,b)=>a+b),72)
S.length=0;basis.length=0;
for(let w of roots33)add(coords(w.repeat(5)),w);
assert.equal(basis.length,33);
console.log('Independent selected roots',basis.length,'cost',basis.reduce((a,w)=>a+w.replace(/x/ig,'').length,0));
assert.equal(roots33.reduce((n,w)=>n+w.replace(/x/ig,'').length,0),72);
assert(roots33.every(w=>w.replace(/x/ig,'').length<=3));
import {rewrite,rowRelations} from './Roots.mjs';
assert.equal(rowRelations.length,160);
// Independent comparison in C5 * Z. Only the x factor is reduced modulo five.
function normalForm(s){
  const stack=[];
  for(const letter of s){
    const g=letter.toLowerCase(),v=letter===g?1:-1;
    const k=stack.at(-1)?.[0]===g ? stack.pop()[1]+v : v;
    const n=g==='x'?mod(k):k;
    if(n)stack.push([g,n]);
  }
  return stack;
}
for(const root of roots33)for(let k=0;k<5;k++){
  const w=root.repeat(5);
  const expanded=[...rewrite(w,k)].map(c=>{
    const i="abcde".indexOf(c.toLowerCase())-1;
    return powerX(-i)+(c===c.toLowerCase()?'y':'Y')+powerX(i);
  }).join('');
  assert.deepEqual(normalForm(expanded),normalForm(powerX(k)+w+powerX(-k)));
}
console.log("Verified all 165 conjugates in C5 * Z, including five empty rows.");
