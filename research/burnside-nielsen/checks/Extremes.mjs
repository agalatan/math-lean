//  Burnside-Nielsen/Extremes.mjs
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const real = (a,b=0n)=>[a-b,0n,-b,-b];
const pair = ([x,y,z,t])=>{assert(y===0n&&z===t);return [x-z,-z]};
function sign(w) {
  const [a,b]=pair(w),d=2n*a-b;
  const s=x=>x>0n?1:x<0n?-1:0;
  if(s(b)*s(d)>=0)return s(d)||s(b);
  return s(d)*s(d*d-5n*b*b);
}
const add=(x,y)=>x.map((e,j)=>e+y[j]);
const sub=(x,y)=>x.map((e,j)=>e-y[j]);
const scale=(k,x)=>x.map(e=>k*e);
function mul(x,y){
  const z=[0n,0n,0n,0n,0n];
  for(let i=0;i<4;i++)for(let j=0;j<4;j++)z[(i+j)%5]+=x[i]*y[j];
  return z.slice(0,4).map(e=>e-z[4]);
}
function div(x,d){
  const [a,b]=pair(d),norm=a*a-a*b-b*b;
  return mul(x,real(a-b,-b)).map(e=>{assert(e%norm===0n);return e/norm});
}
const n=25;
const seq=f=>Array.from({length:n},(_,i)=>f(i));
const matrix=f=>seq(i=>seq(j=>f(i,j)));
function test(A){
  let d=real(1n);
  for(let k=0;k<n;k++){
    const p=A[k][k],s=sign(p);assert(s);
    if(s<0)return false;
    for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++)
      A[i][j]=div(sub(mul(p,A[i][j]),mul(A[i][k],A[k][j])),d);
    d=p;
  }
  return true;
}
const D=10n**12n;
const studies=[394508630638n,382604431550n,7535061868n,1785492445377n,1492995696646n,1430496073015n];
function verify(index,k){
 const buf=readFileSync('witness'+index+'.txt','utf8').trim().split(/\s+/).map(BigInt);
 assert.equal(buf.length,12500);
 let pos=0;
 const num=()=>buf[pos++];
 const tables=[120n,60n,24n,10n].map(u=>matrix(()=>{
   const x=[num(),num(),num(),num()],v=num();return x.map(e=>(e-v)*u);
 }));
 const [L,S,K,T]=tables;
 // All inputs are scaled by 14400.
 const testAt=a=>test(matrix((i,j)=>{
   const u=L[i][j];
   if(k===0)return sub(scale(D,u),real(i===j?a*14400n:0n));
   if(k>=3)return sub(scale(a,u),scale(D,[T,K,S][k-3][i][j]));
   const q=seq(h=>mul(L[i][h],L[h][j])).reduce(add);
   const p=sub(scale(k===1?125n:149n,u),scale(100n,tables[k][i][j]));
   return add(scale(a,q),scale(D*144n,p));
 }));
 const b=studies[k];
 assert.equal(testAt(b),k===0);
 assert.equal(testAt(b+1n),k!==0);
 console.log(['gap L','M L2','M K','T/L','K/L','L2/L'][k],'strictly between',String(b),'and',String(b+1n),'in units of 10^-12');
}
for(let k=0;k<6;k++)verify(k===1||k===5?75:1029,k);

// Degree 5,6,7 relations in F5<X,Y>. Index words lexicographically.
function rank(rows){
  const piv=[];
  for(const row of rows){
    const a=row.slice();
    for(let i=0;i<a.length;i++)if(a[i]){
      if(!piv[i]){
        piv[i]=a.map(x=>x*[0,1,3,2,4][a[i]]%5);
        break;
      }
      const t=5-a[i];
      for(let j=i;j<a.length;j++)a[j]=(a[j]+t*piv[i][j])%5;
    }
  }
  return piv.filter(Boolean).length;
}
const product=(x,y)=>x.flatMap(a=>y.map(b=>a*b%5));
const minus=(x,...ys)=>ys.reduce((z,y)=>z.map((v,i)=>(v+5-y[i])%5),x);
const br=(x,y)=>minus(product(x,y),product(y,x));
const X=[1,0], Y=[0,1];
const fifth=x=>[1,2,3,4].reduce(z=>product(z,x),x);
const r5=[1,2,3,4].map(t=>minus(fifth([1,t]),fifth(X),fifth([0,t])));
const next=rows=>rows.flatMap(v=>[br(v,X),br(v,Y)]);
const r6=next(r5),r7=next(r6);
for(const V of [X,Y])for(let t=0;t<5;t++){
 let z=br(br(Y,X),V);
 for(let i=0;i<4;i++)z=br(z,[1,t]);
 r7.push(z);
}
console.log("Ranks in degrees 5, 6, 7", [r5,r6,r7].map(rank));
assert.deepEqual([r5,r6,r7].map(rank),[4,5,14]);
