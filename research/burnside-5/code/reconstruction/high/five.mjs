// high/five.mjs
import assert from "node:assert/strict";
const n=10, N=2<<n,Z=()=>new Uint8Array(N),deg=i=>31-Math.clz32(i),inv5=[0,1,3,2,4];
function mul(p,q) {
 const a=Z(),z=[];
 for(let j=0;j<q.length;j+=2){
   const k=q[j],c=q[j+1],d=deg(k),b=k-(1<<d);
   for(let i=0;i<p.length;i+=2){
     const w=(p[i]<<d)+b;if(w>=N)break;
     a[w]=(a[w]+c*p[i+1])%5;
   }
 }
 for(let i=1;i<N;i++)if(a[i])z.push(i,a[i]);
 return z;
}
const one=[1,1],prod=(...v)=>v.reduce(mul,one),inv=a=>{let b=one;for(let k=0;k<n;k++){
 b=[1,1,...mul(b,a.slice(2)).map((u,i)=>i%2?5-u:u)];
}return b};
const cm=(a,b)=>prod(inv(a),inv(b),a,b),x=[1,1,2,1],y=[1,1,3,1];
const pow=(a,t)=>prod(...Array(t).fill(a));
let goal=x;
for(let i=0;i<6;i++)goal=cm(goal,y);
function sub(a,b){const z=Z();for(let i=0;i<a.length;i+=2)z[a[i]]=a[i+1];for(let i=0;i<b.length;i+=2)z[b[i]]=(z[b[i]]+5-b[i+1])%5;return z}
const at=(a,d)=>a.slice(1<<d,2<<d);
const axpy=(a,b,t)=>{for(let i=0;i<a.length;i++)a[i]=(a[i]+b[i]*t)%5};
function basis(cols){
 const B=[],D=[];
 function reduce(v,w){
  for(let i=0;i<v.length;i++)if(v[i]){
   if(!B[i])return i;
   const c=5-v[i];axpy(v,B[i],c);axpy(w,D[i],c);
  }
  return -1
 }
 const indices=[],nulls=[];
 cols.forEach((v0,k)=>{
  const v=v0.slice(),w=new Uint8Array(cols.length);w[k]=1;
  const i=reduce(v,w);if(i<0){nulls.push(w);return}
  const u=inv5[v[i]];
  B[i]=v.map(c=>u*c%5);D[i]=w.map(c=>u*c%5);indices.push(k);
 });
 function solve(v){
  const w=new Uint8Array(cols.length);
  if(reduce(v.slice(),w)<0)return w.map(c=>(5-c)%5);
  return null;
 }
 return {solve,indices,nulls};
}
const cc=[[],[x,y]];
for(let d=2;d<=n-4;d++){
 const cand=cc[d-1].flatMap(u=>[cm(u,x),cm(u,y)]);
 if(d===5)cand.push(pow(x,5),pow(y,5));
 cc[d]=basis(cand.map(u=>at(sub(u,one),d))).indices.map(i=>cand[i]);
}
// Direction y is absent. Arrange the positive amplitude in each pair to be 1 or 2.
const image=(a,h)=>sub(pow(a,5),pow(mul(a,h),5));
const target=sub(goal,one);
for(let k=0;k<32;k++)for(let t=0;t<5;t++){
 const a=[0,1,2,3,4].map(i=>pow(mul(x,pow(y,i)),1+((k>>i)&1)));
 const b=a.map(()=>one);let extra=[];
 for(let d=2;d<=6;d++){
   const layer=t=>at(t,d+4);
   const residual=target.slice();
   a.forEach((u,j)=>axpy(residual,image(u,b[j]),4));
   const cols=[],changes=[];
   for(let j=0;j<5;j++){
     const candidates=cc[d].map(h=>layer(image(a[j],h)));
     for(const i of basis(candidates).indices){
       cols.push(candidates[i]);changes.push([j,cc[d][i]]);
     }
     if(d>=4)for(const h of cc[d-2]){
       const z=image(mul(a[j],h),b[j]);axpy(z,image(a[j],b[j]),4);
       cols.push(layer(z));changes.push([5+j,h]);
     }
   }
   if(d===6)cols.push(...extra);const space=basis(cols),solution=space.solve(layer(residual));
   assert.equal(cols.length,[0,0,5,10,20,45,67][d]);
   assert.equal(space.indices.length,[0,0,5,10,19,38,47][d]);
   assert.equal(!!solution,d<6);
   console.log(k,t,d,cols.length,space.indices.length,!!solution);
   if(!solution||d===6)break; if(d===4)axpy(solution,space.nulls[0],t);
   function change(a,b,solution){for(let i=0;i<solution.length;i++)if(solution[i]){
     const [j,h]=changes[i];
     if(j>=5)a[j-5]=mul(a[j-5],pow(h,solution[i]));
     else b[j]=mul(b[j],pow(h,solution[i]));
   }}
   change(a,b,solution);
   if(d===2)assert(b.every(w=>w.length===2));
   if(d===3)assert(b.every(w=>deg(w[2])===3));
   if(d===5)for(const kernel of space.nulls){
     const A=a.slice(),B=b.slice();change(A,B,kernel);
     const delta=Z();
     for(let j=0;j<5;j++){
       axpy(delta,image(A[j],B[j]),1);axpy(delta,image(a[j],b[j]),4);
     }
     assert(delta.slice(0,1<<10).every(v=>v===0));
     extra.push(at(delta,10));
   }
 }
}
