// high/triples.mjs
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
// For the tilted directions k, the last direction is always y.
// A tuple encodes a group series by pairs (leading-bit word index, F5 coefficient).
assert.deepEqual(cc.slice(2).map(v=>v.length),[1,2,3,8,9]);
const image=(a,h)=>sub(pow(a,5),pow(mul(a,h),5));
const target=sub(goal,one);
for(const slopes of [[0,1,2],[0,1,3]])for(let s=1;s<=4;s++)for(let j0=0;j0<4;j0++){
 let passed=0;
 for(let h3=0;h3<(j0===3?25:1);h3++){
 let A=pow(y,s),H=one;
 const bases=[...slopes.map(k=>mul(x,pow(y,k))),y];
 const profile=[];
 for(let d=2;d<=6;d++){
   const layer=t=>at(t,d+4);
   const residual=target.slice();axpy(residual,image(A,H),4);
   // Corrections of degree d to each relative root.
   const cols=[],changes=[];
   for(let j=0;j<4;j++){
     const candidates=cc[d].map(h=>layer(image(bases[j],h)));
     const independent=basis(candidates).indices;
     assert.equal(independent.length,cc[d].length-(d===5?1:0));
     for(const i of independent){
       cols.push(candidates[i]);changes.push([j,cc[d][i]]);
     }
   }
   // Corrections of degree d-2 to the common root on the y line.
   if(d>=4)for(const h of cc[d-2]){
     const z=image(mul(A,h),H);axpy(z,image(A,H),4);
     cols.push(layer(z));changes.push([4,h]);
   }
   if(d===6)cols.push(layer(sub(pow(cm(x,y),5),one)));
   const a=j0===3?pow(y,(3*s)%5):bases[j0];
   function hes(h){
     let q=image(a,h);axpy(q,image(a,inv(h)),1);return layer(q)
   }
   function polar(u,v){
     let q=hes(mul(u,v));axpy(q,hes(u),4);axpy(q,hes(v),4);return q
   }
   if(d===3)cols.push(hes(cc[2][0]));
   if(d===5&&j0!==3)cols.push(hes(cc[3][0]),hes(cc[3][1]),polar(...cc[3]));
   const rhs=layer(residual);
   if(d>=5&&j0===3){
     const z=prod(pow(cc[3][0],h3%5),pow(cc[3][1],Math.floor(h3/5)));
     axpy(rhs,hes(z),1);
     if(d===6)for(const u of cc[4])cols.push(polar(z,u));
   }
   const space=basis(cols),solution=space.solve(rhs);
   profile.push([cols.length,space.indices.length,solution?'consistent':'inconsistent']);
   if(d===6){
     assert.equal(solution,null);
     continue;
   }
   if(!solution&&d===5&&j0===3)break;
   assert(solution && space.nulls.length===0);
   for(let i=changes.length;i<solution.length;i++)assert.equal(solution[i],0);
   if(d===5)passed++;
   for(let i=0;i<solution.length;i++)if(solution[i]){
     const [j,h]=changes[i];assert(j>=3);
     if(j===4)A=mul(A,pow(h,solution[i]));
     else H=mul(H,pow(h,solution[i]));
   }
   if(d===4)assert.deepEqual(A,pow(y,s));
   if(d>=3)assert.equal(deg(H[2]),3);
 }
 if(h3===0) console.log(slopes.join(''),s,j0,JSON.stringify(profile));
 }
 assert.equal(passed,j0===3?5:1);
 console.log("passed to degree 10",passed);
}
