// Directions.mjs
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
const {E:old,mats,roots,Matrix,deep}=JSON.parse(readFileSync("Actions.json"));
const {rows2:dat,E}=JSON.parse(readFileSync("Relations.json"));
const dot=(r,c)=>r.reduce((s,a,i)=>s+a*c[i],0)%5;
const sig=(e,rows)=>rows.map(r=>dot(e,r));
const U=Array.from({length:33},(_,i)=>E[0].map((_,j)=>Number(j==i)));
const trans=A=>U.map((_,j)=>A.map(r=>r[j]));
function calc(seed,M){
 const S=Array(33),Q=[];
 function add(w,change=false){
  let a=w.slice();
  for(let i=0;i<33;i++)if(a[i]){
    if(S[i])a=a.map((t,j)=>(t+(5-a[i])*S[i][j])%5);
    else if(!change)return false;
    else{
      S[i]=a.map(t=>t*[0,1,3,2,4][a[i]]%5);
      Q.push(w);return true;
    }
  }
  return true;
 }
 for(let r of seed)add(r,true);
 for(let r of Q)for(let A of M)add(sig(r,A),true);
 return {Q,S,dim:Q.length,test:v=>add(v)};
}
const IA=Matrix.slice(3).map(trans), AI=Matrix.map(trans);
const xs=[0,1,2,3,4,5].map(i=>calc([U[i]],IA));
function orth(C){
 let W=[];
 for(let i=0;i<33;i++)if(!C.S[i]){
   let r=U[i].slice();
   for(let j=32;j>=0;j--)if(C.S[j])r[j]=(5-dot(C.S[j],r))%5;
   W.push(r);
 }
 return W;
}
const Nielsen=mats.map(trans);
const W=calc([U[0]],Nielsen),V=calc([U[10]],AI);
assert.equal(W.dim,10);assert.equal(V.dim,4);
for(let z of deep)assert(V.test(z));
for(let t of V.Q)for(let A of Nielsen)assert(V.test(sig(t,A)));
for(let A of AI.concat(Nielsen))assert.equal(calc(A,[]).dim,33);
const Y=calc(W.Q.concat(V.Q),[]),J=calc(orth(Y),[]).Q,I=calc(J,Matrix.slice(3)),L=xs[0];
function image(s){return sig(s,I.Q).concat(Array(33-I.Q.length).fill(0))}
let C=Array(8),Z=[];
for(let row of dat){
 for(let j=0;j<8;j++)if(row[j]){
 if(!C[j]){C[j]=row.map(v=>v*[0,1,3,2,4][row[j]]%5);break}
 row=row.map((v,k)=>(v+(5-row[j])*C[j][k])%5);
 }
 if(row.slice(0,8).every(x=>!x))Z.push(row.slice(9));
}

const H=calc(Z,[]),HH=calc(H.Q.concat(Y.Q),[]);
assert.equal(H.dim,10);assert.equal(Y.dim,14);assert.equal(HH.dim,20);
assert(E.every(HH.test));assert.equal(E[0][31],1);
assert(Y.Q.every(t=>!t[31]&&!t[32]));
const HH0=calc(HH.Q.map(w=>w.map((x,i)=>(x+(5-w[31])*E[0][i])%5)),[]);
assert.equal(HH0.dim,19);
assert(xs.every(t=>t.dim===12));
for(let i=0;i<64;i++){
 let ids=xs.filter((_,k)=>i&(1<<k)),n=ids.length-((i&2)?1:0);
 let ca=calc(HH0.Q.concat(...ids.map(x=>x.Q)),[]);
 assert.equal(ca.test(E[0]),n>=3);
 if((i&2)&&n<=2)assert.equal(ca.dim,[21,28,32][n]);
}
console.log("Any relation with nonzero area difference needs three nonvertical directions.");
const perm=[0,2,3,4,5], d=v=>sig(v,J);
function basis(cols){
 let S=Array(33),R=Array(33),F=[];
 for(let [k,u] of cols.entries()){
   let v=u.slice(),r=cols.map((_,j)=>Number(j===k));
   for(let i=0;i<33;i++)if(v[i]){
     if(!S[i]){let m=[0,1,3,2,4][v[i]];S[i]=v.map(x=>m*x%5);R[i]=r.map(x=>m*x%5);break}
     let m=5-v[i];v=v.map((x,j)=>(x+m*S[i][j])%5);r=r.map((x,j)=>(x+m*R[i][j])%5)
   }
   if(v.every(t=>!t))F.push(r);
 }
 return {F,solve(u){
   let v=u.slice(),r=cols.map(()=>0);
   for(let i=0;i<33;i++)if(v[i]){
     if(!S[i])return null
     let m=v[i];v=v.map((x,j)=>(x+(5-m)*S[i][j])%5);r=r.map((x,j)=>(x+m*R[i][j])%5)
   }
   return r
 }}
}
const Dirs=perm.map(ix=>{
 let B=[];
 for(let t of xs[ix].Q)if(!basis(B.map(d)).solve(d(t)))B.push(t);
 let M=basis(B.map(d));
 assert.equal(B.length,7);return {B,M}
})
const pack=w=>w.reduceRight((s,c)=>s*5+c,0);
function decode5(s,n){
 let r=[];while(n--){r.push(s%5);s=Math.floor(s/5)}return r;
}
const app=(x,f)=>f[0].map((_,k)=>f.reduce((s,v,j)=>s+v[k]*x[j],0)%5);
for(let [idx,ix] of perm.entries()){
 const {M}=Dirs[idx], c0=[];
 for(let t of xs[ix].Q)if(!basis(c0.map(image)).solve(image(t)))c0.push(t);
 const XX=basis(c0.map(image));
 let op0=IA.map(f=>c0.map(e=>XX.solve(image(sig(e,f)))));
 let orbit=new Set([pack(XX.solve(image(U[ix])))]);
 for(let t of orbit){
  let x=decode5(t,c0.length);
  for(let a of op0)orbit.add(pack(app(x,a)));
 }
 let set=new Set([...orbit].map(t=>pack(M.solve(d(app(decode5(t,c0.length),c0))))));
 assert.equal(orbit.size,15625);assert.equal(set.size,14375);assert.equal(c0.length,9);
 for(let v of [...set])for(let f of [2,3,4])set.add(pack(decode5(v,7).map(x=>x*f%5)));
 console.log('q',ix,c0.length,orbit.size,set.size); Dirs[idx].set=set;
}
const found=[[],[],[],[]],passed=[[],[],[],[]];
for(let a=0;a<5;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){
  const choices=[a,b,c].map(i=>Dirs[i]),D=basis(choices.flatMap(q=>q.B.map(d)));
  assert.equal(D.F.length,3);
  for(let [i,e] of E.entries()){
   let t=D.solve(d(e));if(!t)continue;
   found[i].push([c,b,a].join(''));
   let count=0,sample=null;
   for(let j=0;j<5**D.F.length;j++){
    let w=app([1,...decode5(j,D.F.length)],[t,...D.F]);
    if(choices.every((p,k)=>p.set.has(pack(w.slice(7*k,7*k+7))))){count++;if(!sample)sample=w}
   }

   assert.equal(count,[0,20,20,0][i]);passed[i].push(count)
  }
}
assert(found.every(t=>t.length===2));console.log(found,passed);
// The four finiteness tests use x=t and y=y.
const mid=JSON.parse(readFileSync('MidRows.json'));
for(let e of mid)for(let i=0;i<64;i++){
 let ids=xs.filter((_,k)=>i&(1<<k));
 assert.equal(calc(Y.Q.concat(...ids.map(q=>q.Q)),[]).test(e),!!(i&1)||ids.length>=4);
}
assert.deepEqual(d(sig(U[0],IA[2])),d(mid[2]));
assert.deepEqual(JSON.parse(readFileSync('HWW.json')).slice(0,2),[[[2,1],[3]],[[3,1],[4]]]);
console.log("Direct tests need the horizontal exceptional direction or four other directions.");
