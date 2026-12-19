// checks/LiftAction.mjs
import assert from 'node:assert/strict';
const m=x=>(x%5+5)%5,N=340,P=[0,1,2,3,4],zero=()=>Array(N).fill(0);
const add=(a,b,c=1)=>a.map((x,i)=>m(x+c*b[i])),neg=a=>add(zero(),a,4)
function bracket(a,b){
 let z=zero();
 for(let [i,j,k,l,f] of [[0,4,0,4,4],[0,4,4,20,16],[4,20,0,4,4],[0,4,20,84,64],[20,84,0,4,4],[4,20,4,20,16]]){
 for(let u=i;u<j;u++)for(let v=k;v<l;v++)z[(1+u)*f+v]+=a[u]*b[v]-b[u]*a[v];
 }
 return z.map(m)
}
function bch(a,b){
 let c=bracket(a,b);return add(add(add(add(a,b),c,3),bracket(add(a,b,-1),c),3),bracket(b,bracket(a,c)),1)
}
const unit=i=>{let v=zero();v[i]=1;return v};
const X=P.slice(0,4).map(unit);X.push(neg(X.reduce(bch,zero())));
const name=['aedcb','aBAAcdCEADCaD','aBBCBBdcEBAeD','aBcAeedeeCDbe','aCCBcEcAECDAe','acebd','adbec'];
function val(s,i=0){return [...s].map(c=>{let x=X[(c.toLowerCase().charCodeAt()-97+i)%5];return c<'a'?neg(x):x}).reduce(bch,zero())}
assert.deepEqual(val('abcde'),zero());
const Z=P.map(i=>bracket(X[i],X[(i+1)%5])).reduce((a,b)=>add(a,b),zero());
let cols=X.slice(0,4);for(let i=0;i<4;i++)for(let j=0;j<i;j++)cols.push(bracket(X[i],X[j]));
for(let i=4;i<10;i++)for(let j=0;j<4;j++)cols.push(bracket(cols[i],X[j]));
name.push('aBcaDCaECCDcda')
 const B=Array(N);
 function red(w,set=false){
  for(let i=0;i<N;i++)if(w[i]){
   if(B[i])w=add(w,B[i],-w[i]);
   else if(set){B[i]=w.map(x=>m(x*[0,1,3,2,4][w[i]]));break}
  }
  return w
 }
 function impose(w){
 assert(w.slice(0,4).every(x=>!x));
 red(w,true);for(let x of X.slice(0,4)){let u=bracket(w,x);red(u,true);for(let y of X.slice(0,4))red(bracket(u,y),true)}
 }
import {readFileSync} from "node:fs"
let dim=()=>[4,6,20,60].map((x,i)=>x-B.slice([0,4,20,84][i],[4,20,84,340][i]).filter(Boolean).length);
let words=['aBcaDCaECCDcda', 'aCBEaaDEDeCdca', 'aCBaCEaCDcEcae', 'aBBeeBCAeBceeB', 'aBCecBEbEAbAea'];
for(let w of [...name.slice(0,5),...words]){
 let k=B.filter(Boolean).length;
 if(w===name[4])for(let i of P)assert(red(val(w,i)).every(t=>!t));
 else for(let i of P)impose(val(w,i));
 if(k!=B.filter(Boolean).length)console.log(w,dim(),name.slice(5,7).map(w=>+red(val(w)).some(Boolean)));
}
assert.deepEqual(dim(),[4,3,4,1]);
for(let w of name.slice(5,7))assert(red(val(w)).every(t=>!t));

function deg5(a,b=0){
 let z=new Uint8Array(1024);
 for(let i=0;i<256;i++){
 z[i*4+b]=m(z[i*4+b]+a[84+i]);z[b*256+i]=m(z[b*256+i]-a[84+i]);
 }
 return z;
}
let C=[],cnt=0;
function insert(x){
 for(let i=0;i<x.length;i++)if(x[i]){
  if(C[i]){let c=5-x[i];for(let j=i;j<1024;j++)x[j]=(x[j]+c*C[i][j])%5}
  else {let c=[0,1,3,2,4][x[i]];for(let j=i;j<1024;j++)x[j]=x[j]*c%5;C[i]=x;cnt++;break}
 }
}
for(let a of B.slice(84).filter(Boolean))for(let j=0;j<4;j++)insert(deg5(a,j));
assert.equal(cnt,203);
outer: for(let i=0;i<625;i++){
 let a=zero(),k=i;for(let j=0;j<4;j++){a[j]=k%5;k=Math.floor(k/5)}
 for(let j=0;j<4;j++){
 let t=bracket(bracket(bracket(X[j],a),a),a),w=new Uint8Array(1024);
 for(let k=0;k<4;k++)if(a[k]){
 let u=deg5(t,k);for(let l=0;l<1024;l++)w[l]=(w[l]+a[k]*u[l])%5;
 }
 insert(w);if(cnt===204){console.log('success',i,j,a.slice(0,4));break outer}
 }
}
assert.equal(cnt,204);

let F=B.slice();
B.fill(undefined);for(let i of P)impose(val(name[0],i));
for(let w of [...name.slice(1,4),...words])for(let i of P){
 let a=val(w,i);red(add(a,val(w,(i+1)%5),-1),true);
 for(let x of X.slice(0,4)){let u=bracket(a,x);red(u,true);for(let y of X.slice(0,4))red(bracket(u,y),true)}
}
console.log("Coinvariants size",F.filter(Boolean).length-B.filter(Boolean).length,dim());
assert.equal(F.filter(Boolean).length-B.filter(Boolean).length,8);
assert.deepEqual(dim(),[4,4,7,5]);
const w8=[...name.slice(1,4),...words];
const V8=w8.map(t=>red(val(t)));
const testnames=[name[4],name[5],name[6]];
let C8=Array(8).fill(null),sols=[];
function solve8(v){
 for(let i=0;i<8;i++){
   let c=v[C8[i].pivot];
   v=add(v,C8[i].v,-c);
 }
 return v;
}
for(let j=0;j<8;j++){
 let v=V8[j].concat(w8.map((_,k)=>Number(k===j)));
 for(let i=0;i<j;i++)v=add(v,C8[i].v,-v[C8[i].pivot]);
 let pivot=v.slice(0,340).findIndex(t=>t!==0);assert(pivot>=0);
 C8[j]={pivot,v:v.map(x=>m(x*[0,1,3,2,4][v[pivot]]))};
}
for(let w of testnames){
 let r=solve8(red(val(w)).concat(w8.map(()=>0)));
 assert(!r.slice(0,340).some(Boolean));
 let coords=r.slice(340).map(t=>m(-t));sols.push(coords);
 console.log('coordinates',w,coords.join(''));
}
let terms=[];
for(let i=0;i<8;i++)console.log('pivot',i,C8[i].pivot);
console.log("initial positions",testnames.map(w=>red(val(w)).findIndex(t=>t!==0)),red(add(val(name[5]),val(name[6]),-1)).findIndex(t=>t!==0));
assert.deepEqual(sols.map(v=>v.join('')),['12200000','20124124','31314101']);
const leading=v=>red(v).findIndex(t=>t!==0);
assert.deepEqual(testnames.map(w=>leading(val(w))),[7,43,43]);
assert.equal(leading(add(val(name[5]),val(name[6]),-1)),43);
const sigma=w=>[...w].map(t=>t<'a'?'aedcb'[t.charCodeAt(0)-65]:'AEDCB'[t.charCodeAt(0)-97]).join('');
const coords=w=>{let r=solve8(red(val(w)).concat(w8.map(()=>0)));assert(!r.slice(0,340).some(Boolean));return r.slice(340).map(t=>m(-t))};
const sig=w8.map(t=>coords(sigma(t)));
console.log('sigma',sig.map(r=>r.join('')));
const dot=(r,M)=>r.map((_,j)=>m(M.reduce((s,row,i)=>s+r[i]*row[j],0)));
const dimr=M=>{let h=0;for(let i=0;i<8;i++){let p=M.findIndex((r,j)=>r[i]&&j>=h);if(p<0)continue;[M[p],M[h]]=[M[h],M[p]];let u=M[h];M=M.map((r,j)=>j>h?add(r,u,-r[i]*[0,1,3,2,4][u[i]]):r);h++}return h};
for(let i=0;i<8;i++)assert.deepEqual(dot(sig[i],sig),sig.map((_,j)=>Number(j===i)));
console.log('eigendims',[-1,1].map(s=>dimr(sig.map((r,i)=>r.map((x,j)=>m(x+s*Number(i===j)))))));
for(let w of testnames)console.log(w,coords(sigma(w)).join(''));
const vv=X,one=X.map(()=>zero()),comm=(a,b)=>[neg(a),neg(b),a,b].reduce(bch,zero());
const byD=Y=>P.map(i=>bch(neg(Y[i]),Y[(i+4)%5]));
const byV=Y=>P.map(i=>comm(Y[i],X[i]));
const v8=q=>{const z=solve8(red(q).concat(w8.map(()=>0)));assert(!z.slice(0,340).some(Boolean));return z.slice(340).map(t=>m(-t))};
const orbitVal=(u,Z)=>[...u].map(c=>{let v=Z[c.toLowerCase().charCodeAt(0)-97];return c<'a'?neg(v):v}).reduce(bch,zero());
import {ww,res} from './Ambient.mjs';
const Q=ww.map(w=>[...w].reduce((y,c)=>c==='D'?byD(y):byV(y),X)[0]);
for(let [n,A] of res.entries()){
 let Z=A.slice(0,4).map(L=>L.map(j=>j<0?neg(Q[-1-j]):Q[j]).reduce(bch,zero()));
 Z.push(neg(Z.reduce(bch,zero())));
 for(let k=0;k<5;k++){
 let t=['aedcb',...w8].map((w,k)=>add(v8(orbitVal(w,Z)),k<1?w8.map(()=>0):w8.map((_,j)=>Number(j===k-1)),-1));
 assert(!t.flat().some(Boolean), "Unexpected action "+n+" shift "+k); Z.push(Z.shift());}
}
console.log('Verified all five shifts for all 31 stabilizer generators.');
