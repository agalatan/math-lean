// Orbit3.mjs
import assert from 'node:assert/strict';
const m=x=>(x%5+5)%5,N=84,P=[0,1,2,3,4],zero=()=>Array(N).fill(0);
const add=(a,b,c=1)=>a.map((x,i)=>m(x+c*b[i])),neg=a=>add(zero(),a,4)
function bracket(a,b){
 let z=zero();
 for(let i=0;i<4;i++)for(let j=0;j<20;j++){
 let t=a[i]*b[j]-b[i]*a[j];if(j<4)z[4+4*i+j]+=t;
 else {z[20+16*i+j-4]+=t;z[20+4*(j-4)+i]-=t}
 }
 return z.map(m)
}
function bch(a,b){
 let c=bracket(a,b);return add(add(add(a,b),c,3),bracket(add(a,b,-1),c),3)
}
const unit=i=>{let v=zero();v[i]=1;return v};
const X=P.slice(0,4).map(unit);X.push(neg(X.reduce(bch,zero())));
const name=['aedcb','aBAAcdCEADCaD','aBBCBBdcEBAeD','aBcAeedeeCDbe','aCCBcEcAECDAe','acebd','adbec'];
function val(s,i=0){return [...s].map(c=>{let x=X[(c.toLowerCase().charCodeAt()-97+i)%5];return c<'a'?neg(x):x}).reduce(bch,zero())}
assert.deepEqual(val('abcde'),zero());
const Z=P.map(i=>bracket(X[i],X[(i+1)%5])).reduce((a,b)=>add(a,b),zero());
let cols=X.slice(0,4);for(let i=0;i<4;i++)for(let j=0;j<i;j++)cols.push(bracket(X[i],X[j]));
for(let i=4;i<10;i++)for(let j=0;j<4;j++)cols.push(bracket(cols[i],X[j]));
for(let mask=0;mask<64;mask++){
 const B=Array(N);
 function red(w,set=false){
  for(let i=0;i<N;i++)if(w[i]){
   if(B[i])w=add(w,B[i],-w[i]);
   else if(set){B[i]=w.map(x=>m(x*[0,1,3,2,4][w[i]]));break}
  }
  return w
 }
 function impose(w){red(w,true);for(let x of X)red(bracket(w,x),true)}
 for(let j=0;j<=6;j++)if(!j||mask&(1<<(j-1)))for(let i of P)impose(val(name[j],i));
 let layer=6-B.slice(4,20).filter(Boolean).length,ord=30-B.filter(Boolean).length;
 let survives=[Z,...name.slice(1).map(w=>val(w))].map(w=>Number(red(w).some(Boolean))).join('');
 if([0,1,3,7,15,31,47,63].includes(mask)){let a=red(val("acebd")),c=red(val("adbec")),z=red(Z); console.log("detail",mask,"central",X.every(x=>red(bracket(a,x)).every(t=>!t)),"s2/Z",P.filter(k=>red(add(a,z,-k)).every(t=>!t)),"s-2/Z",P.filter(k=>red(add(c,z,-k)).every(t=>!t)),"centralZ",X.every(x=>red(bracket(z,x)).every(t=>!t)));}
 if([7,11,13,14,15].includes(mask)){
 assert.equal(ord,12);assert.equal(layer,3);assert.equal(survives,'1000011');
 assert(X.every(x=>red(bracket(Z,x)).every(t=>!t)));
 assert(red(add(val('acebd'),Z)).every(t=>!t));assert(red(add(val('adbec'),Z,-1)).every(t=>!t));
 assert(red(add(val('aBcaDCaECCDcda'),Z)).every(t=>!t));
 }
 for(let v of cols)red(v,true);assert.equal(B.filter(Boolean).length,30);
 console.log(mask,layer,ord,survives)
}
