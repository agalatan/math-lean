// primitive/burau.mjs
// Exact 3-by-3 calculations over the fifth cyclotomic integers.
import assert from "node:assert/strict";
const ids=[0,1,2], J=[0,1,2,3,4];
const plus=(...xs)=>J.map(i=>xs.reduce((s,x)=>s+x[i],0n));
const times=(x,y)=>J.map(i=>J.reduce((s,j)=>s+x[j]*y[(i-j+5)%5],0n));
const q=k=>J.map(i=>i===k?1n:0n);
const neg=x=>x.map(v=>-v);
const o=q(0), z=q(1), n=q(-1);
const equal=(x,y)=>{const a=plus(x,neg(y));assert(a.every(b=>b===a[0]));};
const matrix=f=>ids.map(i=>ids.map(j=>f(i,j)));
const I=matrix((i,j)=>i===j?o:n);
const prod=(...m)=>m.reduce((u,v)=>matrix((i,j)=>plus(...ids.map(k=>times(u[i][k],v[k][j])))));
const eq=(a,b)=>matrix((i,j)=>equal(a[i][j],b[i][j]));
const shift=(a,t)=>matrix((i,j)=>i===j?plus(a[i][j],neg(t)):a[i][j]);
const fourth=u=>prod(u,u,u,u);
const S=[[z,o,n],[n,o,n],[n,n,o]];
const T=[[o,n,n],[neg(z),z,o],[n,n,o]];
const U=[[o,n,n],[n,o,n],[n,neg(z),z]];
const A=prod(U,fourth(S)), B=prod(T,A,fourth(T));
for(const v of [S,T,U,A,B])eq(prod(v,fourth(v)),I);
eq(prod(S,A),prod(A,S));
eq(prod(S,B),prod(fourth(A),B,S));
eq(prod(T,B),prod(B,fourth(A),B,T));
const C=prod(A,B,fourth(A),fourth(B));
eq(prod(shift(C,q(2)),shift(C,z)),matrix(()=>n));
const D=prod(A,A,B,B);
let det=n,e2=n;
for(const i of ids){
 const j=(i+1)%3,k=(i+2)%3;
 const minor=(a,b)=>plus(times(D[j][a],D[k][b]),neg(times(D[j][b],D[k][a])));
 det=plus(det,times(D[i][0],minor(1,2)));
 e2=plus(e2,minor(j,k));
}
equal(det,o);
const tr=plus(o,o,o,o,z,z,q(4),q(4)); // 3+sqrt(5)
equal(plus(...ids.map(i=>D[i][i])),tr);equal(e2,tr);
const P=[[neg(q(4)),o,n],[plus(o,neg(q(4))),n,n],[o,n,o]];
const L=[[o,n,n],[n,q(4),n],[n,n,z]];
eq(prod(A,P),prod(P,L));
const M=[[plus(o,z,q(4)),n,plus(z,o)],
 [times(times(plus(z,o),plus(q(2),o)),q(2)),n,times(plus(q(2),z,o),q(3))],
 [n,neg(z),n]];
eq(prod(B,P),prod(P,M));
console.log("Passed: fifth powers, Nielsen action, commutator, characteristic polynomial and eigenbasis.");
