// Obstruction.mjs
import assert from 'node:assert/strict'
const n=5,M=x=>(x%5+5)%5,list=[0,1,2,3,4], add=(a,b)=>a.map((x,i)=>M(x+b[i])),scale=(a,r)=>a.map(x=>M(x*r)),zero=i=>Array(i).fill(0)
const e=list.map(j=>j==4?[4,4,4,4]:[0,1,2,3].map(i=>Number(i===j)))
const I=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],wedge=(x,y)=>I.map(([i,j])=>M(x[i]*y[j]-x[j]*y[i]))
const E=I.map(([i,j])=>wedge(e[i],e[j]))
const r=Array(6).fill(1),Z=list.map(i=>wedge(e[i],e[(i+1)%5])).reduce(add)
function bar(z){
 let v=add(z,scale(r,-z[1]))
 return add(v,scale(add(Z,scale(r,-1)),-v[0]))
}
const action=(x,t)=>x.reduce((v,k,i)=>add(v,scale(e[(i+t)%5],k)),zero(4));
const action2=(x,t)=>x.reduce((v,k,i)=>add(v,scale(wedge(...I[i].map(j=>e[(j+t)%5])),k)),zero(6))
const one=[zero(4),zero(6),0],D=[zero(4),zero(6),1],v=[e[0],zero(6),0]
const mul=([a,b,i],[x,y,j])=>[add(a,action(x,i)),bar(add(add(b,action2(y,i)),scale(wedge(a,action(x,i)),3))),M(i+j)]
const prod=(...args)=>args.reduce(mul,one),p=(a,k)=>prod(...Array(M(k)).fill(a)),inv=a=>p(a,-1),comm=(a,b)=>prod(inv(a),inv(b),a,b)
const X=prod(v,inv(D)),U=[one,D,D,one,X],V=list.map(i=>prod(p(D,i),v,p(D,-i)))
const eq=(a,b=one)=>assert.deepEqual(a,b)
const raw=(s,B)=>[...s].reduce((a,c)=>mul(a,p(B[c.toLowerCase().charCodeAt(0)-97],c>'Z'?1:-1)),one)
for(let t of list){
 for(let z of [r,Z])eq(bar(action2(z,t)),zero(6))
 for(let i=0;i<625;i++){
 let x=[i%5,(i/5|0)%5,(i/25|0)%5,i/125|0]
 for(let w of E){let a=[x,w,t];eq(prod(a,a,a,a,a))}
 }}
let good=0,bad=0;
function norms(U,echo){
 const isZero=(a)=>a.flat(3).every(x=>!x);
 const row=(i)=>U.map((_,j)=>U[M(j+i)])
 const b=U.map((u,i)=>mul(u,inv(U[M(i+1)])))
 let n=0
 for(let k=1;k<=4;k++)for(let d=1;d<=4;d++)eq(prod(...list.map(i=>p(b[M(i*d)],k))));
 for(let i of list)for(let k=1;k<=4;k++)for(let j of [1,2,3,4])for(let d=1;d<=4;d++){
 let out=prod(...list.map(s=>mul(p(b[M(d*s)],k),p(b[M(d*s+i)],j))))
 if(!isZero(out)){
 if(echo&&n<6)console.log('failed norm',k,i,j,d,out);n++;bad++
 }else good++
 }
}
for(let s of list)for(let m of [1,2,3,4])for(let dir of [1,-1]){
 let b=i=>p(U[M(s+dir*i)],m),r=i=>inv(b(i)),f=(i,eps)=>prod(b(i-eps),r(i),b(i+eps))
 eq(comm(b(0),b(1)));eq(comm(f(0,1),f(2,-1)));eq(comm(f(0,-1),f(2,1)));
 let g=prod(b(3),b(2),r(0),b(2),r(4)),h=prod(b(1),b(2),r(3),r(4))
 eq(comm(g,h));norms(list.map(b),!s&&m===1&&dir===1)
}
console.log({good,bad})
for(let w of ['aBAAcdCEADCaD','aBBCBBdcEBAeD','aBcAeedeeCDbe','aCCBcEcAECDAe'])console.log(w,raw(w,V))
const base=U.map((u,i)=>mul(u,inv(U[M(i+1)])));
const mixed=prod(...list.map(i=>mul(base[M(-i)],p(base[M(1-i)],2))));
assert.deepEqual(mixed[0],[4,0,3,3]);
