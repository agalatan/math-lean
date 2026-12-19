// codex-8e3d, #145. No direct weighted B40 identification.
// The lifting argument and the range of markings are in TEN.md.
import assert from 'node:assert/strict';
import {M,N,comm,conj,mul,inv,power,normal,flag,tail} from './alternatingRows.mjs';

const I=comm(comm(M,power(conj(M,N),2)),mul(power(N,3),M));
const one=power(M,0);
const prod=(...xs)=>xs.reduce(mul,one);
const field=[0,1,2,3,4];
const all=n=>n?all(n-1).flatMap(v=>field.map(i=>[...v,i])):[[]];
function basis(x,y){
  const c=comm(y,x),d=comm(c,x),e=comm(c,y);
  return [[x,y],[c],[d,e],[comm(d,x),comm(d,y),comm(e,y)],[comm(d,c),comm(e,c)]];
}
const P=basis(M,N),R=basis(inv(M),inv(N));
const start=[0,1,3,4,6,9,11,15,19,23,29];
let lower=normal([M,N]);
for(let i=1;i<=10;i++){
  assert.deepEqual(flag(lower),tail(start[i]));
  if(i<=5){
    // Basis lifts span this layer, checked successively by adding
    // them to the next lower central subgroup.
    assert.deepEqual(flag(normal([...P[i-1],...lower.slice(start[i+1]-start[i])])),flag(lower));
  }
  if(i<10)lower=normal(lower.flatMap(v=>[comm(v,M),comm(v,N)]));
}
const product=(v,row)=>prod(...row.map((x,i)=>power(x,v[i])));
const lift=(T,v,k)=>prod(product(v,P[k]),T,inv(product(v,R[k])));

// Return all solutions to rhs + sum cols[i] z_i = 0 over F_5.
function solve(cols,rhs){
  const a=rhs.map((x,j)=>[...cols.map(c=>(c[j]+5)%5),(5-x)%5]);
  let d=0;
  const free=[], piv=[];
  for(let i=0;i<cols.length;i++){
    const j=a.findIndex((v,k)=>k>=d&&v[i]);
    if(j<0){free.push(i);continue}
    [a[j],a[d]]=[a[d],a[j]];
    const r=a[d], scale=[0,1,3,2,4][r[i]];
    for(let k=i;k<r.length;k++)r[k]=r[k]*scale%5;
    for(let h=0;h<a.length;h++)if(h!==d){
      const x=a[h][i];
      for(let k=i;k<r.length;k++)a[h][k]=(a[h][k]+(5-x)*r[k])%5;
    }
    piv.push(i);d++;
  }
  if(a.slice(d).some(r=>r.at(-1)!==0))return [];
  return all(free.length).map(z=>{
    const v=Array(cols.length).fill(0);
    free.forEach((i,j)=>v[i]=z[j]);
    piv.forEach((i,j)=>v[i]=free.reduce((x,k)=>(x+(5-a[j][k])*v[k])%5,a[j].at(-1)));
    return v;
  });
}
for(const j of [2,3,4])for(const s of [1,2]){
  const L=(x,y)=>comm(x,mul(power(conj(x,y),5-j*s%5),power(conj(x,power(y,j)),s)));
  const delta=([x,y,w,z])=>mul(z,conj(L(x,y),w));
  let items=[];
  const counts=[];
  for(const [a,b,c,d] of all(4))if((a*d-b*c)%5)
    for(let k=1;k<=4;k++){
      const h=[lift(one,[a,b],0),lift(one,[c,d],0),one,power(I,k)];
      if(!delta(h).slice(1,9).some(Boolean))items.push(h);
    }
  for(const i of [5,6,8]){
    counts.push(items.length);
    // At 5 only vary w. At 6 and 8 lift x,y in degree i-3
    // and w in both degrees i-4 and i-3.
    const n=i===5?0:4,m=n+P[i-5].length,num=i===5?m:m+P[i-4].length;
    const stop=start[i===5?6:i+2];
    function extend([x,y,w,z]){
      const update=v=>[n?lift(x,v,i-4):x,n?lift(y,v.slice(2),i-4):y,
        prod(w,product(v.slice(n),P[i-5]),n?product(v.slice(m),P[i-4]):one),z];
      const err=h=>Array.from(delta(h).slice(start[i],stop));
      const b=err([x,y,w,z]);
      const cols=Array.from({length:num},(_,k)=>
        err(update(Array.from({length:num},(_,l)=>+(k===l)))).map((x,u)=>x-b[u]));
      return solve(cols,b).map(update);
    }
    items=items.flatMap(extend);
    for(const h of items)assert(!delta(h).slice(1,stop).some(Boolean));
  }
  counts.push(items.length);
  console.log(j,s,counts);
  assert.deepEqual(counts,[32,32,((j===2&&s===1)||(j===3&&s===2))?500:0,0]);
}
