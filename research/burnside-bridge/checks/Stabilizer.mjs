// checks/Stabilizer.mjs
import {readFileSync} from "node:fs"
import assert from "node:assert/strict"
const rows=JSON.parse(readFileSync(new URL("./HWW.json",import.meta.url),"utf8"))
const table=Array.from({length:35},()=>Array(35).fill([]))
for(const [[j,i],w] of rows)table[j][i]=w
function append(v,i){
  v[i]=(v[i]+1)%5
  let j=i+1
  while(j<=34&&(!v[j]||!table[j][i].length))j++
  if(j>34)return
  const t=v.slice()
  v.fill(0,j)
  for(;j<=34;j++)for(let r=0;r<t[j];r++){
    append(v,j)
    for(const z of table[j][i])append(v,z)
  }
}
function mul(...vs){
  const u=new Uint8Array(35),w=[]
  for(const v of vs)for(const i of v)append(u,i)
  for(let j=1;j<=34;j++)for(let i=0;i<u[j];i++)w.push(j)
  return w
}
const pow=(u,n)=>mul(...Array(n).fill(u)),inv=u=>pow(u,4)
const comm=(u,v)=>mul(inv(u),inv(v),u,v)
const brackets=(A,B)=>A.flatMap(u=>B.map(v=>comm(u,v)))
// Triangular row reduction with closure under commutators.
function basis(vs){
  const E=Array(35).fill(null)
  function add(w){
    while(w.length&&E[w[0]])w=mul(inv(E[w[0]]),w)
    if(!w.length)return
    E[w[0]]=w
    for(const r of E)if(r&&r!==w)add(comm(r,w))
  }
  vs.forEach(add)
  return E.filter(Boolean)
}
function normal(P,H){
 P=basis(P)
 for(;;){
   const Q=basis([...P,...brackets(P,H)])
   if(Q.length===P.length)return P
   P=Q
 }
}
const x=[1],y=[2],X=inv(x),Y=inv(y)
const val=w=>mul(...[...w].map(c=>({a:x,b:y,A:X,B:Y})[c]))
const V=['AAbABAbA','bAbAbbAAbbA','bbAbbABBAbABBA','BBABBABAbbABA','BABAABBAA'].map(val);
const slx=u=>u.map(g=>g[0]);
const H=basis(V),Vp=basis(V.map(g=>mul(inv(V[0]),g))),HD=basis(brackets(H,H));
console.log("H",slx(H), 'HD',HD.map(w=>w[0]), 'Vp',Vp.map(w=>w[0]));
const sl=u=>u.map(g=>g[0]);
const Lin=H.filter(g=>!sl(HD).includes(g[0]));
console.log("Lin",sl(Lin));
function red(w,A){let Q=Array(35).fill(null);for(let a of A)Q[a[0]]=a;
  while(w.length&&Q[w[0]])w=mul(inv(Q[w[0]]),w);return w}
const rest=Array.from({length:34},(_,i)=>i+1).filter(i=>!sl(H).includes(i));
let N=rest.map(i=>[i]);
let C=Array.from({length:35},()=> new Map());
function residual(g,h){let ma=C[g[0]],key=h.join(',');if(!ma.has(key))ma.set(key,red(comm(g,h),H));return ma.get(key);}
for(let i of rest){
 for(let g of Lin.slice().reverse()){
   let get=h=>residual(g,h).filter(j=>j===i).length;
   let pivot=N.slice().reverse().find(h=>get(h));if(!pivot)continue;
   console.log('killing',pivot[0],'at',i,'by',g[0]);
   let p=pow(pivot,[0,4,2,3,1][get(pivot)]);
   N=N.filter(h=>h!==pivot).map(h=>get(h)?mul(h,pow(p,get(h))):h);
   for(let h of N)assert(residual(g,h).every(k=>k>i));
 }
}
console.log("normalizer",N);
assert(N.every(h=>Lin.every(g=>!residual(g,h).length)));
assert.deepEqual(sl(N),[18,24,27,32,33]);
assert.deepEqual(sl(H),[2,5,8,10,14,17,20,22,26,28,31,34]);
assert.deepEqual(sl(HD),[8,14,17,22,26,28,31,34]);
assert(brackets(N,H).every(v=>!red(v,HD).length));
assert(brackets(N,N).every(v=>!v.length));
for(let t of N) console.log('commutator action',t[0], Lin.map(g=>comm(g,t).join(',')));
let Z=Array.from({length:33},(_,i)=>[i+2]);
for(let j of [29,23,18,13,12]){
  Z=normal(H,Z);console.log('normal closure',Z.length, sl(Z));assert.equal(Z.length,j);
  if(j===13){
    assert.equal(red([33],Z).length,0);
    assert(red([33],H).length);
    assert(H.every(g=>!comm(g,[33]).length));
  }
}
assert(sl(Z).every(i=>sl(H).includes(i)));
// Recursive ambient and internal commutator towers.
const gamma=[null,H,HD];
for(let j=3;j<=5;j++)gamma[j]=normal(brackets(gamma[j-1],H),H);
const inside=(A,C)=>A.every(g=>!red(g,C).length);
let ambient=Array.from({length:34},(_,i)=>[i+1]);
for(let i=1;i<=6;i++){
 const current=i===1 ? normal([comm(x,V[0]),comm(y,V[0])],[x,y])
                      : normal(brackets(ambient,[V[0]]),ambient);
 assert.equal(current.length,[34,32,28,20,12,4,0][i]);
 assert(inside(brackets(ambient,H),current));
 if(i>=3)assert(inside(gamma[i-1],current));
 console.log('Ambient',i,current.length,sl(current));
 ambient=current;
}
for(let t of [1,2]){
 let local=H;
 for(let j=2;j<=5;j++){
    const C=[V[0],V[t]];
    const A=basis([...local,...C]);
    local=normal(brackets(local,C),A);
    console.log('Internal',t,j-1,local.length,sl(local));
    assert.equal(local.length,[0,12,8,5,1,0][j]);
    assert(inside(gamma[j],local));
 }
}
