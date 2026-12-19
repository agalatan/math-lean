// checks/Orbit.mjs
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
const I=[0,1,2,3,4],m=i=>(i%5+5)%5,con=(g,x)=>mul(inv(x),g,x),b0=i=>con(y,pow(x,m(i))),[a,b,c,d,e]=[-1,0,1,2,3].map(b0)
const z=I.map(i=>con(mul(d,e),pow(d,m(-i)))),u=I.map(i=>con(b,pow(c,i))),v=I.map(i=>mul(pow(c,m(-i)),pow(b,m(-i)),a,pow(b,m(i-1)),pow(c,m(i+1))))
const p=I.map(i=>mul(u[i],v[i],u[m(i+1)])),q=con(d,c),r=mul(q,p[0],q)
for(let i of I){
 assert.deepEqual(v[i],mul(inv(z[i]),pow(u[m(i+1)],3)))
 assert.deepEqual(p[i],con(inv(z[m(i-1)]),c))
 assert.deepEqual(con(v[i],q),con(v[m(i+1)],inv(p[i])))
 assert.deepEqual(con(p[i],q),p[m(i-1)])
 assert.deepEqual(v[i],con(v[0],mul(pow(r,i),pow(q,m(-i)))))
}
const gens=[a,b,c,d,e],N=normal([v[0]],gens),H=basis(v),N2=basis(brackets(N,N));
function reduce(w,B){
 const z=[];for(let h of B){
 let i=0;while(w.length&&w[0]===h[0]){w=mul(inv(h),w);i++;}z.push(i);
 }return [z,w];
}
const inside=(V,B)=>V.every(w=>reduce(w,B)[1].length===0);
function ranks(V){
 const r=[];for(let A=basis(V);A.length;){let B=normal(brackets(A,V),V);r.push(A.length-B.length);A=B}return r
}
assert.equal(N.length,29);assert(inside(H,N));assert.equal(N2.length,20);
assert.deepEqual(ranks(N),[9,8,8,4]);
assert.deepEqual(ranks(v),[4,3,4,1]);
assert.deepEqual(ranks([a,b]),[2,1,2,3,2,4]);
const F=N.filter(t=>!N2.some(z=>z[0]===t[0]));
const B=[...N2,...F].sort((a,b)=>a[0]-b[0]);
const coords=w=>{let [z,r]=reduce(w,B);assert.equal(r.length,0);return z.filter((_,i)=>F.includes(B[i]))}
const ms=gens.map(t=>F.map(h=>coords(con(h,t))));
const dot=(v,M)=>v.map((_,j)=>M.reduce((s,h,i)=>s+h[j]*v[i],0)%5);
function span(V){
 let Q=V.map(w=>w.slice()),n=0;
 for(let i=0;i<9;i++){
 let h=Q.findIndex((z,j)=>j>=n&&z[i]);if(h<0)continue;
 [Q[n],Q[h]]=[Q[h],Q[n]];const q=Q[n]=Q[n].map(t=>t*[0,1,3,2,4][Q[n][i]]%5);
 for(let j=0;j<Q.length;j++)if(j!==n&&Q[j][i])Q[j]=Q[j].map((t,k)=>(t+25-Q[j][i]*q[k])%5);
 n++;
 }return Q.slice(0,n)
}
const orbit=[span(v.map(coords))],seen=new Set([orbit[0].flat().join('')]);
for(let A of orbit)for(let m of ms){
 const Z=span(A.map(w=>dot(w,m))),s=Z.flat().join('');if(!seen.has(s)){orbit.push(Z);seen.add(s)}
}
const V=orbit[0];
console.log('size of orbit',orbit.length,'first plane',V);
const pairs=orbit.map(A=>span([...V,...A]));
const h={};for(const R of pairs)h[R.length]=(h[R.length]||0)+1;console.log(h);
let max=0;for(let W of pairs)if(W.length+3>max) for(let A of orbit)max=Math.max(max,span([...W,...A]).length);
console.log('triple rank at most',max);
let witness;
outer:for(let i=1;i<125;i++)for(let j=i+1;j<125;j++){
 let U=span([...pairs[i],...orbit[j]]);
 if(U.length<7)continue;
 for(let k=j+1;k<125;k++)if(span([...U,...orbit[k]]).length===9){witness=[i,j,k];break outer}
}
console.log('witness',witness)
assert.equal(orbit.length,125);assert.deepEqual(h,{3:1,4:4,5:120});assert.equal(witness,undefined);assert.equal(max,7);
const mm=(A,B)=>A.map(w=>dot(w,B)),id=F.map((_,i)=>F.map((_,j)=>Number(i===j)));
const G=[id],keys=new Set([id.flat().join('')]),names=[''];let ii=0;
for(const A of G){
 for(let j=0;j<5;j++){let Z=mm(A,ms[j]),s=Z.flat().join('');if(!keys.has(s)){names.push(names[ii]+'abcde'[j]);G.push(Z);keys.add(s)}}ii++
}
let tally={},top=0;for(let i=0;i<G.length;i++){
 let X=V,W=[];
 for(let j=0;j<5;j++){W.push(...X);X=mm(X,G[i])}
 let k=span(W).length;tally[k]=(tally[k]||0)+1;
 if(k>top)console.log('cyclic span',top=k,names[i]);
}
console.log('group',G.length,tally);
assert.equal(G.length,625);assert.deepEqual(tally,{3:5,4:20,6:600});
const val9=w=>mul(...[...w].map(t=>t<'a'?inv(gens['abcde'.indexOf(t.toLowerCase())]):gens['abcde'.indexOf(t)]));
const nine='aBc Bca BaBcb caB BBcab cBa Bac eacBE BcBab'.split(' ').map(val9);
assert.equal(span(nine.map(coords)).length,9);
for(let k of [1,2,3,4]){
 const h=mul(a,pow(b,k)),j=mul(pow(b,k),a),w=mul(h,inv(j)),u=con(w,h);
 const l=mul(w,inv(u)),l1=con(l,h);
 if(k===4){assert.deepEqual(w,mul(nine[0],inv(nine[6])));assert.deepEqual(u,mul(inv(nine[5]),nine[3]));}
 assert.deepEqual(ranks([w,u]),[2,1]); assert.deepEqual(ranks([l,l1]),[2]); assert.equal(span([coords(l),coords(l1)]).length,1);
}
const w0=mul(nine[0],inv(nine[6])), r0=mul(inv(nine[5]),nine[3]),t0=mul(w0,inv(r0));
assert.equal(ranks(gens).length,6);
assert.equal(basis(gens).length,33);
assert.equal(basis([...N,...brackets(gens,gens)]).length,30);
assert(inside(brackets(brackets(gens,gens),gens),N));
const L=normal(brackets(N,[t0]),N);
assert.equal(L.length,9);assert.equal(basis(brackets(L,L)).length,0);
assert.equal(basis(brackets(L,[t0])).length,0);
assert.deepEqual(ranks([t0,w0]),[2,1]);
assert.deepEqual(ranks([t0,con(t0,w0)]),[2]);
assert.deepEqual(ranks([a,b,c]),[3,3,8,8,5,4]);
assert.equal(closureSize(),29);
function closureSize(){
 return basis([[],c,inv(mul(c,c)),inv(q),inv(mul(q,q))].flatMap(h=>v.map(t=>con(t,h)))).length;
}
console.log('All subgroup tests passed');
