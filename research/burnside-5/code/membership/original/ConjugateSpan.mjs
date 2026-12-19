// Burnside-Membership/ConjugateSpan.mjs
// All finite-image calculations use the supplied power-commutator table of R.
import assert from 'node:assert/strict';
const {mul,power,inv,bracket}=await import(process.argv[2]||'./Pair.mjs');
const x=[1],y=[2],conj=(a,b)=>mul(inv(b),a,b);
const u=x,v=conj(x,y),s=conj(x,power(y,2)),c=conj(u,s),d=conj(v,s);
const J=[u,v,c,d];
// Compute a triangular basis for the normal closure in J of the input.
// Every inserted pivot lies in the normal closure. Conversely, closure
// under pair brackets makes ordered pivot products a subgroup, and
// closure under conjugation by J's generators makes it normal.
function normal(label,sources,n,J){
 const pivots=[];
 function reduce(w,insert=false){
  while(w.length){
   const i=w[0];
   if(!pivots[i]){
    if(!insert)return w;
    const a=w.filter(j=>j===i).length;
    pivots[i]=power(w,[0,1,3,2,4][a]);
    assert.equal(pivots[i][0],i);
    assert.equal(pivots[i].filter(j=>j===i).length,1);
    return w;
   }
   w=mul(w,inv(pivots[i]));
  }
  return [];
 }
 for(const v of sources)reduce(v,true);
 for(;;){
  const before=pivots.filter(Boolean);
  for(const a of before)for(const b of [...before.filter(v=>v[0]<a[0]),...J])reduce(bracket(a,b),true);
  if(before.length===pivots.filter(Boolean).length)break;
 }
 const list=pivots.filter(Boolean);
 assert.equal(list.length,n);
 for(const a of list)for(const b of [...list,...J]){
  const h=bracket(a,b);
  if(list.includes(b))assert(!h.length||h[0]>Math.max(a[0],b[0]));
  assert.deepEqual(reduce(h),[]);
 }
 for(const g of sources)assert.deepEqual(reduce(g),[]);
 console.log(label,n,list.map(v=>v[0]).join(','));
 return list;
}
const A=[u,v],C=[c,d];

const N=normal('N',A,26,J);
const D=normal('Derived of N',N.flatMap(a=>N.filter(b=>b[0]<a[0]).map(b=>bracket(a,b))),20,N);
const E=N.filter(a=>!D.some(b=>b[0]===a[0]));
assert.deepEqual(E.map(a=>a[0]),[1,3,12,13,17,18]);
function vector(g){
 const r=E.map(()=>0);
 for(const a of [...D,...E].sort((a,b)=>a[0]-b[0])){
   const j=g.filter(v=>v===a[0]).length;
   if(!j)continue;
   if(E.includes(a))r[E.indexOf(a)]=j;
   g=mul(g,power(a,5-j));
 }
 assert(!g.length);
 return r;
}
const planes=[];
for(let i=0;i<5;i++)for(let j=0;j<5;j++){
 const h=mul(power(c,i),power(d,j));
 planes.push(A.map(a=>vector(conj(a,h))));
}
function rank(K){
 const B=[];let n=0;
 for(const v of K.flatMap(i=>planes[i])){
  let w=v;
  for(let i=0;i<w.length;i++)if(w[i]){
   if(!B[i]){const k=[0,1,3,2,4][w[i]];B[i]=w.map(x=>k*x%5);n++;break;}
   w=w.map((x,j)=>(x+(5-w[i])*B[i][j])%5);
  }
 }
 return n;
}

assert.equal(rank([0,5,1]),6);
for(let i=0;i<5;i++)for(let j=0;j<5;j++)for(let r=0;r<2;r++)for(let k=0;k<6;k++){
  const t=planes[0][r][k];
  assert.equal(planes[i*5+j][r][k],(50+t+i*(planes[5][r][k]-t)+j*(planes[1][r][k]-t))%5);
}
console.log('Affine basis at 00, 10, 01', [planes[0],planes[5],planes[1]]);
const first=mul(c,d,inv(c),inv(d))
const second=mul(inv(first),inv(conj(first,inv(c))))
for(const h of [first,second,mul(first,first,second)])console.log('Mixed operand in N abelianization',vector(h))
for(const i of [0,1,2,3,4])for(const j of [0,1,2,3,4]){
 const h=mul(power(c,i),power(d,j))
 for(const z of [first,second])assert.deepEqual(vector(conj(z,h)),vector(z))
}
assert.deepEqual(vector(first),[0,0,1,2,4,1])
assert.deepEqual(vector(second),[0,0,3,1,2,3])
// Both layers of the comparison quotient, computed separately in R and A_R.
function series(label,B,orders,derOrder){
 let K=normal(label,B,orders[0],B),derived
 for(let i=1;i<orders.length;i++){
    K=normal(label+' gamma '+(i+1),K.flatMap(a=>B.map(b=>bracket(a,b))),orders[i],B)
    if(i===1)derived=K
 }
 normal(label+' second derived',derived.flatMap((a,k)=>derived.slice(0,k).map(b=>bracket(a,b))),derOrder,B)
}
series('R',[x,y],[34,32,31,29,26,24,20],26)
series('A_R',A,[14,12,11,9,6,4,0],6)
