// Burnside-Nielsen/Trace6.mjs
import assert from 'node:assert/strict';
const n = 6;
const X='1', Y='5'; // letters 1..4 = x, 5..8 = y, increasing powers
const sign = a => a < 5 ? 0 : 4;
const inverse = w => w.split('').reverse().map(c=>5+2*sign(c)-c).join('');
function mul(...seq){
 let r = '';
 for (const w of seq) for(const c of w){
  const k=sign(c), t = r.at(-1);
  if(!t || sign(t)!==k)r+=c;
  else {
   const s=(Number(t)+Number(c)-2*k)%5;
   r=r.slice(0,-1)+(s?s+k:'');
  }
 }
 return r;
}
function sub(w,x,y) {
 let r='';
 for (const c of w) r=mul(r,(c<5?x:y).repeat(c-sign(c)));
 return r;
}
const W=[''];
for(const u of W)if(u.length<n)for(const a of '12345678')
 if(!u||sign(a)!==sign(u.at(-1)))W.push(u+a);
function key(i,j,w) {
 const a=String(i)+j+w,b=String(j)+i+inverse(w);
 return a<b?a:b;
}
const v=[[0,'',1]],w=[[1,'',1]],Xinv=inverse(X),Yinv=inverse(Y);
const rows=[],labels=new Set();
function addRow(L) {
 const row=new Map();
 for(const [k,c] of L) {
  const d=(row.get(k)||0)+c;
  if (d)row.set(k,d);else row.delete(k);
 }
 for (const k of row.keys())labels.add(k);
 if (row.size)rows.push(row);
}
function gram(a,b,t='') {
 const row=[];
 for(const [i,p,s]of a) for(const[j,q,r]of b)
  row.push([key(i,j,mul(inverse(p),t,q)),s*r]);
 return row;
}
addRow([['00',1],['',-1]]);
addRow([['11',1],['',-1]]);
addRow([['01',2],['',1]]);
const relations=[ [...v,...w,[0,Yinv,-1],[1,Xinv,-1]] ];
for(const i of [0,1]) for(const a of [X,Y])
 relations.push(Array.from({length:5},(_,k)=>[i,mul(a.repeat(k)),1]));
for (const t of W) {
 for(const rel of relations)for(const b of [v,w])addRow(gram(rel,b,t));
 for(const [x,y,T] of [
  [Y,X,[w,v]],
  [X,mul(Y,Y),[[[0,Yinv,-1],[0,mul(Y,Y),-1]],w]],
  [X,mul(Y,X),[v,[[1,Xinv,1],[0,'',-1]]]]
 ]) {
  const u=sub(t,x,y);
  for(const i of [0,1])for(const j of [0,1])
   addRow([[key(i,j,t),-1],...gram(T[i],T[j],u)]);
 }
}
const order=[...labels].sort((a,b)=>a.length-b.length||(a<b?-1:a>b?1:0));
const code=new Map(order.map((a,i)=>[a,i]));
const pivots=[];
function gcd(a,b){ a=a<0n?-a:a; b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a; }
function clean(d) {
 let g=0n;
 for(const v of d.values()){g=gcd(g,v);if(g===1n)return;}
 if(g>1n)for(const [k,v]of d)d.set(k,v/g);
}
function cancel(d,e,k){
 const x=d.get(k),y=e.get(k),g=gcd(x,y),a=y/g,b=x/g;
 if(a!==1n)for(const [j,c]of d)d.set(j,c*a);
 for(const [j,c]of e){
  const h=(d.get(j)||0n)-b*c;
  if(h===0n)d.delete(j);else d.set(j,h);
 }
 clean(d);
}
function pivot(row) {
 let r=new Map([...row].map(([k,v])=>[code.get(k),BigInt(v)]));
 while (r.size){
  let k=0;
  for(const i of r.keys()) if (i>k) k=i;
  assert(k>0);
  const p=pivots[k];
  if(!p){clean(r); pivots[k]=r;return;}
  if(r.size+2<p.size)pivots[k]=new Map(r);
  cancel(r,p,k);
 }
}
for(const row of rows.sort((a,b)=>a.size-b.size))pivot(row);
const refs=[];
for(let j=1;j<order.length;j++){
 if(order[j].length>n+2)break;
 const r=pivots[j];
 if(!r){refs.push(j);continue;}
 for(const k of [...r.keys()])if(k!==j && pivots[k])cancel(r,pivots[k],k);
}
console.log('words',W.length,'rows',rows.length,'columns',labels.size,'parameters',refs.length);
function rational(r) {
 return [r.get(-1),...[0,...refs].map(i=>r.get(i)||0n)];
}
function form(j) {
 if(!pivots[j])return rational(new Map([[-1,1n],[j,1n]]));
 const r=new Map(pivots[j]);
 for(const k of r.keys())assert(k===0||k===j||!pivots[k]);
 r.set(-1,-r.get(j));r.delete(j);return rational(r);
}
// Keep one coefficient for each distinct image under the degree-five
// Magnus map into the units of the truncated algebra over F_5.
function code5(w){
 const a=Array(64).fill(0);a[1]=1;
 for(const c of w)for(let k=0;k<c-sign(c);k++)
  for(let i=31;i>=1;i--){
   const j=2*i+(c>4?1:0);
   a[j]=(a[j]+a[i])%5;
  }
 const lead=Array(6);
 for(let k=32;k<64;k++){
  const j=(k-32).toString(2).split("1").length-1;
  lead[j] ??= a[k];
  a[k]=(a[k]+5-lead[j])%5;
 }
 return a.slice(2).join('');
}
const seen=new Map();
for(const g of W)for(const t of [g]) {
 // The diagonal moment for v is unchanged by x->x^a and y->yx^k.
 for(const x of ['1','2','3','4'])for(const b of ['','1','2','3','4']){
  for(const s of [sub(t,x,Y+b), sub(sub(t,x,Y+b),"518","8")]) {
  const h=code5(s);
  if(!seen.has(h))seen.set(h,code.get(key(0,0,g)));
  }
 }
}
for(const j of seen.values())assert(Number.isInteger(j)&&j>0&&order[j].length<=n+2);
const count=new Map();
for(const j of seen.values())count.set(j,(count.get(j)||0)+1);
console.log('seen',seen.size,'forms',count.size);
let den=1n;
for(const j of count.keys()){
 const a=form(j)[0];den=den*a/gcd(den,a);
}
const d=1+refs.length;
const gramM=Array.from({length:d},()=>Array(d).fill(0n));
for(const [j,weight]of count){
 const [a,...r]=form(j),b=den/a,c=BigInt(weight)*b*b;
 for(let i=0;i<d;i++)if(r[i])for(let k=0;k<d;k++)if(r[k])
  gramM[i][k]+=c*r[i]*r[k];
}
// Fraction-free Schur complements, eliminating the unknown moments.
let m=gramM,scale=den*den;
for(let j=d-1;j>0;j--){
 let a=m[j][j];
 assert(a>=0n);
 if(!a){assert(m[j].slice(0,j+1).every(v=>v===0n));continue;}
 scale*=a;
 let g=scale;
 for(let i=0;i<j;i++)for(let k=0;k<j;k++){
  m[i][k]=m[i][k]*a-m[i][j]*m[j][k];
  g=gcd(g,m[i][k]);
 }
 scale/=g;
 for(let i=0;i<j;i++)for(let k=0;k<j;k++)m[i][k]/=g;
}
let g=gcd(m[0][0],scale);
console.log('energy',m[0][0]/g,scale/g,'beta <=',Number(scale/g)/Number(m[0][0]/g));
assert.equal(W.length,10921);
assert.equal(rows.length,239917);
assert.equal(labels.size,127421);
assert.equal(refs.length,1057);
assert.equal(seen.size,66209);
assert.equal(count.size,1507);
assert(m[0][0]*10000000n>1368641220n*scale);
assert(scale*1000000n<7307n*m[0][0]);
