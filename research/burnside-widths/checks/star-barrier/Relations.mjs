// Relations.mjs
import assert from "node:assert/strict";
import { readFileSync,writeFileSync } from "node:fs";
const n=34, N=595;
const T=Array.from({length:n+1},()=>Array.from({length:n+1},()=>[]));
for(const [[j,i],w] of JSON.parse(readFileSync(new URL("./HWW.json",import.meta.url)))) {
  assert(i>0&&i<j&&j<=n&&w.every(k=>k>j&&k<=n));
  T[j][i]=w;
}
const slot=(i,j)=>i*(i-1)/2+j-1;
const zero=()=>new Float64Array(N);
const one=()=>new Uint8Array(35);
const mod=x=>(x%5+5)%5;
const rows=Array(N);
function reduce(v,insert=false){
 for(let i=0;i<N;i++)if(v[i]=mod(v[i])){
   const u=rows[i];
   if(u){const c=v[i];for(let j=i;j<N;j++)v[j]-=c*u[j];}
   else if(insert){
     const c=[0,1,3,2,4][v[i]];
     for(let j=i;j<N;j++)v[j]=mod(c*v[j]);
     rows[i]=v;
     return i;
   }
 }
 return -1;
}
let u=zero();
function append(v,i){
 if(++v[i]===5){v[i]=0;u[slot(i,i)]++;}
 let j=i+1;
 for(;j<=n;j++)if(v[j]){
   u[slot(j,i)]+=v[j];if(T[j][i].length)break;
 }
 if(j>n)return;
 const t=v.slice();v.fill(0,j);
 for(;j<=n;j++)if(t[j]){
    for(let k=0;k<t[j];k++){
      append(v,j);
      for(const h of T[j][i])append(v,h);
    }
    if(j<n)u[slot(j+1,i)]+=t[j+1];
 }else if(j<n)u[slot(j+1,i)]+=t[j+1];
}
function collect(w){
 const v=one();u=zero();for(const i of w)append(v,i);for(let t of u)assert(t<1e12);return v;
}
function compare(a,s,b,t){
 const v=collect(a);u[s]++;const l=u;
 const w=collect(b);u[t]++;assert.deepEqual(v,w);
 for(let i=0;i<N;i++)l[i]-=u[i];
 reduce(l,true);
}
const power=(i,k)=>Array(k).fill(i);
const defined=new Set();
for(let j=2;j<=n;j++)for(let i=1;i<j;i++){
 const h=T[j][i],s=slot(j,i);
 if(h.length===1&&!defined.has(h[0])){
   defined.add(h[0]);const a=zero();a[s]=1;reduce(a,true);
 }
}
console.log("definitions",defined.size);
for(let j=2;j<=n;j++)for(let i=1;i<j;i++){
 const h=T[j][i],s=slot(j,i);
 compare([i,j,...h,...power(i,4)],s,[j],slot(i,i));
 compare([...power(j,4),i,j,...h],s,[i],slot(j,j));
 for(let k=j+1;k<=n;k++)
  compare([j,k,...T[k][j],i],slot(k,j),[k,i,j,...h],s);
}
const free=Array.from({length:N},(_,i)=>i).filter(i=>!rows[i]);
console.log("dimension",free.length);
function encode(w){
 const a=[];let x=0,y=0;
 for(const c of w){
  if(c==="x")a.push(1);
  else if(c==="y")a.push(2);
  else if(c==="X"){x++;a.push(1,1,1,1);}
  else{assert.equal(c,"Y"); y++;a.push(2,2,2,2);}
 }
 const v=collect(a);assert.deepEqual(v,one(),w);
 u[slot(1,1)]-=x;u[slot(2,2)]-=y;
 reduce(u);
 return free.map(i=>u[i]);
}
const exceptions=new Set([
 "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB",
 "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB",
 "aabAABaBBabAbbABababABABaBabAbABabbabABBAB",
 "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
]);
const roots='X Y Xy XY XXy XXY Xyy XYY XXyy XXYY XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY XYxyXy XYxYxyy'.split(' ');
const dict={a:'x',b:'y',A:'X',B:'Y'};
const ex=[...exceptions].map(w=>[...w].map(c=>dict[c]).join(''));
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const piv=[];
const plus=(a,b,k)=>a.map((u,j)=>mod(u+b[j]*k));
for(let i=0;i<33;i++){
 let a=[...encode(roots[i].repeat(5)),...seq(33,j=>Number(i===j))];
 for(let j=0;j<33;j++)if(a[j]){
   if(!piv[j]){piv[j]=a.map(t=>t*[0,1,3,2,4][a[j]]%5);break;}
   a=plus(a,piv[j],5-a[j]);
 }
}
assert.equal(piv.filter(Boolean).length,33);
function coords(s){
 let a=[...encode(s),...Array(33).fill(0)];
 for(let j=0;j<33;j++)a=plus(a,piv[j],5-a[j]);
 return a.slice(33).map(t=>mod(-t));
}
const char=z=>{reduce(z);let a=[...free.map(i=>z[i]),...Array(33).fill(0)];for(let j=0;j<33;j++)a=plus(a,piv[j],5-a[j]);return a.slice(-33).map(t=>mod(-t))};
const slots=seq(N,i=>{let v=zero();v[i]=1;return char(v)});
function mul(a,b){let v=a.x.slice();u=zero(); for(let j=1;j<=34;j++)for(let k=0;k<b.x[j];k++)append(v,j);
let h=plus(a.h,b.h,1);
for(let i=0;i<N;i++)if(u[i]%5)h=plus(h,slots[i],u[i]%5);
return {x:v,h}}
function pc(s,h=Array(33).fill(0)){return {x:Uint8Array.from([0,...s.split('').map(Number)]),h}}
const id={x:one(),h:Array(33).fill(0)},pow=(a,i)=>Array(i).fill(a).reduce(mul,id),inv=a=>pow(a,24),br=(a,b)=>mul(inv(mul(b,a)),mul(a,b));
const decode=s=>{let v=collect([...s].flatMap(c=>Array(c<'a'?4:1).fill(c.toLowerCase()==='a'?1:2)));return {x:v,h:char(u)}};
const VS=['AAbABAbA','bAbAbbAAbbA','bbAbbABBAbABBA','BBABBABAbbABA','BABAABBAA'].map(decode);
const G=[null,...VS.slice(0,4),...seq(3,i=>br(VS[i],VS[i+1])),...['0000000000000300410244022304343444','0000000000000000000001000030022403','0000000000000000000000000000001034','0000000000000000000000000000000001'].map(s=>pc(s))];
G.splice(10,0,pc('0000000000000000000000000001004044'));
for(let k=8;k<=12;k++)G[k]=mul(mul(decode("aa"),G[k]),decode("AA"));
const R=Array.from({length:13},()=>Array.from({length:13},()=>[]));let W;
for(let s of readFileSync('orbit.txt','utf8').trim().split('\n')){
 const [_,name,ii,jj,tail]=s.match(/^([TW])\[(\d+)\](?:\[(\d+)\])?=\{([\d,]+)\};$/);
 const h=tail.split(',').map(Number);if(name==='W')W=h;else R[ii][jj]=h;
}
const ev=d=>d.map(i=>G[i]).reduce(mul,id),two=(a,b)=>{assert.deepEqual(a.x,b.x);return plus(a.h,b.h,4)};
const rows2=[];
for(let j=1;j<=12;j++){
  rows2.push([...Array(9).fill(0),...two(pow(G[j],5),id)]);
  for(let i=1;i<j;i++){
   let l=R[j][i],w=two(br(G[j],G[i]),ev(l));
   let z=seq(8,i=>l.filter(h=>h===i+5).length%5);
   let area=(i===1&&j===2?3:i===3&&j===4?2:0);
   rows2.push([...z,area,...w]);
  }
}

rows2.push([...Array(9).fill(0),...two(VS[4],ev(W))]);

const lambda=[3,0,2,3,2,3,2,4,1];
for(let r of rows2){
 const z=mod(lambda.reduce((s,t,i)=>s+t*r[i],0));
 assert.deepEqual(r.slice(-2),[z,3*z%5]);
}
assert.equal(rows2.length,79);
const words=JSON.parse(readFileSync('start.json')),E=[];
function area(w){
 let v=[0,0,0,0],z=0;
 for(let c of w){
  const k=c.toLowerCase().charCodeAt()-97,sg=c<'a'?-1:1;
  let t=v.map((_,j)=>sg*((j===k)-(k===4)));
  z+=v[0]*t[1]-v[1]*t[0]-v[2]*t[3]+v[3]*t[2];
  v=v.map((x,j)=>x+t[j]);
 }
 assert(v.every(t=>mod(t)===0));return mod(z)
}
for(let [i,w] of [...words.map(v=>v.w),...['aBcaDCaECCDcda', 'aCBEaaDEDeCdca', 'aCBaCEaCDcEcae', 'aBBeeBCAeBceeB', 'aBCecBEbEAbAea']].entries()){
 let a=[...w].map(c=>{let k=c.toLowerCase().charCodeAt()-97;return c<'a'?inv(VS[k]):VS[k]}).reduce(mul,id);
 assert.deepEqual(a.x,id.x);
 let z=area(w);if(i<4||i>=8)assert(z);
 assert.deepEqual(a.h.slice(-2),[z,3*z%5]);console.log(w,'delta',z);
 if(i<4){
 let v=coords([...words[i].u].map(c=>dict[c]).join(''));
 assert.deepEqual(v.slice(2),a.h.slice(2));E.push(v);
 }
}
writeFileSync("Relations.json",JSON.stringify({rows2,E}));
const signinv=s=>[...s].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('');
function canon(s){let best=s;for(let t of [s,signinv(s)])for(let k=0;k<t.length;k++){let v=t.slice(k)+t.slice(0,k);if(v<best)best=v}return best}
let classes=new Map();
function enumroots(s,d){
 if(d>0&&d%2===0&&(d<=4||s.length<=6))classes.set(canon(s),d);
 if(d===6||d===4&&s.length>4||d===5&&s.length>5)return;
 for(let l of [1,2,-1,-2])enumroots(s+((d%2?'y':'x')[l>0?'toLowerCase':'toUpperCase']()).repeat(Math.abs(l)),d+1);
}
enumroots('',0);
for(let [s,d] of classes){
 let c=coords(s.repeat(5)).slice(-2);
 assert.equal(c[1],0);
 if(s.length<=6)assert.equal(c[1],0)
}
console.log('mixed classes',classes.size,'short',Array.from(classes.keys()).filter(s=>s.length<=6).length)
console.log('long witness',coords('XYXyXyy'.repeat(5)).slice(-2))
assert.deepEqual(coords('XYXyXyy'.repeat(5)).slice(-2),[1,3]);
for(let a of ['x','y'])assert.deepEqual(coords(a.repeat(5)).slice(-2),[0,0]);
assert.equal(classes.size,88);
function evalPC(w){
 const v=collect(w);assert.deepEqual(v,one());
 reduce(u);
 let a=[...free.map(i=>u[i]),...Array(33).fill(0)];
 for(let j=0;j<33;j++)a=plus(a,piv[j],5-a[j]);
 return a.slice(33).map(t=>mod(-t));
}
function action(x,y){
 const inv=w=>w.slice().reverse().flatMap(k=>Array(4).fill(k));
 const dict={x,y,X:inv(x),Y:inv(y)};
 return roots.map(w=>{
   const a=[...w].flatMap(c=>dict[c]);
   return evalPC(Array(5).fill(a).flat());
 });
}

const deep=[];
for(let i=3;i<=34;i++){
 const a=zero();a[slot(i,i)]=1;reduce(a);
 let v=[...free.map(k=>a[k]),...Array(33).fill(0)];
 for(let j=0;j<33;j++)v=plus(v,piv[j],5-v[j]);
 deep.push(v.slice(33).map(t=>mod(-t)));
}
for(const v of deep.slice(1))assert(v.every(t=>!t));
const generators=[[[1],[1,2]],[[2],[1]],[[1,1],[2]]];
for(let i=3;i<=34;i++)generators.push([[1,i],[2]],[[1],[2,i]]);
const Matrix=generators.map(([x,y])=>action(x,y));
const mats=[Matrix[0],Matrix[1],action([1,1,1,1],[2])];
writeFileSync('Actions.json',JSON.stringify({Matrix,mats,roots,deep}));
