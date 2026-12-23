// Local research replay. Node 20+, no external packages.
import {readFileSync} from "node:fs"
import {resolve} from "node:path"
import assert from "node:assert/strict"
const source=JSON.parse(readFileSync(resolve(process.argv[2],"research/burnside-pentagon/hww.json")))
const table=Object.fromEntries(source.map(([[j,i],w])=>[j+","+i,w]))
const signatures="1114 1141 1124 1241 1421 1142 1134 1244 1431 1143 1213 2131 1242 2124 2223 2232 11 12 13 14 21 22 23 24".split(" ")
const J1="aabAABaBBabAbbABababABABaBabAbABabbabABBAB"
const J2="aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
const make=(d)=>Array.from({length:d+1},(_,i)=>Array.from({length:d+1},(_,j)=>table[j+","+i]||[]))
// Each round computes arbitrary elementary central extensions with fixed marked laws.
// New coordinates from this round are appended to table in place.
function lift(d,expected){
const h=make(d)
for(let i=1;i<=d;i++)for(let j=i;j<=d;j++)assert(h[i][j].every(k=>k>j&&k<=d))
assert.deepEqual([h[1][1],h[2][2]],[[],[]])
const N=d*(d+1)/2,index=(i,j)=>j*(j-1)/2+i-1,zero=()=>new Uint8Array(N);
function collect(w,initial){
 const g=new Uint8Array(d+1),t=zero();
 function add(i,j,r=1){let l=index(i,j);t[l]=(t[l]+r)%5;}
 function letter(i){let start=d+1;for(let j=d;j>i;j--)if(g[j]){add(i,j,g[j]);if(h[i][j].length)start=j;}
 let power=++g[i]===5;
 if(power){g[i]=0;add(i,i);if(h[i][i].length)start=i+1;}
 if(start===d+1)return;let last=g.slice(start);g.fill(0,start);
 if(power)for(let k of h[i][i])letter(k);
 for(let j=start;j<=d;j++)for(let r=0;r<last[j-start];r++){letter(j);for(let t of h[i][j])letter(t);}}
 if(initial)add(...initial);
 for(let i of w)letter(i);return [g,t];
}

// Gaussian elimination over F_5 on the central tail symbols.
let rows=[],rank=0;
function reduce(v,ins=false){
 for(let i=0;i<N;i++)if(v[i]){
   if(!rows[i]){
    if(ins){let k=[0,1,3,2,4][v[i]],p=[];for(let j=i;j<N;j++)if(v[j])p.push(j,k*v[j]%5);rows[i]=p;rank++;}
    return i;
   }
   let p=rows[i],f=5-v[i];for(let j=0;j<p.length;j+=2)v[p[j]]=(v[p[j]]+f*p[j+1])%5;
 }
 return -1;
}
const insert=v=>reduce(v,true),kill=(i,j)=>{let v=zero();v[index(i,j)]=1;insert(v)};
kill(1,1);kill(2,2);
let gauge=[],gauss=[];
for(let i=1;i<=d;i++)for(let j=i;j<=d;j++){
 let t=new Uint8Array(d+1);
 for(let k of h[i][j])t[k]=(t[k]+1)%5;
 for(let k=3;k<=d;k++)if(t[k]){
  if(!gauss[k]){
   let a=[0,1,3,2,4][t[k]];gauss[k]=t.map(f=>f*a%5);gauge.push([i,j]);kill(i,j);break;}
  let f=5-t[k];for(let l=k;l<=d;l++)t[l]=(t[l]+f*gauss[k][l])%5;
 }
}
assert.equal(gauge.length,d-2)
let totals=0;
function compare([g,a],[l,b]){
 assert.deepEqual(g,l);totals++;for(let i=0;i<N;i++)a[i]=(a[i]+5-b[i])%5;insert(a);}
for(let i=1;i<=d;i++){
 if(h[i][i].length)compare(collect([i,...h[i][i]]),collect([...h[i][i],i]));
 for(let j=i+1;j<=d;j++){
 compare(collect([j,...h[i][i]],[i,i]),collect([i,j,...h[i][j],i,i,i,i],[i,j]));
 compare(collect([...h[j][j],i],[j,j]),collect([j,j,j,j,i,j,...h[i][j]],[i,j]));
 for(let k=j+1;k<=d;k++)compare(collect([j,k,...h[j][k],i],[j,k]),collect([k,i,j,...h[i][j]],[i,j]));}}

const unmarked=N-rank
const inv=w=>[...w].reverse().join("").replace(/[abAB]/g,s=>s===s.toLowerCase()?s.toUpperCase():s.toLowerCase());
const pw=(w,i)=>i<0?inv(w).repeat(-i):w.repeat(i);
const bracket=(u,v)=>inv(u)+inv(v)+u+v;
const z=Array.from({length:5},(_,i)=>pw("Aba",-i)+pw("b",-i)+"abA"+pw("b",i-1)+pw("Aba",i+1));

// Reduce signed inputs in C5*C5, allowed by the two power constraints.
const word=w=>{
 let stack=[]
 for(let c of w){let i="aA".includes(c)?1:2, n=c===c.toLowerCase()?1:4
  if(stack.at(-1)?.[0]===i)n=(n+stack.pop()[1])%5
  if(n)stack.push([i,n])
 }
 return stack.flatMap(([i,n])=>Array(n).fill(i))
}
function impose(w){let [g,t]=collect(word(w));assert(!g.some(Boolean),w);insert(t)}
for(let r of signatures)impose([...r].map((c,i)=>("ab"[i%2]).repeat(Number(c))).join("").repeat(5))
const dims=[unmarked,N-rank]
for(let k of [1,4])impose(z.map((_,i)=>z[(i*k)%5]).join(""))
for(let v of z)impose(v.repeat(5))
dims.push(N-rank)
impose(J1);dims.push(N-rank)

console.log("Base log order",d,"overlaps",totals,"successive dimensions",dims.join(","))
assert.deepEqual(dims,expected)
if(N-rank){
 let free=Array.from({length:N},(_,i)=>i).filter(i=>!rows[i]),r=free.length,red=[];
 for(let i=N-1;i>=0;i--){let a=red[i]=new Uint8Array(r),p=rows[i];if(!p){a[free.indexOf(i)]=1;continue;}
  for(let j=2;j<p.length;j+=2)for(let k=0;k<r;k++)a[k]=(a[k]+(5-p[j+1])*red[p[j]][k])%5;
 }
 for(let i=1;i<=d;i++)for(let j=i;j<=d;j++){
  const t=red[index(i,j)];if(!t.some(Boolean))continue;
  table[j+","+i]=h[i][j].concat(...Array.from(t).map((w,k)=>Array(w).fill(d+1+k)));
 }
}
}
for(const [d,expected] of [
 [34,[31,11,10,9]], [43,[24,4,3,2]], [45,[26,6,5,4]],
 [49,[25,3,2,1]], [50,[26,4,3,2]], [52,[24,2,1,0]]
]) lift(d,expected)

// Independent collection in the final group, using triangular power and swap rules.
const d=52,h=make(d)
const zeros=()=>new Uint8Array(d+1),one=zeros();
const cache=new WeakMap(),icache=new WeakMap();
function indices(g){
 if(cache.has(g))return cache.get(g);
 let w=[];for(let i=1;i<=d;i++)for(let j=0;j<g[i];j++)w.push(i);cache.set(g,w);return w;
}
const pow=(g,n)=>{let r=one;for(let i=0;i<n;i++)r=mul(r,g);return r;};
const first=g=>g.findIndex(Boolean),tag=g=>Array.from(g).flatMap((a,i)=>a?[i+":"+a]:[]).join(" ")||"1";
function mul(a,b){
 if(a===one)return b;if(b===one)return a;
 const g=a.slice();
 function letter(i){let start=d+1;for(let j=d;j>i;j--)if(g[j]&&h[i][j].length)start=j;
 let power=++g[i]===5;
 if(power){g[i]=0;if(h[i][i].length)start=i+1;}
 if(start===d+1)return;let last=g.slice(start);g.fill(0,start);
 if(power)for(let k of h[i][i])letter(k);
 for(let j=start;j<=d;j++)for(let r=0;r<last[j-start];r++){letter(j);for(let t of h[i][j])letter(t);}}
 for(let i of indices(b))letter(i);return g;
}
function inv(a){
 if(icache.has(a))return icache.get(a);
 let t=a.slice(),r=zeros();for(let i=1;i<=d;i++)if(t[i]){let w=zeros();w[i]=r[i]=5-t[i];t=mul(t,w);}
 assert.equal(first(t),-1);icache.set(a,r);icache.set(r,a);return r;
}
const bracket=(g,t)=>mul(inv(mul(t,g)),mul(g,t));
const X=zeros(),Y=zeros(),prod=(...g)=>g.reduce(mul,one);X[1]=1;Y[2]=1;
const eq=(a,b)=>assert.deepEqual(a,b);
const order=Array.from({length:d},(_,i)=>i+1),basis=i=>{let b=zeros();b[i]=1;return b;}
const literal=w=>prod(...[...w].map(c=>({a:X,b:Y,A:pow(X,4),B:pow(Y,4)})[c]))
const U=basis(52)
eq(literal(J1),one);eq(literal(J2),U)
for(let f of signatures)eq(pow(prod(...[...f].map((c,i)=>pow(i%2?Y:X,Number(c)))),5),one)
const L=prod(X,Y,inv(X)),C=prod(inv(X),Y,X);
const marks=[0,1,2,3,4].map(i=>prod(pow(C,(5-i)%5),pow(Y,(5-i)%5),L,pow(Y,(i+4)%5),pow(C,(i+1)%5)));
for(const v of marks)eq(pow(v,5),one);
eq(prod(...marks),one);eq(prod(...marks.slice().reverse()),one);
const T=pow(mul(marks[0],marks[1]),5)
assert.equal(first(T),47)
eq(bracket(T,X),one);eq(bracket(T,Y),one)
eq(pow(basis(3),5),mul(U,inv(T)))
eq(pow(literal("abAB"),5),mul(T,inv(U)))
const z=marks[0],e=bracket(bracket(bracket(marks[1],z),z),z),target=bracket(e,Y)
eq(target,mul(pow(U,2),inv(T)))
eq(prod(...marks.map((v,i)=>marks[i*2%5])),U)
eq(prod(...marks.map((v,i)=>marks[i*3%5])),target)
console.log("U=J2",tag(U),"T=(zp)^5",tag(T),"K=U^2/T",tag(target))
function comp(parent,w){let g=w;for(const i of order)if(g[i]){if(!parent[i])return g;for(let j=0;g[i];j++){assert(j<5);g=mul(g,parent[i]);}}return g;}
function close(ws,ns=[]){let B=[];function ins(w){let r=comp(B,w);if(first(r)>0)B[first(r)]=r;}
 ws.forEach(ins);while(true){let t=B.filter(Boolean);for(let j=0;j<t.length;j++){let u=t[j];ins(pow(u,5));for(let v of t.slice(0,j).concat(ns))ins(bracket(u,v));}if(B.filter(Boolean).length===t.length)return B;}}
const traj=marks.slice(1,4).map(u=>[0,1,2,3,4].map(i=>prod(pow(z,i),u,pow(inv(z),i))));
for(let g=0;g<3;g++){
 const kappa=g===0?1:-1
 const P=close(traj.filter((_,i)=>i!==g).flat())
 assert.deepEqual(P.filter(Boolean).map(first),[2,5,8,14,17,22,26,28,31,34,47,52])
 for(const sign of [-1,1]){
  const hs=traj[g].map(t=>sign===1?t:inv(t))
  const rem=comp(P,mul(inv(hs[0]),hs[1]))
  if(!g)eq(rem,one)
  else {
   assert.equal(first(rem),38)
   const by=bracket(rem,Y)
   assert.equal(first(by),52)
  }
  for(let i=0;i<5;i++)for(let j=0;j<5;j++)if(i!==j){
   let delta=mul(inv(hs[j]),hs[i])
   let t=bracket(bracket(bracket(delta,z),z),Y)
   eq(t,pow(target,(5-(i-j)*sign*kappa)%5))
  }
  console.log("Omit","pqr"[g],"sign",sign,"remainder pivot",first(rem),"y commutator",tag(bracket(rem,Y)))
 }
}
const B=close(marks);const star=B.filter(Boolean)
assert.deepEqual(star.map(first),[2,5,8,10,14,17,20,22,26,28,31,34,38,47,52])
let V=star,series=[V.length]
for(let i=1;i<6;i++){V=close(V.flatMap(u=>marks.map(v=>bracket(u,v))),marks).filter(Boolean);series.push(V.length);if(i===4)eq(V[0],pow(T,3))}
assert.deepEqual(series,[15,11,7,3,1,0])
console.log("Star lower central log orders",series.join(","))
// Dual action of x-1,y-1 on the elementary abelian kernel over HWW.
const width=d-34,zero=()=>new Uint8Array(width);const tab=(j,i)=>{let r=zero();for(let x of h[i][j])r[x-35]=(r[x-35]+1)%5;return r;};
for(let i=35;i<=d;i++)for(let j=i;j<=d;j++)assert(!h[i][j].length);
const dx=[1,2].map(i=>Array.from(zero(),(_,r)=>tab(r+35,i)));
function dual(v,A){return Uint8Array.from(A,r=>{let a=0;for(let i=0;i<width;i++)a+=v[i]*r[i];return a%5;});}
let out={}
const active=Array.from({length:width-1},(_,i)=>i).filter(i=>dx.some(A=>A.some(r=>r[i])));
assert.deepEqual(active,[9,10,11,12,13,14,15,16]);
for(let last=0;last<=1;last++)for(let f=0;f<5**active.length;f++){
 let V=zero();V[width-1]=last;let u=f;for(let k of active){V[k]=u%5;u=Math.floor(u/5);}
 const t=V.reduce((a,j,i)=>a+j*T[i+35],0)%5
 if(!last&&t!==1)continue
 let b=[],W=[];
 function insert(v){for(let j=width-1;j>=0;j--)if(v[j]){
  if(!b[j]){let n=[0,1,3,2,4][v[j]];for(let k=0;k<=j;k++)v[k]=v[k]*n%5;W.push(v);b[j]=v;return;}
  let n=5-v[j];for(let k=0;k<=j;k++)v[k]=(v[k]+n*b[j][k])%5;
 }}
 insert(V);for(let t=0;t<W.length;t++)for(let A of dx)insert(dual(W[t],A));
 if(last===1&&f===0){
   const before=W.length
   let q=zero();q[47-35]=1
   insert(q)
   for(let j=before;j<W.length;j++)for(let A of dx)insert(dual(W[j],A))
   assert.equal(W.length,11)
   console.log("Joint dual rank for digits 47,52",W.length)
   W.length=before
 }
 let key=last+","+t+","+W.length;out[key]=(out[key]||0)+1
}

assert.deepEqual(out,{"0,1,4":125,"0,1,5":500,"0,1,7":2500,"0,1,9":12500,"0,1,10":62500,"1,0,10":78125,"1,1,10":78125,"1,2,10":78125,"1,3,10":78125,"1,4,10":78125})
console.log("Cyclic dual dimensions (U,T,rank)",out)
