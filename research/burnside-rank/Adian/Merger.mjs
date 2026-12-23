import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {resolve} from "node:path";
const h=Array.from({length:35},()=>Array.from({length:35},()=>[]));
for(const [[j,i],w] of JSON.parse(readFileSync(resolve(process.argv[2],"research/burnside-pentagon/hww.json"))))h[i][j]=w;
const data=JSON.parse(readFileSync(new URL("./Merger.json",import.meta.url)));
for(const W of [1,4]){
const dim=35+W;
const zero=()=>new Uint8Array(dim),one=zero(),basis=i=>{let b=zero();b[i]=1;return b};
const T=h.map((row,i)=>row.map((_,j)=>{const a=zero(),t=data[W][j+","+i];if(t)a.set([...t].map(Number),35);return a;}));
for(const j of [1,2])for(let i=1;i<=j;i++)assert.deepEqual(T[i][j],one);
// prefix x^i y^j g3^k ... acting on a module element b, with count n and summed g3 exponent k
function add(g,b,n,i,j,k){
 if(W===1){g[35]=(g[35]+n*b[35])%5;return;}
 const a=b[35],p=b[36],c=b[37],d=b[38];
 g[35]=(g[35]+n*(a+i*p+j*c+j*(j-1)/2*d)+4*k*p)%5;
 g[36]=(g[36]+n*p)%5;g[37]=(g[37]+n*(c+4*i*p+j*d))%5;g[38]=(g[38]+n*d)%5;
}
function mul(a,b){
 const g=a.slice();
 add(g,b,1,a[1],a[2],a[3]);
 function tail(i,j,n=1){if(j>2)add(g,T[i][j],n,g[1],g[2],j===3?n*(n-1)/2:n*g[3]);}
 function letter(i){let start=35;for(let j=34;j>i;j--)if(g[j]){tail(i,j,g[j]);if(h[i][j].length)start=j;}
 if(++g[i]===5){g[i]=0;tail(i,i);}
 if(start===35)return;let last=g.slice(start,35);g.fill(0,start,35);
 for(let j=start;j<=34;j++)for(let r=0;r<last[j-start];r++){letter(j);for(let t of h[i][j])letter(t);}}
 for(let j=1;j<=34;j++)for(let k=0;k<b[j];k++)letter(j);return g;
}
const pow=(g,n)=>{let r=one;for(let i=0;i<n;i++)r=mul(r,g);return r;};
const inv=g=>{let z=pow(g,4),t=mul(z,g);assert.equal(t.slice(1,35).some(Boolean),false);for(let j=35;j<dim;j++)z[j]=(z[j]+5-t[j])%5;return z;};
const bracket=(g,t)=>mul(inv(mul(t,g)),mul(g,t));
const order=[...Array.from({length:34},(_,i)=>i+1),...(W===1?[35]:[36,38,37,35])];
const first=g=>order.find(i=>g[i])??-1,tag=g=>Array.from(g).flatMap((a,i)=>a?[i+":"+a]:[]).join(" ")||"1";
const X=basis(1),Y=basis(2),prod=(...g)=>g.reduce(mul,one);
const eq=(a,b)=>assert.deepEqual(a,b);
const G=Array.from({length:dim},(_,i)=>basis(i)),H=h.map((row,i)=>row.map((w,j)=>[T[i][j],G[i],G[j],...w.map(k=>G[k])]));
const action=(A,b)=>{let r=zero();add(r,b,1,A[1],A[2],A[3]);return r;};
const act=(letters,t)=>letters.reduceRight((v,a)=>action(a,v),t);
// Single-letter HWW definitions give the actual digits. The module tails generate M.
let gens=[1,2];for(let i=1;i<=34;i++)for(let j=i+1;j<=34;j++)if(h[i][j].length===1){eq(T[i][j],one);gens.push(h[i][j][0]);}
assert.equal(new Set(gens).size,34);
const span=[];for(let t of T.flat()) {let v=t.slice();for(let j=35;j<dim;j++)if(v[j]){if(!span[j]){span[j]=v;break;}while(v[j])for(let k=j;k<dim;k++)v[k]=(v[k]+span[j][k])%5;}}
assert.equal(span.filter(Boolean).length,W);
let overlaps=0;
for(let i=1;i<=34;i++){
 const a=G[i];eq(action(a,T[i][i]),T[i][i]);
 for(const t of G.slice(35))eq(act([a,a,a,a,a],t),t);
 for(let j=i+1;j<=34;j++){
  const b=G[j];let w=H[i][j];
  for(const t of G.slice(35))eq(act([b,a],t),act(w,t));
  eq(prod(T[j][j],a),prod(b,b,b,b,...w));eq(prod(b,T[i][i]),prod(...w,a,a,a,a));overlaps+=2;
  for(let k=j+1;k<=34;k++){eq(prod(...H[j][k],a),prod(G[k],...w));overlaps++;}
 }
}
assert.equal(overlaps,7106);
console.log("M dimension",W,"mixed overlaps",overlaps,"plus 34 powers and action checks");
const signatures="1114 1141 1124 1241 1421 1142 1134 1244 1431 1143 1213 2131 1242 2124 2223 2232 11 12 13 14 21 22 23 24".split(" ");
const word=d=>prod(...[...d].map((c,i)=>pow(i%2?Y:X,Number(c))));
const exceptions=signatures.filter(d=>first(pow(word(d),5))>0);eq(exceptions,W===1?["1141","2232"]:[]);console.log("S147 exceptions",exceptions);
const literal=w=>prod(...[...w].map(c=>({a:X,b:Y,A:pow(X,4),B:pow(Y,4)})[c]));
for(const w of ["aabAABaBBabAbbABababABABaBabAbABabbabABBAB","aabABABaBBabAbABababABBABaBabAABabbabAbbAB"])console.log(w,tag(literal(w)));
const L=prod(X,Y,inv(X)),C=prod(inv(X),Y,X);
const marks=[0,1,2,3,4].map(i=>prod(pow(C,(5-i)%5),pow(Y,(5-i)%5),L,pow(Y,(i+4)%5),pow(C,(i+1)%5)));
for(const v of marks)eq(pow(v,5),one);
eq(prod(...marks),one);eq(prod(...marks.slice().reverse()),one);
for(let s of [1,2,3,4])console.log("step",s,tag(prod(...marks.map((v,i)=>marks[i*s%5]))));
const z=marks[0], e=bracket(bracket(bracket(marks[1],z),z),z),target=bracket(e,Y);
eq(target,pow(basis(35),W===1?1:2));
for(let g=1;g<=3;g++)eq(bracket(bracket(bracket(bracket(marks[g],z),z),z),Y),pow(target,g===1?1:4));
console.log("E",tag(e),"target",tag(target));
for(const v of marks.slice(1,4))console.log("bracket",tag(bracket(bracket(bracket(bracket(v,z),z),z),Y)));
function comp(parent,w){let g=w;for(const i of order)if(g[i]){if(!parent[i])return g;for(let j=0;g[i];j++){assert(j<5);g=mul(g,parent[i]);}}return g;}
function close(ws,ns=[]){let B=[];function ins(w){let r=comp(B,w);if(first(r)>0)B[first(r)]=r;}
 ws.forEach(ins);while(true){let t=B.filter(Boolean);for(let j=0;j<t.length;j++){let u=t[j];ins(pow(u,5));for(let v of t.slice(0,j).concat(ns))ins(bracket(u,v));}if(B.filter(Boolean).length===t.length)return B;}}
const traj=marks.slice(1,4).map(u=>[0,1,2,3,4].map(i=>prod(pow(z,i),u,pow(inv(z),i))));
for(let g=0;g<3;g++){
 let P=close(traj.filter((_,i)=>i!==g).flat());let [l,r]=traj[g];assert.equal(P.filter(Boolean).length,11);for(let t of [mul(inv(l),r),mul(l,inv(r))])assert.equal(first(comp(P,t))<0,W===1||g===0);console.log(g,P.filter(Boolean).map(first),tag(comp(P,mul(inv(l),r))),tag(comp(P,mul(l,inv(r)))));
}
const B=close(marks);const star=B.filter(Boolean);assert.deepEqual(star.map(first).filter(i=>i>34),W===1?[35]:[35,36]);
for(let u of star.filter(v=>first(v)>34))eq(bracket(u,Y),one);
console.log("H",star.map(first),"powers",star.map(x=>tag(pow(x,5))));
let V=star;for(let i=1;i<9;i++){V=close(V.flatMap(u=>marks.map(v=>bracket(u,v))),marks).filter(Boolean);assert.equal(V.length,[0,W===1?9:10,6,2,0][i]);console.log("weight",i+1,V.map(first),V.filter(v=>first(v)>=35).map(tag));if(!V.length)break;}
}
