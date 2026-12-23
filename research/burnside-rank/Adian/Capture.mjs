// Usage: node Capture.mjs /path/to/math-lean
// HWW data for the one-coordinate detector and the common Star line.
import assert from "node:assert/strict";
import {resolve} from "node:path";
import {pathToFileURL} from "node:url";
const file = name => pathToFileURL(resolve(process.argv[2],"research",name));
const {size,one,basis,a,h,mul,pow,inv,bracket,first,extend,apply,checkImages} =
  await import(file("burnside-pentagon/collect.mjs"));
const st=await import(file("burnside-star/code/Hww.mjs"));
// Same central-tail argument as SymmetricMarkers.mjs. For a character
// eigenspace the domain is already abelian, so the discrepancy is a map
// between elementary abelian groups.
const inverse = [0,1,3,2,4];
function kernel(B, fn) {
  for(let i=1;i<=size;++i){
    const values=B.map(b=>{
      const x=fn(b);
      assert(x.slice(1,i).every(k=>k===0));
      return x[i];
    });
    const k=values.findLastIndex(v=>v!==0);
    if(k<0)continue;
    const t=pow(B[k],inverse[values[k]]);
    assert.equal(fn(t)[i],1);
    B=B.flatMap((b,j)=>{
      if(j===k)return [];
      const c=mul(b,inv(pow(t,values[j])));
      assert.equal(first(c),first(b));
      assert(fn(c).slice(1,i+1).every(v=>v===0));
      return [c];
    });
    assert(B.every((b,j)=>j===0||first(B[j-1])<first(b)));
  }
  for(const b of B)assert.deepEqual(fn(b),one);
  return B;
}
const central=B=>kernel(B,b=>bracket(b,h));
const C=central(Array.from({length:size},(_,i)=>basis(i+1)));
assert.deepEqual(C.map(first),[2,14,17,24,27,28,31,33,34]);
assert.deepEqual(C[0],h);
for(const x of C)for(const y of C)assert.deepEqual(bracket(x,y),one);
function marking(x,y=h){const T=extend(x,y);checkImages(T);return T;}
const A=marking(pow(a,2)),B=marking(a,pow(h,2));
const eig=(D,T,k)=>kernel(D,z=>mul(inv(pow(z,k)),apply(T,z)));
const rays=[],weights=[];
for(let r=1;r<5;r++)for(let d=1;d<5;d++){
  const X=eig(eig(C.slice(1),A,r),B,d);
  for(const z of X){
    const i=C.slice(1).findIndex(t=>first(t)===first(z));
    assert(i>=0 && !rays[i] && z[first(z)]===1);
    rays[i]=z; weights[i]=[r,d];
  }
}
assert.deepEqual(weights,[[4,1],[3,1],[2,1],[1,2],[3,4],[1,4],[2,4],[4,4]]);
assert.deepEqual(rays[7],basis(34));
function coordinates(z){
  const out=[];
  z=mul(z,inv(pow(h,z[2])));
  for(const b of rays){
    const k=z[first(b)];out.push(k);z=mul(z,inv(pow(b,k)));
  }
  assert.deepEqual(z,one);return out;
}
const lambda=z=>coordinates(z)[7];
const row=T=>rays.map(z=>lambda(apply(T,z)));
const rows=[row(marking(a))];
for(let d=1;d<5;d++){
  const u=mul(h,pow(a,d));
  rows.push(row(marking(mul(inv(u),a,u))));
}
assert.deepEqual(rows.map(r=>r.join("")),["00000001","24430001","22320001","23220001","21130001"]);
function rank(M){
  const echelon=[];
  for(let r of M){
    for(const [p,b] of echelon)r=r.map((v,i)=>(v+25-r[p]*b[i])%5);
    const p=r.findIndex(Boolean);
    if(p!==-1)echelon.push([p,r.map(v=>(v*inverse[r[p]])%5)]);
  }
  return echelon.length;
}
assert.equal(rank(rows),5);
console.log("weights",weights.map(t=>t.join("")).join(" "));
console.log("rows",rows.map(t=>t.join("")).join(" "),"rank",rank(rows));
const W=rays.slice(4,7);
for(let i=2;i<=size;i++){
  const T=marking(mul(a,basis(i)));
  for(const b of W)assert.deepEqual(apply(T,b),b);
}
for(let i=0;i<5;i++){
  const T=marking(pow(basis(3),i));
  for(const b of W)assert.deepEqual(apply(T,b),one);
}
console.log("W fixed under the 33 triangular maps and killed at all 5 singular controls");
const E=mul(basis(28),pow(basis(33),2),pow(basis(34),4));
assert.deepEqual(coordinates(E),[0,0,0,0,1,3,1,1]);
const orb=[E];for(let i=1;i<4;i++)orb.push(apply(A,orb.at(-1)));
assert.equal(rank(orb.map(coordinates)),4);
const star=st.v.map(x=>Uint8Array.from(x));
const closure=(ws,ns=[])=>st.closure(ws.map(z=>Array.from(z)),ns.map(z=>Array.from(z))).map(z=>Uint8Array.from(z));
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
  let u=star[i],v=star[j];
  const L=closure([u,v]);assert.equal(L.length,6);
  const K=central(L);assert.equal(K.length,1);
  const d=(j-i)%5;
  const P=bracket(bracket(bracket(v,u),u),u);
  const S=mul(u,u,v,u,inv(v),inv(v),inv(u),inv(u),inv(v),inv(u),v,v);
  assert.deepEqual(P,pow(E,d===1||d===4?1:4));
  assert.deepEqual(P,S);
  assert.deepEqual(K[0],pow(E,K[0][28]));
}
let H=closure(star),sizes=[];
for(let i=0;i<5;i++){
  sizes.push(H.length);
  if(i===3){assert.equal(H.length,1);assert.deepEqual(H[0],pow(E,H[0][28]));}
  H=closure(H.flatMap(w=>star.map(g=>bracket(w,g))),star);
}
assert.deepEqual(sizes,[12,8,5,1,0]);
console.log("10 Star pairs, same centralizer line, alpha-orbit rank 4, lower central tail",sizes.join(" "));
const coefs=Array.from({length:8},(_,i)=>new Set([i]));
for(let r=2;r<=size;r++){
 const T=marking(mul(a,basis(r)));
 rays.forEach((b,i)=>coordinates(apply(T,b)).forEach((v,j)=>{if(v)coefs[i].add(j)}));
}
for(let k=0;k<8;k++)for(let i=0;i<8;i++)if(coefs[i].has(k))for(const j of coefs[k])coefs[i].add(j);
const closures=coefs.map(s=>Array.from(s).sort().map(i=>first(rays[i])));
console.log("orbits",JSON.stringify(closures));
const Mask=S=>Array.from(S).reduce((a,b)=>a|(1<<b),0);
const allowed=Array.from({length:256},(_,i)=>i).filter(i=>coefs.every((s,j)=>!(i>>j&1)||!(Mask(s)&~i)));
console.log("subspaces",allowed.join(" "));
assert.deepEqual(closures,[[14,27,28,31,33,34],[17,27,28,33,34],[24,27,28,33,34],[27,28,33,34],[28],[31],[33],[34]]);
assert.equal(allowed.length,28);
import {readFileSync} from "node:fs";
const rel=JSON.parse(readFileSync(file("burnside-pentagon/hww.json")));
const parents=[];
for(const [[j,i],tail]of rel)if(tail.length===1)parents[tail[0]]=[j,i];
const len=[0,1,1],yc=[0,0,1];
for(let k=3;k<=size;k++){
  const [i,j]=parents[k];assert(i<k&&j<k);
  len[k]=len[i]+len[j];yc[k]=yc[i]+yc[j];
}
for(const [[i,j],tail]of rel)for(const t of tail){
  assert(len[t]>=len[i]+len[j]);assert(yc[t]>=yc[i]+yc[j]);
}
assert.equal(Math.max(...yc),6);
assert.deepEqual(yc.flatMap((n,i)=>n===6?[i]:[]),[28,31,33,34]);
for(const z of rays)z.forEach((v,i)=>{if(v)assert(len[i]>=(first(z)===14?6:7));});
console.log("singular substitutions send weight 6 to the four-dimensional tail, higher weights to zero");
let count=0;
for(let k=1;k<4;k++)for(const eps of [1,-1]){
  const z=star[0],g=star[k];
  const h=Array.from({length:5},(_,i)=>mul(pow(z,i),pow(g,(eps+5)%5),inv(pow(z,i))));
  for(let i=0;i<5;i++)for(let j=0;j<5;j++)if(i!==j){
    const delta=mul(inv(h[j]),h[i]);
    const test=bracket(bracket(delta,z),z);
    assert.deepEqual(test,pow(E,(5-(i-j)*eps*(k===1?1:-1))%5));
    count++;
  }
}
assert.equal(count,120);console.log("checked all",count,"ordered signed Star increments");
