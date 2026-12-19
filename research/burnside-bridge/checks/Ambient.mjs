// checks/Ambient.mjs
// Run via node LiftAction.mjs. Only the local HWW table and Node built-ins are used.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
const table = JSON.parse(readFileSync(new URL('./HWW.json', import.meta.url)));
const rel = Array.from({length: 35}, () => Array(35));
for (const [[i, j], tail] of table) rel[i][j] = tail;
const zero = () => Array(35).fill(0);
const e = i => { const v = zero(); v[i] = 1; return v; };
const all = Array.from({length: 35}, (_, i) => i);

function append(a, i) {
  a[i] = (a[i] + 1) % 5;
  let j = i + 1;
  while (j <= 34 && (!a[j] || !rel[j][i])) ++j;
  if (j === 35) return;
  const tail = a.slice(j);
  a.fill(0, j);
  for (let k = j; k <= 34; ++k)
    for (let n = tail[k-j]; n > 0; --n) {
      append(a, k);
      if (rel[k][i]) for (const t of rel[k][i]) append(a, t);
    }
}
function mul(a, b) {
  const v = a.slice();
  for (let i = 1; i <= 34; ++i)
    for (let k = b[i]; k > 0; --k) append(v, i);
  return v;
}
const inv = a => { const v = mul(a, a); return mul(v, v); };
const comm = (a, b) => mul(inv(mul(b, a)), mul(a, b));
const conj = (a, b) => mul(inv(b), mul(a, b));
const shear = [null, mul(e(1), e(2)), e(2)];
for (let i = 3; i <= 34; ++i) {
  const [[j, k]] = table.find(([[j,k], t]) => j<i && k<i && t.length===1 && t[0]===i);
  shear[i] = comm(shear[j], shear[k]);
}
const beta = v => {
  let z=zero();
  for(let i=1;i<=34;i++) for(let j=0;j<v[i];j++) z=mul(z,shear[i]);
  return z;
};
// vw denotes v acting as a coefficient on the left of s^k.
function prod([v,k],[w,l]) {
  for(let j=0;j<(5-k)%5;j++) w=beta(w);
  return [mul(v,w),(k+l)%5];
}
const power=(v,n)=>Array.from({length:n}).reduce(x=>prod(x,v),[zero(),0]);
const inverse=([v,k])=>{
  let w=inv(v);
  for(let j=0;j<k;j++) w=beta(w);
  return [w,(5-k)%5];
};
const act=(v,w)=>prod(inverse(w),prod(v,w));
const diff=(a,b)=>prod(inverse(a),b);
const asB=([v,k])=>{assert.equal(k,0);return v;};
const a=[e(1),0], c=[e(2),0], s=[zero(),1];
const A=act(s,inverse(a)), D=act(s,power(a,2));
const t=power(c,3), P=prod(A,t), Q=prod(t,A);
const v=prod(P,inverse(D));
const wtRows=[[],[2,3,4,6],[5,7,9,11],[8,10,12,13,15,16,19,23],[14,17,18,20,21,24,25,29],[22,26,27,30,32],[28,31,33,34]];
const ys=wtRows.flat(), wt=i=>wtRows.findIndex(w=>w.includes(i));
const pow=(v,k)=>Array.from({length:k}).reduce(z=>mul(z,v),zero());
const vv=Array.from({length:5},(_,i)=>asB(act(v,power(D,(5-i)%5))));
const mod=x=>(x%5+5)%5;
const inv5=[0,1,3,2,4];
const plus=(u,v,r=1)=>u.map((x,i)=>mod(x+r*v[i]));
const project=(g,j)=>wtRows[j].map(k=>g[k]);
function rank(rows){
  const piv=[];
  for(let u of rows){
    for(let i=0;i<u.length;i++) if(u[i]){
      if(!piv[i]){piv[i]=u.map(x=>mod(x*inv5[u[i]])); break;}
      u=plus(u,piv[i],-u[i]);
    }
  }
  return piv.filter(Boolean).length;
}

// Check the lower central filtration of Y by coordinate weights.
// Reordering two generators introduces only terms of strictly higher weight.
assert.deepEqual([...ys].sort((a,b)=>a-b),Array.from({length:33},(_,i)=>i+2));
for(let i of ys) for(let j of ys){
  const z=comm(e(i),e(j));
  assert.equal(z[1],0);
  for(let k of ys) if(z[k]) assert(wt(k)>=wt(i)+wt(j));
}
for(let j=2;j<=6;j++){
  const layer=wtRows[j-1].flatMap(i=>wtRows[1].map(k=>project(comm(e(i),e(k)),j)));
  assert.equal(rank(layer),wtRows[j].length);
}

// Y/Y' has basis b_0,...,b_3. The second-layer test is calculated by
// evaluating [X,Y]+[c,Y]-[X,c] with X=b_1, Y=b_4 and c=b_0.
const b=Array.from({length:5},(_,i)=>conj(e(2),pow(e(1),i)));
const b1=b.map(z=>project(z,1));
assert.equal(rank(b1),4);
assert(b1.reduce((x,y)=>plus(x,y)).every(x=>!x));
function line1(B){return plus(plus(B[1],B[4]),B[0],-1);}
function line2(B){
  const z=(i,j)=>project(comm(B[i],B[j]),2);
  return plus(plus(z(1,4),z(0,4)),z(1,0),-1);
}
assert.deepEqual(asB(v),mul(mul(b[4],inv(b[0])),b[1]));
assert.deepEqual(project(vv[0],1),line1(b1));
assert.deepEqual(project(mul(inv(vv[0]),vv[4]),2),line2(b));
const allowed=[];
for(let r=1;r<5;r++){
  // Normalize the scalar on y to 1. Enumerate the image of b_0.
  let found=0;
  for(let u=0;u<625;u++){
    const coeff=[0,1,2,3].map(i=>Math.floor(u/5**i)%5);
    const V=Array.from({length:5},(_,i)=>coeff.reduce((z,n,j)=>plus(z,b1[(j+i*r)%5],n),[0,0,0,0]));
    if(line1(V).some((z,i)=>z!==line1(b1)[i]))continue;
    found++;
    const lifts=V.map(p=>{const z=zero();wtRows[1].forEach((i,j)=>z[i]=p[j]);return z;});
    const w=line2(lifts);assert(w.some(Boolean));
    console.log('x slope',r,'image of b_0',coeff.join(''),'second line',w.join(''));
    if(rank([line2(b),w])===1)allowed.push(r);
  }
  assert.equal(found,1);
}
assert.deepEqual(allowed,[1]);

// A lower-central adapted basis of H_R. The 12 distinct pivots already
// give the known order. Closure under all interchanges is checked as well.
const H={};let ins=t=>{
 for(let j of ys)if(t[j]){
  if(!H[j]){H[j]=t;return}
  while(t[j])t=mul(t,H[j]);
 }
};
vv.forEach(ins);while(true){let a=Object.values(H);for(let x of a)for(let y of vv)ins(comm(x,y));if(a.length===Object.keys(H).length)break;}
let HI=ys.filter(i=>H[i]);console.log('H',HI,HI.map(wt));assert.equal(HI.length,12);
const defs=[null,null,null];
for(let i=3;i<=34;i++)defs.push(table.find(([[j,k],t])=>j<i&&k<i&&t.length===1&&t[0]===i)[0]);
function subst(x,y){
 let a=[null,x,y];for(let i=3;i<=34;i++){let [j,k]=defs[i];a.push(comm(a[j],a[k]))}
 return a;
}
function act1(v,p){let t=zero();for(let i=1;i<=34;i++)for(let j=0;j<v[i];j++)t=mul(t,p[i]);return t;}
const compose=(a,b)=>subst(act1(a[1],b),act1(a[2],b));
assert.deepEqual(HI,[2,5,8,10,14,17,20,22,26,28,31,34]);
const incl=(v,d=6)=>{
  for(let j of HI) if(wt(j)<=d) while(v[j])v=mul(v,H[j]);
  return v;
};
for(let x of vv)assert(!incl(x).some(Boolean));
for(let i of HI)for(let j of HI)assert(!incl(comm(H[i],H[j])).some(Boolean));

// Each entry describes an automorphism by the images of all 34 generators.
// The two elementary substitutions have generator degrees wt(g) and wt(g)-1.
let IA=[];
for(let i=1;i<=6;i++){
  for(let j of wtRows[i])IA.push(subst(mul(e(1),e(j)),e(2)));
  for(let j of wtRows[i+1]||[])IA.push(subst(e(1),mul(e(2),e(j))));
}
function verifyTriangle(){
  let last=-1;
  for(const p of IA){
    const h=mul(inv(e(1)),p[1]), r=mul(inv(e(2)),p[2]);
    assert.equal(h[1],0);
    assert.equal(r[1],0);
    assert(!project(r,1).some(Boolean));
    const delta=wtRows.slice(1).flatMap((a,i)=>[...a.map(j=>h[j]),...(wtRows[i+2]||[]).map(j=>r[j])]);
    const lead=delta.findIndex(z=>z!==0);
    assert(lead>last);
    last=lead;
  }
}
verifyTriangle();
assert.equal(IA.length,62);
let t2=subst(e(1),pow(e(2),2)), t4=subst(e(1),pow(e(2),4));

// At stage d, reduce the image of each H basis vector of weight q through
// weight q+d and keep the last block, divided by the input scalar to power q.
// Its value is additive under subsequent composition by stage-d IA elements.
function defect(p,d){
  let z=[];
  for(let i of HI){
    let j=wt(i)+d;if(j>6)continue;
    let x=incl(act1(H[i],p),j);
    assert.equal(x[1],0);
    for(let k of ys)if(wt(k)<j)assert.equal(x[k],0);
    for(let k of wtRows[j])z.push(mod(x[k]*inv5[p[2][2]]**wt(i)));
  }
  return z;
}
for(let d=1;d<=5;d++){
  const out=[],basis=[];
  function eliminate(p,external){
    if(!p)return null;
    let z=defect(p,d);
    for(let i=0;i<z.length;i++)if(z[i]){
      let t=basis[i];
      if(!t){
        if(!external)basis[i]=[p,z];
        return null;
      }
      while(z[i]){
        p=compose(p,t[0]);
        z=plus(z,t[1]);
      }
    }
    assert(!defect(p,d).some(Boolean));
    return p;
  }
  for(const x of IA.reverse()){
    let p=eliminate(x,false);
    if(p)out.push(p);
  }
  const r=basis.filter(Boolean).length;
  assert.equal(r,[0,6,11,9,4,1][d]);
  assert.equal(IA.length-r,out.length);
  IA=out.reverse();
  verifyTriangle();
  t2=eliminate(t2,true);
  t4=eliminate(t4,true);
  assert.equal(!!t2,d===1);
  assert(t4);
  console.log('depth',d,'rank',r,'remaining',IA.length,'lifts of 2 and 4',!!t2,!!t4);
}

// Recover words by using left-normed group commutators starting at v.
// D means take the bracket with D, and V means the bracket with v.
const V=vv;
const ww=['','D'];
for(let n=1;n<=4;n++)for(let k=0;k<2**n;k++)ww.push([...Array(n)].reduce((w,_,j)=>w+((k>>j)&1?'V':'D'),'D'));
const byD=q=>asB(act([q,0],D));
const val=q=>[...q].reduce((z,b)=>b==='V'?comm(z,V[0]):mul(inv(z),byD(z)),V[0]);
const PP=ww.map(val), S={};
for(let i=0;i<ww.length;i++){
 let z=PP[i],r=[i];
 for(let j=1;j<=34;j++)if(z[j]){
  if(!S[j]){S[j]={z,r};break;}
  let x=S[j];while(z[j]){z=mul(z,inv(x.z));r.push(...x.r.slice().reverse().map(t=>-1-t));}
 }
}
function factor(z){
 let r=[];
 for(let j=1;j<=34;j++)if(z[j]){
  let x=S[j];assert(x);
  while(z[j]){z=mul(inv(x.z),z);r.push(...x.r);}
 }
 return r;
}
assert.equal(Object.keys(S).length,12);
const res=IA.map(p=>V.map(x=>{
  const z=act1(x,p), word=factor(z);
  const check=word.reduce((a,j)=>mul(a,j<0?inv(PP[-1-j]):PP[j]),zero());
  assert.deepEqual(check,z);
  return word;
}));
assert.equal(res.length,31);
export {ww,res};
