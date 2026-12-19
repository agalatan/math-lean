// checks/Cover.mjs
// All arithmetic is exact. Run with Node from any working directory.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
const read=s=>readFileSync(new URL(s,import.meta.url),"utf8");
const hww=JSON.parse(read("HWW.json"));
assert.deepEqual([...read("../Burnside/HWWData.lean").matchAll(/\(\((\d+),(\d+)\),(\[[0-9,]*\])\)/g)]
 .map(([,j,i,word])=>[[+j,+i],JSON.parse(word)]),hww);
const base="X Y Xy XY XXy XXY Xyy XYY XXyy XXYY XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY".split(" ");
const r6="XYxyXy",r7="XYxYxyy";
const inv=s=>[...s].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join("");
const letters=(s,x,y)=>[...s].map(c=>({a:x,b:y,A:inv(x),B:inv(y)})[c]).join("");
const p="yxY",b="Yxy";
const D=letters("baBAbAABAbaB","x",b),W=letters("aabaabbaBaabbabbABA",p,"x");
const defect=[...inv(D)+p+D+inv(W)].reduce((s,c)=>s.at(-1)===inv(c)?s.slice(0,-1):s+c,"");
assert(read("../WProducts.lean").includes('"'+defect+'"'));
const shifts=s=>[...s].map((_,i)=>s.slice(i)+s.slice(0,i));
const canonical=s=>[...shifts(s),...shifts(inv(s))].sort()[0];
const blocks=s=>[...s].filter((c,i)=>c.toLowerCase()!==s[(i+1)%s.length].toLowerCase()).length;
const mod=x=>(x%5+5)%5;
const power=(i,k)=>Array(k).fill(i);
const weight=[0,1,1,2,3,3,4,4,4,5,5,6,6,6,6,7,7,7,7,8,8,8,8,9,9,9,9,9,9,10,10,10,11,11,12];
const normalWeight=[0,1,0,1,2,1,3,2,1,3,2,4,3,3,2,4,4,3,3,5,4,4,3,6,5,5,4,4,3,6,5,4,6,5,6,6,6];
weight.push(10,10);
function check(n){
 const N=n*(n+1)/2;
 const T=Array.from({length:n+1},()=>Array.from({length:n+1},()=>[]));
 for(const [[j,i],w] of hww) {
  assert(i>0&&i<j&&j<=34&&w.every(k=>k>j&&k<=34));
  assert.equal(T[j][i].length,0);
  T[j][i]=w.slice();
 }
 if(n===36)for(let r=0;r<2;r++)for(const [j,i,k] of JSON.parse(read("pair"+r+".json"))){
   assert(i>0&&i<j&&j<=34&&k>=1&&k<=4);
   T[j][i].push(...power(35+r,k));
 }
 for(let j=2;j<=n;j++)for(let i=1;i<j;i++)for(const k of T[j][i]){
   assert(weight[k]>=weight[j]+weight[i]);
   assert(normalWeight[k]>=normalWeight[j]+normalWeight[i]);
 }
 if(n===36){
   assert.deepEqual(T[25][1],[35]);assert.deepEqual(T[27][2],[34,34,34,36]);
 }
 const slot=(i,j)=>i*(i-1)/2+j-1;
 const zero=()=>new Int32Array(N);
 const one=()=>new Uint8Array(n+1);
 const rows=Array(N);
 const nullity=()=>N-rows.filter(Boolean).length;
 function reduce(v){
  for(let i=0;i<N;i++){
   const k=mod(v[i]);if(!k)continue;
   if(rows[i]){for(let j=i;j<N;j++)v[j]-=k*rows[i][j];}
   else{
     const c=[0,1,3,2,4][k];
     for(let j=i;j<N;j++)v[j]=mod(c*v[j]);
     rows[i]=v;
     return true;
   }
  }
  return false;
 }
 // u records one central variable per power rule or interchange.
 let u=zero();
 function append(v,i){
  if(++v[i]===5){v[i]=0;u[slot(i,i)]++;}
  let j=i+1;
  for(;j<=n;j++){
    if(v[j]&&T[j][i].length)break;
    u[slot(j,i)]+=v[j];
  }
  if(j>n)return;
  const t=v.slice();v.fill(0,j);
  for(;j<=n;j++)if(t[j]){
    u[slot(j,i)]+=t[j];
    for(let k=0;k<t[j];k++){
      append(v,j);
      for(const h of T[j][i])append(v,h);
    }
  }
 }
 function collect(w){
  const v=one();u=zero();for(const i of w)append(v,i);return v;
 }
 let tested=0;
 function compare(a,s,b,t){
  const v=collect(a);u[s]++;const l=u;
  const w=collect(b);u[t]++;assert.deepEqual(v,w);
  for(let i=0;i<N;i++)l[i]-=u[i];
  reduce(l);tested++;
 }
 for(let j=2;j<=n;j++)for(let i=1;i<j;i++){
   const h=T[j][i],s=slot(j,i);
   compare([i,j,...h,...power(i,4)],s,[j],slot(i,i));
   compare([...power(j,4),i,j,...h],s,[i],slot(j,j));
   for(let k=j+1;k<=n;k++)
     compare([j,k,...T[k][j],i],slot(k,j),[k,i,j,...h],s);
 }
 console.log({n,variables:N,tested,overlapRank:N-nullity(),nullity:nullity()});
 assert.equal(nullity(),65);
 // x,y generate modulo the two central coordinates by the triangular definitions.
 const defs=new Set();
 for(let j=2;j<=34;j++)for(let i=1;i<j;i++){
   const h=T[j][i].filter(k=>k<=34);if(h.length===1)assert.equal(weight[h[0]],weight[j]+weight[i]);
   if(h.length===1){assert.deepEqual(T[j][i],h);defs.add(h[0]);}
   for(const k of h)assert(weight[k]>=weight[j]+weight[i]);
 }
 assert.equal(defs.size,32);
 function evalWord(w){
  const a=[];let x=0,y=0;
  for(const c of w){
    if(c==="x")a.push(1);
    else if(c==="y")a.push(2);
    else if(c==="X"){x++;a.push(1,1,1,1);}
    else{assert.equal(c,"Y"); y++;a.push(2,2,2,2);}
  }
  const v=collect(a);
  u[slot(1,1)]-=x;u[slot(2,2)]-=y;
  return v;
 }
 const list=n===34?[...base,r6,r7]:base;
 // The 34-generator calculation also retains coordinates in the relation module.
 if(n===34){
 const ext=Array(N);
 function relation(w,idx=-1){
  assert.deepEqual(evalWord(w),one());
  const a=u, sol=new Int32Array(list.length);
  for(let i=0;i<N;i++){
   const k=mod(a[i]);if(!k)continue;
   if(rows[i]){
    for(let j=i;j<N;j++)a[j]-=k*rows[i][j];
    if(ext[i])for(let j=0;j<list.length;j++)sol[j]+=k*ext[i][j];
   }else{
    if(idx<0)throw Error('missing');
    const scale=[0,1,3,2,4][k];for(let j=i;j<N;j++)a[j]=mod(a[j]*scale);
    rows[i]=a;ext[i]=sol.map((x,j)=>mod(scale*((j===idx?1:0)-x)));return;
   }
  }
  assert(idx<0);
  return [...sol].map(mod);
 }
 list.forEach((s,i)=>relation(s.repeat(5),i));
 for(const [k,s] of Object.entries({T2:defect,T1:read("../Adjusted.lean").match(/"([xyXY]{100})"/)[1],Z:"YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx",J:"YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx"})){
   const v=relation(s);
   const exp=w=>[...w].reduce(([x,y],c)=>[x+(c==="x")-(c==="X"),y+(c==="y")-(c==="Y")],[0,0]);const a=list.map(exp),f=v.map(t=>t<=2?t:t-5);console.log(k,exp(s),[0,1].map(j=>f.reduce((c,r,i)=>c+r*a[i][j],0)));
   const ab=exp(s);assert(ab.every(x=>x%5===0));
   const low=f.reduce((c,m)=>c+Math.abs(m),0);
   let best;
   for(let delta=0;!best;delta++){
    assert(delta<=10);
    let dp=new Map([["0,0",{x:0,y:0,t:0,vec:[]}]]);
    for(let i=0;i<f.length;i++){
     let next=new Map();
     for(const {x,y,t,vec} of dp.values()){
       const bound=delta-t+Math.abs(f[i]);
       for(let p=-bound;p<=bound;p++)if((p-f[i])%5===0){
        const X=x+p*a[i][0],Y=y+p*a[i][1],key=X+","+Y,cost=t+Math.abs(p)-Math.abs(f[i]);
        if(!next.has(key)||next.get(key).t>cost)next.set(key,{x:X,y:Y,t:cost,vec:[...vec,p]});
       }
     }
     dp=next;
    }
    best=dp.get(ab.map(x=>x/5).join(","));
   }
   const expected={
    T2:["410014330020414102443442210031401",36],
    T1:["132323112431331300300000000003000",32],
    Z:["030134442411030212200000000002000",26],
    J:["334012332401031401400000000000000",23]
   };
   assert.deepEqual([v.join(""),low+best.t],expected[k]);
   assert.equal(best.vec.reduce((n,x)=>n+Math.abs(x),0),low+best.t);
   assert.deepEqual(best.vec.map(mod),v);
   console.log(k,low+best.t,best.vec.join(","));
   console.log(k,v.join(""),v.filter(Boolean).length,v.reduce((t,c)=>t+Math.min(c,5-c),0));
 }
 for(const w of process.argv.slice(2)){
    assert(/^[xXyY]+$/.test(w),"Use only letters x, X, y, Y.");
    const c=relation(w.repeat(5));
    const q=[mod(2*c[31]+c[32]),mod(2*c[31])];
    console.log("root",w,"coordinates",c.join(""),"q",q.join(""));
 }
 }else{
 for(const s of list){
   assert.deepEqual(evalWord(s.repeat(5)),one());
   assert(reduce(u),s);
 }
 }
 assert.equal(nullity(),n-2);
 console.log({independentRoots:list.length,rankAfterRoots:N-nullity(),nullity:nullity()});
 if(n===34)return;
 function charge(s){
  const v=evalWord(s);assert.deepEqual(v.slice(0,35),one().slice(0,35),s);
  return [...v.slice(35)];
 }
 assert.equal(base.length,31);
 assert(base.every(s=>blocks(s)<=4&&s.length<=6));
 assert.deepEqual(charge(r6.repeat(5)),[2,2]);
 assert.deepEqual(charge(r7.repeat(5)),[1,0]);
 assert.deepEqual(charge(defect),[1,0]);
 for(const w of process.argv.slice(2))console.log("direct q",w,charge(w.repeat(5)).join(""));
 const checked=new Map();
 function fifth(s){
   if(!checked.has(s))checked.set(s,charge(s.repeat(5)));
   return checked.get(s);
 }
 const pairs=new Set(["X","Y"]);
 const pw=(i,c)=>i<=2?c.repeat(i):inv(c).repeat(5-i);
 for(let i=1;i<5;i++)for(let j=1;j<5;j++)for(let k=0;k<5;k++)for(let l=0;l<5;l++)
   pairs.add(canonical(pw(i,"x")+pw(j,"y")+pw(k,"x")+pw(l,"y")));
 for(const s of pairs)assert.deepEqual(fifth(s),[0,0],s);
 console.log({pairRepresentatives:pairs.size});
 // Cyclically reduced words in C5*C5 in shortest syllable notation.
 for(let d=1;d<=7;d++){
   let total=0,nonzero=0,off=0;
   function walk(s){
     if(s.length===d){
       if(canonical(s)!==s||/(.)\1\1|xX|Xx|yY|Yy/.test(s+s))return;
       const [a,b]=fifth(s);total++;
       if(a||b)nonzero++;
       if(a!==b)off++;
       if(d<=6)assert.equal(a,b,s);
       if(d<=5)assert.equal(a+b,0,s);
       return;
     }
     for(const i of "xXyY")if(!s||i!==inv(s.at(-1)))walk(s+i);
   }
   walk("");console.log({length:d,total,nonzero,off});
 }
 // A subgroup test for the full inverse image of the left edge.
 function mul(a,b){
  const v=a.slice();u=zero();
  for(let i=1;i<=n;i++)for(let j=0;j<b[i];j++)append(v,i);
  return v;
 }
 const pow=(a,k)=>{let r=one();for(let j=0;j<k;j++)r=mul(r,a);return r;};
 // Every fifth power is central of order dividing five since the quotient is R.
 const inverse=v=>pow(v,24);
 const comm=(a,b)=>mul(inverse(mul(b,a)),mul(a,b));
 const con=(a,b)=>mul(mul(inverse(b),a),b);
 const x=evalWord("x"),y=evalWord("y"),pr=evalWord(p),t=evalWord(b);
 function siftEdge(a,b){
   const tab=Array(37);
   function sift(v,create=false){
    for(let j=1;j<=36;j++)if(v[j]){
      if(!tab[j]){
        if(!create)return v;
        tab[j]=pow(v,[0,1,3,2,4][v[j]]);
        assert.equal(tab[j][j],1);return one();
      }
      v=mul(v,pow(tab[j],5-v[j]));
    }
    return v;
   }
   sift(a,true);sift(b,true);
   for(let j=1;j<=36;j++)if(tab[j])for(let i=1;i<j;i++)if(tab[i])sift(comm(tab[j],tab[i]),true);
   const pivots=tab.flatMap((_,i)=>i);
   assert.equal(pivots.length,14);
   assert(pivots.every(i=>i<=34));
   for(const j of pivots){
      assert.deepEqual(pow(tab[j],5),one());
      for(const i of pivots)if(i<j)assert.deepEqual(sift(comm(tab[j],tab[i])),one());
   }
   assert.deepEqual(sift(a),one());assert.deepEqual(sift(b),one());
   console.log({pivots});
   return sift;
 }
 const left=siftEdge(pr,x);
 const exactSix=["00000010","02000000","12434213","42343112","42212412","12121313"];
 for(const [idx,w] of ["x","y","xy","xyy","xYY","xY"].entries()){
   const v=evalWord(w);
   let row="";
   for(let i=11;i<=14;i++){
     const h=one();h[i]=1;
     let z=h;for(let j=0;j<4;j++)z=comm(z,v);
     const z5=pow(mul(v,h),5);
     assert.deepEqual(z.slice(0,32),one().slice(0,32));
     assert.deepEqual(z.slice(35),z5.slice(35));
     row+=[...z.slice(35)].join("");
   }
   assert.equal(row,exactSix[idx]);console.log("layerSix",w,row);
 }
 for(const j of [32,33,34]){const e=one();e[j]=1;const red=left(e);assert.deepEqual(red,j===33?e:one());console.log("deep",j,[...red.slice(32)]);}
 siftEdge(x,t);
 const E=[y];for(let j=1;j<=5;j++)E.push(comm(E[j-1],x));
 function residual(z){
   const s=left(con(pr,z));
   assert.deepEqual(s.slice(0,35),one().slice(0,35));
   return [...s.slice(35)];
 }
 assert.deepEqual(residual(evalWord(D)),[1,0]);
 const zp=letters("baBAbABabABAbaB","x",b),wp=letters("AbbABBAbbABABBAABAAbb",p,"x");
 const hit=[...inv(zp)+p+zp+inv(wp)].reduce((s,c)=>s.at(-1)===inv(c)?s.slice(0,-1):s+c,"");
 assert(read("../Adjusted.lean").includes('"'+hit+'"'));
 assert.deepEqual(charge(hit),[0,0]);assert.deepEqual(residual(E[4]),[4,0]);
 console.log({adjusted:charge(hit),length:hit.length});
 console.log({defect:charge(defect),fourth:residual(E[4]),r6:fifth(r6),r7:fifth(r7)});
 for(const s of ["baaa","babaa","babba","babaaa","babaab","babbaa","babbab"]){
   const z=[...s].map(c=>c==="a"?x:t).reduce(comm);
   const answer=residual(z);assert.deepEqual(answer,[({baaa:4,babaa:3,babba:4})[s]??0,0]);console.log("transfer",s,answer);
 }
}
check(34);check(36);

