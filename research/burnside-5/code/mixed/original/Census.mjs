// Burnside-Mixed/Census.mjs
import assert from 'node:assert/strict';
// (k,f) sends e_j to zeta^f(j) e_(j+k), followed by coordinates in UT_3.
const id=[0,[0,0,0,0,0],0,0,0], c=[1,id[1],1,0,0], d=[1,[0,1,2,3,4].map(j=>(3*j*j+3*j)%5),0,1,0];
function mul([k,f,a,b,h],[l,g,u,v,w]){
  return [(k+l)%5,g.map((t,j)=>(t+f[(j+l)%5])%5),(a+u)%5,(b+v)%5,(h+w+a*v)%5];
}
const key=t=>t.slice(0,2).flat().join(''), image=t=>t.slice(2).join('');
const group=new Map([[key(id),id]]);
for(const t of group.values()) for(const s of [c,d]){
  const z=mul(t,s);
  if(group.has(key(z))) assert.equal(image(z),image(group.get(key(z))));
  else group.set(key(z),z);
}
assert.equal(group.size,625);
const probes=new Map([['',id]]);
function visit(t,w,n,s){
 if(!n)return;
 for(let i=1;i<=4;i++){
   t=mul(t,s==='c'?c:d);
   const v=w+(i<=2?s.repeat(i):s.toUpperCase().repeat(5-i));
   probes.set(v,t);visit(t,v,n-1,s==='c'?'d':'c');
 }
}
for(const s of ['c','d'])visit(id,'',4,s);
assert.equal(probes.size,681);
function count(f){
 let n=0;const m=new Map();
 for(const t of probes.values()){
   const i=f(t),v=m.get(i)??0;n+=v;m.set(i,v+1);
 }
 return [m.size,n];
}
const r=count(image),model=count(key);
console.log({probes:probes.size,finite:r,auxiliary:model,excluded:r[1]-model[1]});
assert.deepEqual(r,[125,1696]);assert.equal(model[1],384);
const a=probes.get('DCdC'),b=probes.get('CDCd');
assert.equal(image(a),image(b));assert.notEqual(key(a),key(b));
console.log('DCdC and CDCd',key(a),key(b),image(a));

// A concrete exponent-five group separating every probe. Store the coefficients
// of binary words up to length four with a leading 1 as the address delimiter.
function tensor(w){
 const v=new Uint8Array(32);v[1]=1;
 for(const i of w)for(let k=0;k<(i===i.toUpperCase()?4:1);k++){
   for(let j=15;j>0;j--){
     const u=2*j+Number(i.toLowerCase()==='d');
     v[u]=(v[u]+v[j])%5;
   }
 }
 return v.join('');
}
assert.equal(new Set([...probes.keys()].map(tensor)).size,681);
console.log('All 681 images distinct in the tensor group through degree four.');
