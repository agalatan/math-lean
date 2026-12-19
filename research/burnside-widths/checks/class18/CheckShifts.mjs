// CheckShifts.mjs
// Binary words are strings over 0,1. Coefficients in this check lie in F_5.
import assert from "node:assert/strict";
const add=(a,b,k=1)=>{
  const t=new Map(a);
  for(const [w,z] of b){
    const c=((t.get(w)||0)+k*z+25)%5;
    if(c)t.set(w,c);else t.delete(w);
  }
  return t;
};
const mul=(a,b)=>{let r=new Map;
  for(const [u,c]of a) for(const [v,d]of b)r=add(r,[[u+v,d]],c);
  return r;
};
const br=(a,b)=>add(mul(a,b),mul(b,a),-1);
const atom=s=>new Map([[s,1]]);
const x=atom("0"),y=atom("1");
const D=Array.from({length:5},(_,j)=>{
  const sum=new Map;
  for(let k=32;k<64;++k){
    const s=k.toString(2).slice(1);
    if(s.split("1").length-1===j)sum.set(s,1);
  }
  return br(y,sum);
});
const C=br(y,x); // pi factored out
const generators=[C,...D,br(y,C),br(C,x),...D.map(z=>br(z,x)),br(y,D[4])];
for(let j=1;j<=4;++j)generators.push(add(br(y,D[j-1]),br(D[j],x),-1));
const lead=generators.map(g=>[...g.keys()].sort().at(-1));
assert.equal(new Set(lead).size,18);
assert.deepEqual(lead.slice(-4),["1010000","1100010","1110010","1111010"]);
for(let i=0;i<18;i++)assert.equal(generators[i].get(lead[i]),i===14?4:1);
for(const w of lead.slice(0,14))assert(!w.includes("01")&&w.length!==5);
// Sardinas-Patterson criterion for unique decipherability.
const suffixes=new Set;
for(const a of lead)for(const b of lead)if(a!==b&&a.startsWith(b))suffixes.add(a.slice(b.length));
for(const a of suffixes)for(const b of lead){
  assert.notEqual(a,b);
  if(a.startsWith(b))suffixes.add(a.slice(b.length));
  if(b.startsWith(a))suffixes.add(b.slice(a.length));
}
console.log("18 leading words",lead.join(" "));
console.log("No ambiguity,",suffixes.size,"reachable nonempty suffixes");
console.log("Triple dimensions through weight 19",(6**3-6)/3,"+",6*6*12,"=",70+6*6*12);

