// codex-8e3d, #145. Exact width lower bounds in the ordinary problem,
// matching witnesses only in the HWW group. See TEN.md.
import assert from 'node:assert/strict';
import {writeFileSync} from 'node:fs';
import {M,N,gen,comm,conj,mul,inv,power,normal,flag,key,tail} from './alternatingRows.mjs';

const unit=()=>power(M,0);
const word=xs=>xs.reduce(mul,unit());
const g=mul(power(N,3),M), A=comm(M,power(conj(M,N),2)), I=comm(A,g);
const B=comm(inv(conj(M,power(N,2))),inv(power(conj(M,N),2)));
const S=comm(comm(M,conj(M,N)),mul(power(M,2),N));
const row=(x,t)=>[0,1,2,3,4].map(i=>conj(x,power(t,i)));
const [a,b,c,d,e]=row(g,N);
const [n0,n1,n2,n3]=row(N,M);
const P=mul(n0,inv(n1)),P1=conj(P,M),P2=conj(P1,M);
const ten=word([inv(d),inv(a),e,d,b,c,a,inv(b),inv(c),inv(e)]);
const tests={
  ten, AB:mul(A,B), S, cd:comm(a,mul(c,d)),
  p:comm(inv(P),P1), p2:comm(inv(P),mul(P1,P2)), AA:comm(A,conj(A,N))
};
assert.deepEqual(tests.p,word([n0,inv(n1),n2,inv(n0),n1,inv(n2)]));
assert.deepEqual(tests.p2,word([n0,inv(n1),n3,inv(n0),n1,inv(n3)]));
const H=normal([I]);
assert.deepEqual(flag(H),[6,...tail(9)]);
const extra=[comm(d,mul(power(a,2),e)),mul(inv(A),mul(power(a,2),inv(mul(c,d))))];
assert.deepEqual(flag(normal([I,...Object.values(tests),...extra])),flag(H));

// Compute the whole conjugacy orbit modulo gamma_8. Coordinates 6..18
// add on gamma_4. Verify this on the basis by triangular collection.
const basis=Array.from({length:13},(_,i)=>gen(i+6));
for(const x of basis)for(const y of basis)
  assert(!comm(x,y).slice(1,19).some(Boolean));
function project(x){
  assert(!x.slice(1,6).some(Boolean));
  return x.slice(6,19).join('');
}
const seen=new Map([[project(I),I]]);
for(const x of seen.values())for(const h of [M,N]){
  const y=conj(x,h);
  if(!seen.has(project(y)))seen.set(project(y),y);
}
assert.equal(seen.size,3125);
const vectors=Array.from(seen.keys(),s=>Array.from(s,Number));
// Index candidate summands by their first eight coordinates. For the
// actual exclusions we only need triples with prescribed coefficients.
// The shorter prefix uniquely fixes a bucket, not the whole vector.
const buckets=new Map();
for(const v of vectors){
  const k=v.slice(0,8).join('');
  if(!buckets.has(k))buckets.set(k,[]);
  buckets.get(k).push(v);
}
assert.equal(buckets.size,125);
const reciprocal=[0,1,3,2,4];
function difference(t,i,x,j,y,k,l=13){
  let s='';
  for(let r=0;r<l;r++)s+=((35+t[r]-i*x[r]-j*y[r])*reciprocal[k])%5;
  return s;
}
function possible(t,coeffs){
  const [i,j,k]=coeffs;
  if((coeffs.reduce((x,y)=>x+y)*vectors[0][0]-t[0])%5)return false;
  if(!j)return seen.has(difference(t,0,t,0,t,i));
  if(!k)return vectors.some(x=>seen.has(difference(t,i,x,0,t,j)));
  for(const X of buckets.values())for(const Y of buckets.values()){
    const s=difference(t,i,X[0],j,Y[0],k,8);
    if(!buckets.has(s))continue;
    for(const x of X)for(const y of Y)
      if(seen.has(difference(t,i,x,j,y,k)))return true;
  }
  return false;
}
function exclude(t,limit,weights,tuple=[]){
  if(tuple.length)assert(!possible(t,tuple));
  if(tuple.length<limit)for(const i of weights)
    if(i>=(tuple.at(-1)??0))exclude(t,limit,weights,tuple.concat(i));
}

// First digit of each entry = exponent. Remaining digits = conjugator
// coordinates starting at g1 (trailing zeros omitted).
const witnesses={
  ten:['4100002102140013133','1012100140204144244','1340314032124400423','13042042130434344'],
  AB:['121210200102403403','1241440024100404211','1023323001301233402'],
  S:['410000340310014033','421210424224133241','4313110311123003141','4241240140300422121'],
  cd:['1020000113434022103','113130121203120304','4441231124413131313'],
  p:['4000000004034103222','1110321041133301301','1302414314420040343','4113322112233104241'],
  p2:['4010003404233324422','1212244311032120011','124043034321422232','4040403003411220244']
};
const powers={
  ten:['1221230200441110014','3000314421030123302','3110002034314401343'],
  S:['2110002301024003112','2040304033213010043','2022241042432040112']
};
function check(name,inputs){
  const got=word(inputs.map(s=>{
    assert(/^[1-4][0-4]{0,34}$/.test(s));
    const u=unit();u.set(Array.from(s.slice(1),Number),1);
    return conj(power(I,Number(s[0])),u);
  }));
  assert.deepEqual(got,tests[name],name);
}
for(const [name,inputs] of Object.entries(witnesses)){
  const target=Array.from(project(tests[name]),Number);
  assert(target.some(Boolean));
  check(name,inputs);
  assert(inputs.every(s=>s[0]==='1'||s[0]==='4'));
  const opt=powers[name]??inputs;
  check(name,opt);
  exclude(target,opt.length-1,[1,2,3,4]);
  if(opt.length<inputs.length)exclude(target,inputs.length-1,[1,4]);
  console.log(name,'signed',inputs.length,'powers',opt.length);
}

// The two-conjugate certificate for AA uses literal words on m,n.
const ev=s=>word([...s].map(x=>({a:M,A:inv(M),b:N,B:inv(N)})[x]));
const pairs=[
  [false,"AbabABaaBAABa","bAABAbbABBAABa"],
  [true,"bbAABaBabaaBaB","ABaaBAAbaBAbA"],
  [true,"BABaabAbbaBaaB","aBBAbaaBaBAbab"],
  [true,"aabaBaaBAAbaBA","baBBaabaBAbABa"],
  [true,"BABBABabABaBAB","bbAbABBAAbbaab"]
];
for(const [right,u,v] of pairs){
  const pos=conj(I,ev(u)), neg=inv(conj(I,ev(v)));
  assert.deepEqual(tests.AA,right?mul(neg,pos):mul(pos,neg));
}
assert(tests.AA.some(Boolean)&&tests.AA[6]===0&&I[6]!==0);
console.log('AA signed 2 powers 2');

// In H of class at most two, x + y = x y [x,y]^2. Build matrices
// for conjugation and affine translations in this vector space.
if(process.argv.length>2){
  assert(process.argv.length===4&&process.argv[2]==='--matrix');
  const brackets=H.flatMap((x,i)=>H.slice(0,i).map(y=>comm(x,y)));
  for(const w of brackets)for(const h of H)assert.deepEqual(comm(w,h),unit());
  const add=(x,y)=>mul(mul(x,y),power(comm(x,y),2));
  function log(v){
    const out=[];
    for(const h of H){
      const k=v[h.findIndex(Boolean)];out.push(k);
      if(k)v=add(v,power(h,5-k));
    }
    assert.deepEqual(v,unit());
    return out.join('');
  }
  const lines=[log(I)];
  for(const x of [M,inv(M),N,inv(N)])for(const h of H)lines.push(log(conj(h,x)));
  for(const k of [3,2]){
    lines.push(log(tests.AA));
    for(const h of H)lines.push(log(mul(h,power(comm(tests.AA,h),k))));
  }
  writeFileSync(process.argv[3],lines.join('\n')+'\n',{flag:'wx'});
}
