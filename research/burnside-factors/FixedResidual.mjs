// research/burnside-factors/FixedResidual.mjs
// Exact free-product identities and restricted coordinates for the fixed residual.
import assert from 'node:assert/strict';
import {one,a,h,mul,pow,inv,extend,apply,first} from '../burnside-pentagon/collect.mjs';

const spelling="xYxyXYXXyXXYXXyXYxyxYXyXYxyxxYxxyxxYxyXYXy";
const flip=w=>[...w].map(c=>c===c.toUpperCase()?c.toLowerCase():c.toUpperCase()).join('');
const red=(...ws)=>{const o=[];for(const w of ws)for(const k of w){
  assert(k!==0&&Math.abs(k)<5);
  if(!o.length||Math.sign(o.at(-1))!==Math.sign(k))o.push(k);
  else{const q=(o.pop()+k)%5;if(q)o.push(q)}
}return o};
const wi=w=>w.slice().reverse().map(k=>Math.sign(k)*(5-Math.abs(k)));
const wp=(w,n)=>red(...Array(Math.abs(n)).fill(n<0?wi(w):w));
const si=w=>w.map(k=>Math.sign(k)*(5-Math.abs(k)));
const con=(u,v)=>red(u,v,wi(u));
const encode=w=>red([...w].map(c=>({x:1,X:4,y:-1,Y:-4})[c]));
const gen=[a,h].map(g=>[null,...[1,2,3,4].map(i=>pow(g,i))]);
const val=w=>w.reduce((g,k)=>mul(g,gen[k>0?0:1][Math.abs(k)]),one);
const s=extend(pow(a,4),pow(h,4));
assert.equal(spelling.length,42);
const half=spelling.slice(0,21);
assert.equal(spelling,half+flip(half));
const p=encode(half),q=si(p),w=red(p,q),d=red(wi(q),p);
const m=red(p,wp(d,2));
assert.deepEqual(m,red(p,wi(q),p,wi(q),p));
assert.deepEqual(w,red(m,con(wp(d,-2),m),wp(d,-5)));
assert.deepEqual(m,red(con(p,wi(w)),con(wp(p,3),wi(w)),wp(p,5)));
const root=red(q,wi(p));
assert.deepEqual(red(si(m),wi(m)),wp(root,5));
assert.deepEqual(val(w),one);assert.deepEqual(val(m),one);
assert.equal(p.length,18);assert.equal(w.length,36);assert.equal(m.length,86);assert.equal(root.length,35);
console.log(JSON.stringify({half,pLength:p.length,wLength:w.length,mLength:m.length,symmetryRootLength:root.length}));
for(let j=-2;j<=2;j++){
  const roots=j>=0?Array.from({length:j},(_,i)=>con(wp(m,i),root)):
    Array.from({length:-j},(_,i)=>con(wp(m,-i-1),wi(root)));
  const u=wp(m,j);
  assert.deepEqual(red(...roots.map(r=>wp(r,5))),red(si(u),wi(u)));
  console.log(JSON.stringify({j,syllables:u.length,roots:roots.map(r=>r.length)}));
}


// A second marking-only construction, without assuming special symmetry of w.
let A=[1],B=[-1],sign=-1;
const records=[];
for(let i=1;i<=5;i++){
  if(sign===-1){
    if(i===5)B=wi(B);
    // u=AB, d=u^-1 s(u)=B^-1 A^-2 B^-1 in this sign sector.
    const u=red(A,B),t=red(wi(B),wp(A,-2),wi(B));
    A=red(u,wp(t,-2));B=t;sign=1;
  }else{
    if(i===4)A=wi(A);
    // (A^(B^-1))^-1 A^B.
    A=red(B,wi(A),wp(B,-2),A,B);sign=-1;
  }
  const g=val(A),b=val(B);
  assert.deepEqual(apply(s,g),sign===1?g:inv(g));
  assert.deepEqual(apply(s,b),inv(b));
  records.push([i,sign,A.length,B.length,first(g)]);
}
assert.deepEqual(records,[[1,1,6,3,3],[2,-1,17,3,4],[3,1,63,27,6],
  [4,-1,91,27,16],[5,1,339,143,-1]]);
assert.deepEqual(val(A),one);
console.log(JSON.stringify({alternating:records}));
// The half in the index-five kernel on x_i=x^(y^i), i modulo five.
const palindrome=(u,v)=>red(u,v,wi(u),wp(v,-2),wp(u,-2),wp(v,-2),wi(u),v,u);
const X=[1],Y=[-1],Z=red(wi(Y),X,Y);
const P=palindrome(X,Z);
assert.deepEqual(p,red(P,wi(Y)));
assert.deepEqual(w,red(P,wi(palindrome(Z,X))));
const independent=red(palindrome(X,Y),wi(palindrome(Y,X)));
assert.equal(independent.length,18);
assert.equal(first(val(independent)),15);
console.log(JSON.stringify({adjacentKernelSyllables:9,independentDifferencePivot:first(val(independent))}));

