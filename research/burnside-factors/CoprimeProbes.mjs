// research/burnside-factors/CoprimeProbes.mjs
// Exact HWW arithmetic and literal free-product fifth-power certificates.
import assert from 'node:assert/strict';
import {
  size, one, basis, a, h, first, mul, pow, inv, bracket,
  extend, apply, checkImages,
} from '../burnside-pentagon/collect.mjs';

const theta=extend(pow(a,2),pow(h,2)), alpha=extend(pow(a,2),h);
const xInv=extend(pow(a,4),h), swap=extend(h,a);
for(const s of [theta,alpha,xInv,swap]) checkImages(s);
const inverse=[0,1,3,2,4];
function fix(B,s) {
  const d=g=>mul(inv(g),apply(s,g));
  for(let i=1;i<=size;++i) {
    const values=B.map(b=>{
      const c=d(b);
      assert(c.slice(1,i).every(k=>k===0));
      return c[i];
    });
    const k=values.findLastIndex(v=>v!==0);
    if(k<0) continue;
    const t=pow(B[k],inverse[values[k]]);
    assert.equal(d(t)[i],1);
    B=B.flatMap((b,j)=>{
      if(j===k)return [];
      const c=mul(b,inv(pow(t,values[j])));
      assert.equal(first(c),first(b));
      assert(d(c).slice(1,i+1).every(k=>k===0));
      return [c];
    });
  }
  for(const b of B)assert.deepEqual(d(b),one);
  return B;
}
const R=Array.from({length:size},(_,i)=>basis(i+1));
const F=fix(R,theta), H=fix(F,xInv), J=fix(H,swap);
assert.deepEqual(F.map(first),[6,7,8,19,20,21,22,34]);
assert.deepEqual(H.map(first),[7,20,21,34]);
assert.deepEqual(J.map(first),[20,34]);
const inverted=[];
for(let i=0;i<5;i++)for(let j=0;j<5;j++) {
  const c=mul(pow(J[0],i),pow(J[1],j));
  if(apply(alpha,c).every((v,k)=>v===inv(c)[k])) inverted.push(c);
}
assert.equal(inverted.length,5);
for(const c of inverted) assert(c.slice(1,34).every(k=>k===0));
assert(inverted.some(c=>c[34]===1));
assert.deepEqual(bracket(basis(34),a),one);
assert.deepEqual(bracket(basis(34),h),one);
console.log(JSON.stringify({thetaPivots:F.map(first),A8Pivots:H.map(first),
  swapPivots:J.map(first),antiCount:inverted.length}));

// D word convention: +/- selects x/y, absolute value is exponent 1..4.
// No quotient laws besides x^5=y^5=1 in any word/certificate operation.
const red=(...ws)=> {
  const o=[];
  for(const w of ws)for(const k of w) {
    assert(k!==0&&Math.abs(k)<5);
    if(!o.length||Math.sign(o.at(-1))!==Math.sign(k))o.push(k);
    else {const q=(o.pop()+k)%5;if(q)o.push(q);}
  }
  return o;
};
const wi=w=>w.slice().reverse().map(k=>Math.sign(k)*(5-Math.abs(k)));
const wp=(w,n)=>red(...Array(Math.abs(n)).fill(n<0?wi(w):w));
const con=(u,v)=>red(u,v,wi(u));
const act=(w,u,v,swap=false)=>w.map(k=>
  (swap?-1:1)*Math.sign(k)*(Math.abs(k)*(k>0?u:v)%5));
const th=w=>act(w,2,2);
const th2=w=>act(w,4,4);
const muWord=(w,s)=>red(w,wp(red(wi(w),s(w)),-2));
const nuWord=(w,s)=>wp(red(wi(w),s(w)),2);
const gen=[a,h].map(g=>[null,...[1,2,3,4].map(i=>pow(g,i))]);
const value=w=>w.reduce((g,k)=>mul(g,gen[k>0?0:1][Math.abs(k)]),one);
const mu=(g,M)=>mul(g,pow(mul(inv(g),apply(M,g)),3));
const nu=(g,M)=>pow(mul(inv(g),apply(M,g)),2);

// Squaring-fixed projection and a three-root certificate.
// With a=w^-1 th^2(w), u=w a^-2, b=u^-1 th(u), v=u b^-2,
// th^2(u)=u a^5 and th(b)=b^-1 a^5 in D. Therefore
// th(v)v^-1 = u (b a^-5 b^-1)(b^2 a^-5 b^-2)b^5 u^-1.
function project(w) {
  const A=red(wi(w),th2(w)), u=red(w,wp(A,-2));
  assert.deepEqual(th2(u),red(u,wp(A,5)));
  const B=red(wi(u),th(u)), v=red(u,wp(B,-2));
  assert.deepEqual(th(B),red(wi(B),wp(A,5)));
  const roots=[con(red(u,B),wi(A)),con(red(u,wp(B,2)),wi(A)),con(u,B)];
  const check=red(...roots.map(r=>wp(r,5)));
  assert.deepEqual(check,red(th(v),wi(v)));
  return {v,roots};
}

const s=[4,-1,3,-3,1,-3],t=[1,-2,2,-3];
const U=project(s),V=project(t),c=red(U.v,wi(V.v));
const roots=[...U.roots,...V.roots.slice().reverse().map(r=>con(c,wi(r)))];
assert.equal(c.length,199);
assert.deepEqual(value(c),pow(basis(34),4));
assert.deepEqual(red(...roots.map(r=>wp(r,5))),red(th(c),wi(c)));
assert.deepEqual(roots.map(r=>r.length),[61,161,51,279,493,433]);
let radius=0;
for(let j=-2;j<=2;j++) {
  const w=wp(c,j);
  const rs=j>=0?Array.from({length:j},(_,i)=>roots.map(r=>con(wp(c,i),r))).flat():
    Array.from({length:-j},(_,i)=>roots.slice().reverse().map(r=>con(wp(c,-i-1),wi(r)))).flat();
  assert.deepEqual(red(...rs.map(r=>wp(r,5))),red(th(w),wi(w)));
  assert.deepEqual(value(w),pow(basis(34),(4*j%5+5)%5));
  const max=Math.max(0,...rs.map(r=>r.length));
  radius=Math.max(radius,max);
  console.log(JSON.stringify({j,length:w.length,rootCount:rs.length,radius:max}));
}
assert.equal(radius,953);

// A seed for the further swap-fixed, alpha-inverted sector. In B,
// first fix alpha^2 and theta^2; alpha acts involutively there.
// After anti-projecting alpha, fix theta, then swap.
const seed=[-1,1,-1,2,-1], a2=w=>act(w,4,1), al=w=>act(w,2,1), sw=w=>act(w,1,1,true);
const z=muWord(muWord(nuWord(muWord(muWord(seed,a2),th2),al),th),sw);
assert.equal(z.length,5855);
assert.deepEqual(value(z),pow(basis(34),4));
const zR=value(z);
assert.deepEqual(apply(theta,zR),zR);
assert.deepEqual(apply(xInv,zR),zR);
assert.deepEqual(apply(swap,zR),zR);
assert.deepEqual(apply(alpha,zR),inv(zR));
console.log(JSON.stringify({seed,symmetricWordLength:z.length,restrictedCoordinate:zR[34]}));

// Recheck the involution projection identities and the symmetric
// decomposition on a nonabelian finite control (the marked HWW group).
for(const g of [a,h,mul(a,h),bracket(a,h),...R]) {
  const f=mu(g,xInv),d=nu(g,xInv);
  assert.deepEqual(mul(f,d),g);
  assert.deepEqual(apply(xInv,f),f);
  assert.deepEqual(apply(xInv,d),inv(d));
  const v=mul(pow(f,3),d,inv(pow(f,3)));
  assert.deepEqual(mul(pow(f,3),v,pow(f,3)),g);
  assert.deepEqual(apply(xInv,v),inv(v));
}
const yInv=extend(a,pow(h,4)), X0=fix(R,xInv), Y0=fix(R,yInv), A0=fix(X0,yInv);
const sectors=[A0.length,X0.length-A0.length,Y0.length-A0.length,size-X0.length-Y0.length+A0.length];
console.log(JSON.stringify({inversionFixedPivots:A0.map(first),signSectorLog5:[...sectors]}));
const beta=extend(a,pow(h,2)), AX=fix(A0,alpha), BY=fix(A0,beta), T0=fix(AX,beta);
const sectors0=[T0.length,AX.length-T0.length,BY.length-T0.length,A0.length-AX.length-BY.length+T0.length];
assert.deepEqual(sectors,[8,9,9,8]);assert.deepEqual(sectors0,[2,2,2,2]);
console.log(JSON.stringify({A0SignSectorLog5:sectors0,torusFixedPivots:T0.map(first)}));

// Two involution-fixed words in the finite residual. The group-theoretic
// sufficiency of their joint vanishing is the Engel criterion, not a
// computation in the restricted quotient.
const Y=[-1], X=[1], cm=(w,v)=>red(wi(w),wi(v),w,v);
let e=X;
for(let i=0;i<6;i++)e=cm(e,Y);
const ey=red(wi(Y),e,Y), m0=muWord(e,th2), m1=muWord(ey,th2);
for(const w of [e,ey,m0,m1])assert.deepEqual(value(w),one);
console.log(JSON.stringify({engel6Syllables:e.length,conjugateSyllables:ey.length,
  midpointSyllables:[m0.length,m1.length]}));
const bothInv=extend(pow(a,4),pow(h,4)), D0=fix(R,bothInv);
assert.deepEqual([X0.length,Y0.length,D0.length],[17,17,16]);
console.log(JSON.stringify({involutionFixedLog5:[X0.length,Y0.length,D0.length]}));
