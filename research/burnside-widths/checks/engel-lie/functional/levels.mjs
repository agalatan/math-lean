// functional/levels.mjs
// Run with Node.js >= 20. No dependencies.
// In Z[z]/(Phi_5(z)), (125) = (z - 1)^12. All group operations
// use four coefficients modulo 125 followed by exact divisions of a lift.
import assert from 'node:assert/strict';
const mod = (x, p = 125) => ((x % p) + p) % p;
const scalar = n => [mod(n),0,0,0];
const z = [0,1,0,0];
const add = (a,b) => a.map((v,i)=>mod(v+b[i]));
const neg = a => a.map(v=>mod(-v));
function times(a,b,reduce=true) {
  const c=[0,0,0,0,0];
  for(let i=0;i<4;i++) for(let j=0;j<4;j++) c[(i+j)%5]+=a[i]*b[j];
  return c.slice(0,4).map(t=>reduce?mod(t-c[4]):t-c[4]);
}
const residue=a=>mod(a.reduce((s,t)=>s+t,0),5);
function divideByUniformizer(a) {
  // (z-1)(-4-3z-2z^2-z^3)=5
  return times(a,[-4,-3,-2,-1],false).map(t=>{
    assert(Number.isSafeInteger(t/5));
    return t/5;
  });
}
const matrix = m=>m.flat().map(x=>typeof x==='number'?scalar(x):x);
const I=matrix([[1,0,0],[0,1,0],[0,0,1]]);
function multiply(a,b) {
  return a.map((_,n)=>[0,1,2].map(j=>
    times(a[n-n%3+j],b[j*3+n%3])
  ).reduce(add));
}
const product=(...args)=>args.reduce(multiply,I);
function leading(g) {
  let diff=g.map((e,i)=>add(e,neg(I[i])));
  for(let m=0;m<12;m++){
    const coefficient=diff.map(residue);
    if(coefficient.some(t=>t!==0))return [m,coefficient];
    diff=diff.map(divideByUniformizer);
  }
  throw Error('All twelve coefficients vanished');
}
// Keep a matrix together with its inverse.
function reflection(g){
  const h=product(g,g,g,g);
  assert.deepEqual(product(g,h),I);
  return [g,h];
}
const inv=([g,h])=>[h,g];
function pairProduct(...args) {
  const g=product(...args.map(a=>a[0]));
  const h=product(...args.map(a=>a[1]).reverse());
  assert.deepEqual(product(g,h),I);
  return [g,h];
}
const bracket=(a,b)=>pairProduct(a,b,inv(a),inv(b));
const S=reflection(matrix([[z,1,0],[0,1,0],[0,0,1]]));
const T=reflection(matrix([[1,0,0],[neg(z),z,1],[0,0,1]]));
const U=reflection(matrix([[1,0,0],[0,1,0],[0,neg(z),z]]));
const A=pairProduct(U,inv(S));
const B=pairProduct(T,A,inv(T));
const C=bracket(A,B);
const D=pairProduct(A,A,B,B);
const W=pairProduct(D,D,D,D,D);
const W1=pairProduct(S,W,inv(S));
const words={A,B,C,W,W1};
function word(s) {
  if(words[s])return words[s];
  assert(['a','b'].includes(s[0]));
  return bracket(s[0]==='a'?A:B,word(s.slice(1)));
}
function rank(rows){
  const a=rows.map(r=>r.slice());
  let pivot=0;
  for(let j=0;j<9;j++){
    const i=a.findIndex((r,k)=>k>=pivot&&r[j]!==0);
    if(i===-1)continue;
    [a[pivot],a[i]]=[a[i],a[pivot]];
    a[pivot]=a[pivot].map(t=>mod(t*a[pivot][j]**3,5));
    for(let k=pivot+1;k<a.length;k++){
      a[k]=a[k].map((t,l)=>mod(t-a[k][j]*a[pivot][l],5));
    }
    pivot++;
  }
  return pivot;
}
function layer(m,labels){
  const rows=labels.map(label=>{
    const [order,row]=leading(word(label)[0]);
    assert.equal(order,m,label);
    return row;
  });
  assert.equal(rank(rows),labels.length);
  console.log('layer',m,'rank',labels.length,
    labels.map((s,i)=>s+'='+rows[i].join('')).join(' '));
}
layer(0,['A','B']);
layer(1,['C','aC','bC']);
layer(2,['aaC','abC','bbC','baaC','bbaC']);
layer(3,['aaaC','bbbC','bbaaC']);
layer(4,['aaaaC','baaaC','bbbbC','W','W1']);
layer(4,['W','W1']);
layer(5,['aW','bW','aW1']);
layer(6,['abW1','bbW1','aaaW','baaW','abaW']);
layer(7,['bbbW1','baabW1','ababW1']);
layer(8,['aaaaW','aaabW','aaaaW1','aaabW1','bbbbW1']);
