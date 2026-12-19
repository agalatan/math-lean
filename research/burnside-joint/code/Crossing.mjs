// research/burnside-joint/code/Crossing.mjs
// In the truncated free associative algebra over F_5 use geometric inverses.
// No quotient relations need be used to calculate the three coefficients.
import assert from 'node:assert/strict';
const mod=n=>(n%5+5)%5;
const sum=(...terms)=>{
 const result={};
 for(const [w,k] of terms){
  if(w.length>5) continue;
  const a=mod((result[w]||0)+k);
  if(a)result[w]=a;
  else delete result[w];
 }
 return result;
};
const mul=(...args)=>args.reduce((a,b)=>sum(...Object.entries(a).flatMap(
 ([w,k])=>Object.entries(b).map(([z,l])=>[w+z,k*l]))));
const minusOne=a=>sum(...Object.entries(a),['',-1]);
function inv(a){
 const z=minusOne(a),terms=[['',1]];
 let b={'':1};
 for(let i=1;i<=5;i++){
  b=mul(b,z);
  for(const [w,k] of Object.entries(b))terms.push([w,i%2?-k:k]);
 }
 return sum(...terms);
}
const by=(a,b)=>mul(inv(b),a,b),br=(a,b)=>mul(inv(a),by(a,b));
const el=z=>({'':1,[z]:1}),X=el('X'),G=el('G'),U=el('U');
function rel(x,u,g){
 const h=by(inv(x),g),y=mul(x,inv(by(x,inv(u))));
 return [br(x,mul(by(y,h),inv(y))), br(by(y,h),mul(by(x,h),inv(x))),br(br(x,y),h)].map(minusOne);
}
const [a,b,q]=rel(X,U,G);
const [r]=rel(by(inv(X),G),by(U,mul(G,G)),inv(G));
const at=w=>['XUGXX','XXUGX','UXXX'].map(z=>w[z]||0);
const low=w=>Object.fromEntries(Object.entries(w).filter(([z])=>z.length<5));
const f=w=>{const [i,j,k]=at(w);return mod(i-j+3*k)};
assert.deepEqual(low(a),{XXXU:1,XXUX:2,XUXX:3,UXXX:4});
assert.deepEqual(low(a),low(q));
assert.deepEqual(low(b),{});
assert.deepEqual(low(r),{XXXU:4,XXUX:3,XUXX:2,UXXX:1});
assert.deepEqual([at(a),at(r),at(q)],[[4,1,4],[1,4,1],[0,1,4]]);
assert.deepEqual([f(a),f(r),f(q)],[0,0,1]);
for(const h of [a,r])for(const z of ['X','U','G']){
 assert.equal(f(mul({[z]:1},h)),0);
 assert.equal(f(mul(h,{[z]:1})),0);
}
console.log('Coefficients verified for both crossings and the reflected relation.',[at(a),at(r),at(q)]);
