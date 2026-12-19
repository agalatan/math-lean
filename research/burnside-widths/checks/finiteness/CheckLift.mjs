// CheckLift.mjs
// The transcribed Havas–Wall–Wamsley table is read from HWW.json.
// Given the marked finite presentation, this computes the midpoint product
// on its two canonical generators. No ordinary-group vanishing is assumed.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';

const rules = JSON.parse(readFileSync(new URL('HWW.json', import.meta.url), 'utf8'));
const comm = Array.from({length:35}, () => Array(35).fill([]));
for (const [[j,i],w] of rules) comm[j][i] = w;

function append(v,i) {
  v[i]=(v[i]+1)%5;
  let j=i+1;
  while (j<=34 && (!v[j] || !comm[j][i].length)) j++;
  if (j>34) return;
  const old=v.slice();
  v.fill(0,j);
  for (;j<=34;j++) for(let n=0;n<old[j];n++) {
    append(v,j);
    for(const k of comm[j][i]) append(v,k);
  }
}
function mul(...words) {
  const v=new Uint8Array(35),w=[];
  for(const a of words) for(const i of a) append(v,i);
  for(let i=1;i<=34;i++) for(let k=0;k<v[i];k++) w.push(i);
  return w;
}
const sq=a=>mul(a,a), cube=a=>mul(a,a,a), inv=a=>sq(sq(a));
const a=[1], t=[2], b=mul(sq(a),inv(t));
let z=[], p=[], h=a;
for(let i=0;i<5;i++){
  const g=mul(z,b,inv(z),t);
  const mid=mul(h,inv(t),h,t);
  p=mul(p,h);
  z=mul(inv(sq(t)),sq(g),z,inv(sq(b)));
  h=cube(mid);
  console.log('Step', i+1, 'product', p.join(',')||'identity');
}
assert.deepEqual(z,[]);
assert.deepEqual(p,[]);
assert.deepEqual(h,a);
console.log('All three finite calculations passed.');

// For the Engel computation switch roles to (first entry, conjugator)=(g2,g1).
const bracket=(u,v)=>mul(inv(u),inv(v),u,v);
let v=t;
for(let i=0;i<5;i++) v=bracket(v,a);
assert.deepEqual(v,[23,23,29,29,29,29,32,32]);
console.log("E5(g2,g1)",v);
const C=u=>{
  const d=bracket(u,a);
  return mul(sq(mul(d,inv(a),d,a)),d);
};
let u=C(t);
for(let i=0;i<3;i++) u=bracket(u,a);
assert.deepEqual(u,[]);
const second=C(C(t));
console.log("C^2(g2)",second);
assert.notDeepEqual(second,[]);
assert.deepEqual(bracket(second,a),[]);
assert.deepEqual(C(second),[]);
console.log("Midpoint test passed.");
