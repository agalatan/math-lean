// codex-2f29. Marked S65 inputs in the finite HWW quotient.
import assert from 'node:assert/strict';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
if (process.argv.length !== 3) throw Error('Run node Marked.mjs ROOT');
const location = resolve(process.argv[2], 'research/burnside-5/code/shear/alternatingRows.mjs');
const {M:a, N:b, comm, conj, mul, inv, power, key, normal, flag, tail} = await import(pathToFileURL(location));

function inner(m,n) {
  return comm(m,power(conj(m,n),2));
}
function defect(m,n) {
  return comm(inner(m,n),mul(inv(power(n,2)),m));
}
function edge(m,t) {
  const n=conj(m,t), q=power(n,2), z=conj(m,power(conj(m,n),2));
  const X=mul(z,conj(m,q)), Y=mul(m,conj(z,q)), V=mul(inv(Y),X);
  assert.deepEqual(V,conj(defect(m,n),q));
  return comm(V,mul(inv(Y),power(t,2)));
}

const t=conj(a,b), n=conj(a,t), d=defect(a,n);
const zero=power(a,0);
assert.notDeepEqual(d,zero);
for (const x of [a,t,n]) assert.deepEqual(comm(d,x),zero);
assert.notDeepEqual(comm(d,b),zero);
assert.deepEqual(conj(defect(inv(a),conj(inv(a),inv(t))),t),defect(inv(n),inv(a)));
for (let j=0;j<5;j++) assert.deepEqual(edge(a,mul(power(a,j),t)),zero);
console.log('d',key(d),'[d,b]',key(comm(d,b)),'five shifted marked defects vanish');

// Finite transfer of the shifted relation, independently of the order bound.
function shifted(m,n) {
  return comm(comm(m,conj(m,n)),mul(power(m,2),n));
}
const m1 = conj(a,b), m2 = conj(a,power(b,2));
const product = mul(inner(a,b),comm(inv(m2),inv(power(m1,2))));
const I = defect(a,b), S = shifted(a,b);
const pivots = [6,...tail(9)];
for (const words of [[I],[S],[product],[I,S,product]]) {
  assert.deepEqual(flag(normal(words)),pivots);
}
console.log('normal closures in the finite image, common log5 index',34-pivots.length);
