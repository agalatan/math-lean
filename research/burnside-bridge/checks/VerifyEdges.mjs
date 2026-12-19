// checks/VerifyEdges.mjs
import assert from 'node:assert/strict';
import {readFileSync} from "node:fs";const table=JSON.parse(readFileSync(new URL("./HWW.json",import.meta.url)))
const rel = Array.from({length: 35}, () => Array(35));
for (const [[i, j], tail] of table) rel[i][j] = tail;
const zero = () => Array(35).fill(0);
const e = i => { const v = zero(); v[i] = 1; return v; };
const all = Array.from({length: 35}, (_, i) => i);

function append(a, i) {
  a[i] = (a[i] + 1) % 5;
  let j = i + 1;
  while (j <= 34 && (!a[j] || !rel[j][i])) ++j;
  if (j === 35) return;
  const tail = a.slice(j);
  a.fill(0, j);
  for (let k = j; k <= 34; ++k)
    for (let n = tail[k-j]; n > 0; --n) {
      append(a, k);
      if (rel[k][i]) for (const t of rel[k][i]) append(a, t);
    }
}
function mul(a, b) {
  const v = a.slice();
  for (let i = 1; i <= 34; ++i)
    for (let k = b[i]; k > 0; --k) append(v, i);
  return v;
}
const inv = a => { const v = mul(a, a); return mul(v, v); };
const comm = (a, b) => mul(inv(mul(b, a)), mul(a, b));
const conj = (a, b) => mul(inv(b), mul(a, b));
const {nodes,transitions:T}=JSON.parse(readFileSync('Transitions.json'));
const A='aAbBcCdDeE',xs=[zero(),e(1)];
while(xs.length<5)xs.push(mul(xs.at(-1),e(1)));
const G=[4,0,1,2,3].flatMap(i=>{let b=conj(e(2),xs[i]);return [b,inv(b)]})
const nine='aBc Bca BaBcb caB BBcab cBa Bac eacBE BcBab'.split(' ');
const L=[zero(),...nine.map(w=>[...w].map(t=>G[A.indexOf(t)]).reduce(mul))],I=[];
function val(k){
 if(k>=0)return L[k];
 return I[-k]??=inv(L[-k]);
}
for(let n=10;n<nodes.length;n++){
  let t=nodes[n];assert(t.every(k=>Math.abs(k)<n));L.push(t.map(val).reduce(mul));
}
console.log('Evaluated',L.length-10,'products.');
assert.equal(T.length,625);
const reps=[zero()];
for(let i=0;i<625;i++){
 assert.equal(T[i].length,10);
 for(let [k,[j,z]] of T[i].entries()){
  assert.equal(T[j][k^1][0],i);assert(T[j][k^1][1]===-z);
  let u=mul(reps[i],G[k]);
  if(!reps[j])reps[j]=mul(val(-z),u);
  assert.deepEqual(mul(val(z),reps[j]),u);
 }
}
console.log('All 6,250 labelled edges agree in R.');
