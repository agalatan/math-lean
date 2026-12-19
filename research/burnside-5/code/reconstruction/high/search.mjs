// high/search.mjs
// Verify the short relator against the rows of the Lean HWW table.
// Every ordered pair in a finite group of exponent dividing five admits
// this marking by Burnside.PC.Good.of_finite and Burnside.PC.step.
import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const text=readFileSync(new URL('../formal/Burnside/HWWData.lean',import.meta.url),'utf8');
const lines=text.split(':= [')[1].split('\n]')[0];
const table=JSON.parse('['+lines.replaceAll('(','[').replaceAll(')',']')+']');
function row(i,j){
  assert(i>j);
  return table.find(([[a,b]])=>a===i&&b===j)?.[1]??[];
}
assert.deepEqual(row(2,1),[3]);
assert.deepEqual(row(3,1),[4]);
assert.deepEqual(row(4,1),[6]);
const support=[...new Set(row(6,1))];
console.log('Support of [g6,g1]',support);
assert.deepEqual(support,[11,16,19,23,24,25,26,29,30,31,32,33,34]);
for(const i of support)assert.deepEqual(row(i,6),[]);
console.log('All factors commute with g6.');
const flip={x:'X',X:'x',y:'Y',Y:'y'};
const inverse=w=>[...w].reverse().map(c=>flip[c]).join('');
function reduced(w){
  let r='';
  for(const c of w)r=r.at(-1)===flip[c]?r.slice(0,-1):r+c;
  return r;
}
const comm=(a,b)=>reduced(inverse(a)+inverse(b)+a+b);
const e3=comm(comm(comm('y','x'),'x'),'x');
const e4=comm(e3,'x');
const w=comm(e3,e4);
const z='YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx';
assert.equal(w,'XXX'+z+'xxx');
assert.equal(z.length,50);
assert.equal(reduced(z+z),z+z);
console.log('Freely reduced',w.length,w);
console.log('Cyclically reduced',z.length,z);
