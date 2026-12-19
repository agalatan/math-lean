// Burnside-Collision/Index25.mjs
// Run with node Index25.mjs. Only built-in modules are used.
// Right cosets of U in Y. Put a,b,c,d,e = y, y^x, ..., y^(x^4).
// Capitals are inverses. A new name never assumes a distinct coset.
import assert from 'node:assert/strict';

const alphabet = 'abcdeABCDE';
const inv = c => alphabet[(alphabet.indexOf(c) + 5) % 10];
const inverse = w => [...w].reverse().map(inv).join('');
const shift = (w, k) => [...w].map(c => {
  const i = alphabet.indexOf(c);
  return alphabet[(i + k) % 5 + (i >= 5 ? 5 : 0)];
}).join('');
const norm = (w, k) => Array.from({length: 5}, (_, i) => shift(w, k*i)).join('');
// norm(w,k)=(w x^(-k))^5. The word k=0 is an ordinary fifth power.
const rels = [['A',4], ['A',3], ['A',2], ['A',1], ['AA',4], ['AA',2],
              ['AB',0], ['Ac',1], ['d',0]].map(([w,k]) => norm(w,k));
const rotations = new Set();
for (const rel of rels) for (const w of [rel, inverse(rel)])
  for (let i=0; i<w.length; ++i) rotations.add(w.slice(i)+w.slice(0,i));

const U = ['a','BAba','DcDe','EdEa','AeAb'];
const q = 'BaBc'; // [[y,x],x]
assert.deepEqual(U.slice(2), [2,3,4].map(i => shift(q,i)));
// In Y/Y' map the row letters to 0,1,2,3,4 in F_5.
// This is the [y,x]-coordinate in the class-two Heisenberg quotient.
const weight = c => (alphabet.indexOf(c) % 5) * (alphabet.indexOf(c)<5 ? 1 : -1);
for (const w of [...rels,...U]) assert.equal(Math.abs([...w].reduce((n,c)=>n+weight(c),0)%5),0);

// Each edge carries the label t_i c t_j^(-1) on the U-generators.
const t=['']
const table = new Map([[0, new Map()]]);
const edge = (i,c) => table.get(i).get(c)?.[0]
const lab = (i,c) => table.get(i).get(c)[1]
const free=w=>{let s='';for(const c of w)s=s.at(-1)===inv(c)?s.slice(0,-1):s+c;return s}
function link(i,c,j,w) {
  for (const [s,t,z,v] of [[i,c,j,w],[j,inv(c),i,inverse(w)]]) {
    assert.ok(edge(s,t) === undefined || edge(s,t) === z);
    if(edge(s,t)===undefined)table.get(s).set(t,[z,v])
  }
}
function name(i,c,j) {
  assert.ok(!table.has(j));
  table.set(j, new Map());
  t[j]=t[i]+c
  link(i,c,j,'');
}
// w = t_i t_j^(-1)
function merge(i,j,w) {
  if(i===j)return
  if(i>j){[i,j]=[j,i];w=inverse(w)}
  const old=[...table.get(j)]
  table.delete(j)
  for(const row of table.values())
    for(const [c,[z,h]] of row)if(z===j)row.set(c,[i,free(h+inverse(w))])
  for(const [c,[z,h]] of old)link(i,c,z===j?i:z,free(w+h+(z===j?inverse(w):'')))
}
function close(base,w) {
  assert.ok(rotations.has(w) || (base===0 && U.includes(w)));
  let i=base,j=base,l=0,r=w.length-1
  let value=rotations.has(w)?'':alphabet[U.indexOf(w)]
  while(l<=r&&edge(i,w[l])!==undefined){
    value=free(inverse(lab(i,w[l]))+value);i=edge(i,w[l++])
  }
  while(l<=r&&edge(j,inv(w[r]))!==undefined){
    value=free(value+lab(j,inv(w[r])));j=edge(j,inv(w[r--]))
  }
  if(l>r)merge(i,j,value)
  else {assert.equal(l,r);link(i,w[l],j,value)}
}
name(0,'B',4); name(0,'D',2); name(0,'E',1);
for (const w of ['a','BAba','AeAb','EdEa','DcDe']) close(0,w);
close(0,'DCBAE'); close(0,'ABCDE');
name(0,'d',3); close(0,'ddddd');
name(0,'b',5);
close(1,'DCBAE'); close(1,'DDCCBBAAEE'); close(5,'BCDEA');
close(3,'ADBEC'); close(0,'BDACE'); close(0,'EBBDDAACCE');
close(2,'ACEBD');
name(4,'e',6);
close(4,'BECAD'); close(4,'AcBdCeDaEb'); close(2,'EBDAC');
close(2,'CDEAB'); close(2,'ABABABABAB'); close(1,'AEDCB');
close(1,'dCeDaEbAcB');

assert.equal(table.size,5);
for (let i=0; i<5; ++i)
  for (const c of alphabet) assert.equal(edge(i,c),(i+5+weight(c))%5);
console.log('All 50 directed edges forced on five names. [Y:U] = 5, [B:U] = 25.');
export {alphabet, inv, inverse, shift, norm, U, weight, lab, t, rels}
