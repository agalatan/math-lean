// checks/Present.mjs
// Enumerate a presentation on the nine displayed subgroup generators.
// Pass --print to emit the labelled relators as arrays of signed SLP nodes.
import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
import {rowRelations} from './Roots.mjs';
const {nodes,transitions:T}=JSON.parse(readFileSync('Transitions.json'));
const A='aAbBcCdDeE',nine='aBc Bca BaBcb caB BBcab cBa Bac eacBE BcBab'.split(' ');
for(let i=10;i<nodes.length;i++)assert(nodes[i].every(j=>j&&Math.abs(j)<i));
assert.equal(T.length,625);
const letters=(i,k)=>T[i][k];
for(let i=0;i<625;i++)for(let k=0;k<10;k++){
 const [j,u]=letters(i,k),[q,z]=letters(j,k^1); assert(q===i&&z===-u);
}
function reduce(w){
 let z=[];for(let i of w){if(!i)continue;if(z.at(-1)===-i)z.pop();else z.push(i)}return z;
}
function read(i,w){
 const z=[];for(let s of w){const [j,h]=T[i][A.indexOf(s)];i=j;z.push(h)}return [i,reduce(z)];
}
const print=process.argv.includes('--print');let total=0,nonempty=0,maxLength=0;
function output(w){
 total++;if(w.length)nonempty++;maxLength=Math.max(maxLength,w.length);
 if(print)console.log(JSON.stringify(w));
}
for(let s of rowRelations)for(let i=0;i<625;i++){let [j,w]=read(i,s);assert.equal(j,i);output(w)}
for(const [k,s] of nine.entries()){let [j,w]=read(0,s);assert.equal(j,0);output(reduce([...w,-k-1]))}
const tr=625, rels=rowRelations.length, inputs=nine.length;
assert.equal(total,tr*rels+inputs);assert.equal(total,100009);
assert.deepEqual([nonempty,maxLength,nodes.length-10],[98893,15,14490]);
console.error({total,nonempty,maxLength,products:nodes.length-10});
const test=[1,-7,-4,6],other=[-4,6,1,-7];
const inverse=s=>s.slice().reverse().map(i=>-i);
const target=[...inverse(test),...inverse(other),...test,...other];
console.error("The unresolved commutator is",target.join(' '));
