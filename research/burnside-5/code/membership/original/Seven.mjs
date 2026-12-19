// Burnside-Membership/Seven.mjs
// Run beside MixedIdentity.mjs. Letters a,b are u,v and c,d are u^s,v^s.
import assert from 'node:assert/strict';
await import('./MixedIdentity.mjs');
const R='bDDCdAccddBADABadbaCDcACbaBa';
const inv=w=>[...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('');
function substitute(w,L) {
  return [...w].map(t=>t<'a'?inv(L[t.toLowerCase()]):L[t]).join('');
}
function shear(w,i) {
  // y -> x^i y fixes A and sends s to s^(b^i).
  // On C this acts by conjugation by d^(-i)b^i.
  const h='D'.repeat(i)+'b'.repeat(i);
  return substitute(w,{a:'a',b:'b',c:inv(h)+'c'+h,d:inv(h)+'d'+h});
}
function swap(w){return substitute(w,{a:'C',b:'D',c:'A',d:'B'});}
function reduced(w) {
  let s='';
  for(const z of w) {
    if(s.endsWith(inv(z)))s=s.slice(0,-1);
    else if(s.endsWith(z+z))s=s.slice(0,-2)+inv(z)+inv(z);
    else s+=z;
  }
  return s;
}
const rels=[];
for(const r of [R,swap(R)])for(let i=0;i<5;i++)for(let j=0;j<5;j++)
 rels.push(reduced(swap(shear(swap(shear(r,i)),j))));
for(const t of ['c','d','cd','cdd','cddd','cdddd'])for(const x of ['a','b'])rels.push((x+t).repeat(5));
// H contains C' and A at each of seven positions t=c^i d^j, i.e. tAt^-1.
// Right cosets Ht follow the known C/C' grid. Any loop sentence that
// lacks a single A-letter step forces the unknown loop by scanning
// from both ends. No merging of repeated missing letters is used.
const start=[0,1,2,3,5,6,7];
const known=new Set(start.flatMap(i=>[i,i+25]));
let previous;
do {
  previous=known.size;
  for(const w of rels)for(let k=0;k<25;k++){
    let i=Math.floor(k/5),j=k%5;
    const gaps=[];
    for(const z of w) {
      if(z==='c')i=(i+1)%5;
      else if(z==='C')i=(i+4)%5;
      else if(z==='d')j=(j+1)%5;
      else if(z==='D')j=(j+4)%5;
      else {
        const key=5*i+j+(z.toLowerCase()==='b'?25:0);
        if(!known.has(key))gaps.push(key);
      }
    }
    assert.equal(i*5+j,k);
    if(gaps.length===1)known.add(gaps[0]);
  }
}while(known.size!==previous);
console.log('A generator loops forced',known.size,'of 50');
assert.equal(known.size,50);
