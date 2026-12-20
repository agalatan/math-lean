// codex-8e3d · #156. PROJECTION.md, right cosets and quaternion calculations.
import assert from 'node:assert/strict';
import {relators,show} from './shearRows.mjs';

const mul=([a,b,c,d],[x,y,z,t])=>[(a*x+b*z)%5,(a*y+b*t)%5,(c*x+d*z)%5,(c*y+d*t)%5];
const id=[1,0,0,1], neg=g=>g.map(x=>(5-x)%5);
const pow=(g,n)=>Array(n).fill(g).reduce(mul,id);
const alpha=[1,1,0,1], sigma=[0,4,1,0], h=[2,0,0,3], eps=[4,0,0,1];
const gamma=[pow(alpha,2),sigma,pow(alpha,4),eps].reduce(mul);
assert.deepEqual(gamma,[3,2,4,4]);
const pos=[id,sigma,h,mul(h,sigma)];
const Q=pos.concat(pos.map(neg));
assert.equal(new Set(Q.map(x=>x.join(''))).size,8);
for(const x of Q) {
  assert.deepEqual(pow(mul(gamma,x),6),neg(id));
  if(x!=id && x!=Q[4]) assert.deepEqual(pow(x,2),neg(id));
}
for(let k=1;k<=4;k++){
  const sets=new Set();
  for(let i=1;i<256;i++){
    if(i&(i>>4))continue;
    const A=Q.filter((_,j)=>i>>j&1);
    if(A.length!=k)continue;
    const orbit=new Set(Q.map(x=>A.map(y=>mul(x,y).join('')).sort().join(',')));
    assert.equal(orbit.size,8);
    sets.add([...orbit].sort()[0]);
  }
  assert.equal(sets.size,[0,1,3,4,2][k]);
}
const words=relators([],3).map(show);
assert.equal(words.length,277);
console.log(words.length,...words);
