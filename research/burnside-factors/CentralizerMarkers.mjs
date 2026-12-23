// research/burnside-factors/CentralizerMarkers.mjs
// Exact centralizer sizes in the Havas–Wall–Wamsley finite quotient.
import assert from 'node:assert/strict';
import {size,one,basis,a,h,mul,pow,inv,bracket,first} from '../burnside-pentagon/collect.mjs';

const inverse = [0,1,3,2,4];
function centralizer(y) {
  let B=Array.from({length:size},(_,i)=>basis(i+1));
  const drops=[];
  // The tail starting with g_i is central modulo the next tail.
  // C_i = {g: [g,y] is in that tail}, so the i-th coefficient of
  // [g,y] is a homomorphism C_i -> F5. At every step the elements
  // of B are a triangular basis, whose ordered exponent products
  // exhaust C_i by their distinct pivot coordinates and its order.
  for(let i=1;i<=size;i++){
    const values=B.map(b=>{
      const c=bracket(b,y);
      assert(c.slice(1,i).every(k=>k===0));
      return c[i];
    });
    const k=values.findLastIndex(v=>v!==0);
    if(k<0)continue;
    const t=pow(B[k],inverse[values[k]]);
    assert.equal(bracket(t,y)[i],1);
    const old=B;
    B=B.flatMap((b,j)=>{
      if(j===k)return [];
      const c=mul(b,inv(pow(t,values[j])));
      assert.equal(first(c),first(b));
      const d=bracket(c,y);
      assert(d.slice(1,i+1).every(k=>k===0));
      return [c];
    });
    assert.equal(B.length,old.length-1);
    assert(B.every((b,j)=>j===0||first(B[j-1])<first(b)));
    drops.push(i);
  }
  for(const b of B)assert.deepEqual(bracket(b,y),one);
  const order=5n**BigInt(B.length),markers=order/5n-1n;
  console.log(JSON.stringify({marked:first(y),drops,centralizerPivots:B.map(first),
    log5Order:B.length,order:order.toString(),markerDimension:markers.toString()}));
}
centralizer(a);centralizer(h);
