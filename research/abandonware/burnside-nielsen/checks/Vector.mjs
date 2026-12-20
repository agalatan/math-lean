//  Burnside-Nielsen/Vector.mjs
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const W=readFileSync('witness1029.txt','utf8').trim().split(/\s+/).map(BigInt);
assert.equal(W.length,12500);
const v=[...'0033001434004230003404444'].map(c=>[0,1,2,3,4].map(t=>+c===t?5n:0n));
v[10]=[4n,0n,0n,0n,1n];
v[20]=[4n,1n,0n,0n,0n];
for(const k of [0,2]){
 const s=[0n,0n,0n,0n,0n];
 for(let i=0;i<25;i++)for(let j=0;j<25;j++)for(let h=0;h<5;h++){
  const entry=W[((k*25+i)*25+j)*5+h];
  for(let a=0;a<5;a++)for(let b=0;b<5;b++)
   s[(5+h+b-a)%5]+=v[i][a]*entry*v[j][b];
 }
 assert.deepEqual(s,k===0?[36494n,-16466n,-1781n,-1781n,-16466n]:[203960n,-67580n,-34400n,-34400n,-67580n]);
}
console.log("Verified the explicit 25-coordinate violation of K <= 1.49 L");
