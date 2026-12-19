// codex-8e3d, #138. These tests are in the marked HWW group only.
import assert from 'node:assert/strict';
import {M,N,comm,conj,mul,inv,power,normal,flag,tail} from './alternatingRows.mjs';

const inner=(m,n)=>comm(comm(m,power(conj(m,n),2)),mul(power(n,3),m));
const alt=(m,n)=>comm(comm(m,conj(m,n)),n);
const shifted=(m,n)=>alt(m,mul(power(m,2),n));
const eight=[M,N].flatMap((m,j)=>[1,2,3,4].map(i=>inner(power(m,i),power([N,M][j],i))));
const R1=inner(M,N), R2=inner(N,M), S1=shifted(M,N), S2=shifted(N,M);
const a=comm(M,power(conj(M,N),2));
const b=comm(inv(conj(M,power(N,2))),inv(power(conj(M,N),2)));
const z=mul(a,b), g=mul(power(N,3),M);
const q=mul(mul(power(conj(g,inv(N)),2),power(conj(g,N),2)),g);
const diff=mul(q,inv(power(a,2)));

// Equal pivots alone would not prove equality. Check the joins too.
const one=[6,...tail(9)], both=[6,7,...tail(9)];
for(const input of [[R1],[S1],[z],[...eight.slice(0,4),S1,z,diff]])
  assert.deepEqual(flag(normal(input)),one);
for(const input of [[R1,R2],[S1,S2],[...eight,S1,S2,z]])
  assert.deepEqual(flag(normal(input)),both);
assert.deepEqual(flag(normal([...eight,alt(M,N)])),tail(6));

// Killing the difference between A and B kills A in this finite quotient.
// Conversely A=1 implies B=1 when m and m^n commute.
assert.deepEqual(flag(normal([R1,mul(a,inv(b))])),flag(normal([R1,a,b])));
console.log('normal closure indices, powers of 5',34-one.length,34-both.length);
