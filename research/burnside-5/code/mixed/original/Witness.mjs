// Burnside-Mixed/Witness.mjs
import {mul,power,inv,bracket} from './Pair.mjs';
import assert from 'node:assert/strict';
const x=[1],y=[2],p=bracket(y,x),q=bracket(p,x),b=bracket(p,y),conj=(a,b)=>mul(inv(b),a,b);
const t=Array.from({length:25},(_,l)=>conj(q,mul(power(p,l%5),power(x,Math.floor(l/5)))));
const c=t[10],d=t[15],w=mul(inv(d),c,d,inv(c)),goal=mul(b,w,inv(b));
console.log({goal});
// t[5*i+j] = q^(p^j x^i).
const rhs=bracket(mul(power(q,2),t[9]),t[23]);
assert.deepEqual(goal,rhs);assert(w.length);
assert.deepEqual(mul(inv(w),goal),[32,32,32,32,34]);
console.log('Single commutator checked in R.',rhs);
