// research/burnside-star/cancellation/Trace.mjs
// codex-2127. Traces in F5[r]/r^4 for the horizontal representatives in Trace.md.
import assert from 'node:assert/strict'
const mod = n => (n%5+5)%5
const O = [0,0,0,0], I = [1,0,0,0], Z = [1,1,0,0], Zi = [1,4,1,4]
const add = (a,b) => a.map((x,i) => mod(x+b[i]))
const neg = a => a.map(x => mod(-x))
const mul = (a,b) => O.map((_,n) => mod(a.reduce((s,x,i) => i>n?s:s+x*b[n-i],0)))
const Id = [I,O,O, O,I,O, O,O,I]
const times = (a,b) => Id.map((_,j) =>
  [0,1,2].map(k => mul(a[j-j%3+k],b[3*k+j%3])).reduce(add))
const prod = (...args) => args.reduce(times,Id)
const power = (g,n) => prod(...Array(n).fill(g))
const inv = g => power(g,4)
const comm = (g,h) => prod(inv(g),inv(h),g,h)
const tr = g => [g[0],g[4],g[8]].reduce(add)
const Si = [Zi,neg(Zi),O, O,I,O, O,O,I]
const T = [I,O,O, neg(Z),Z,I, O,O,I]
const U = [I,O,O, O,I,O, O,neg(Z),Z]
const A = times(U,Si), B = prod(T,A,inv(T))
const g3 = comm(B,A), g5 = comm(g3,B), g8 = comm(g5,B)
for (const g of [T,A,B,g3,g5,g8]) assert.deepEqual(power(g,5),Id)
for (let i=0;i<5;i++) for (let j=0;j<5;j++) for (let s=1;s<5;s++) {
  const g = power(prod(A,power(g5,i),power(g8,j)),s)
  assert.deepEqual(power(g,5),Id)
  const [a,b,c] = tr(g)
  assert.deepEqual([a,b,c],[3,0,mod(s*s*(1-i))])
  assert.deepEqual(add(tr(g),neg(tr(inv(g)))),[0,0,0,mod(3*s**3*(i+j))])
}
console.log('Verified both trace residues for all 100 horizontal powers.')
