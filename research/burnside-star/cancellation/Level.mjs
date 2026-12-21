// research/burnside-star/cancellation/Level.mjs
// codex-2127. Exact cyclotomic check for the congruence correction in Level.md.
import assert from 'node:assert/strict'

// Entries in Z[z]/(1+z+z^2+z^3+z^4), in ascending degree.
const O = [0n,0n,0n,0n], I = [1n,0n,0n,0n], z = [0n,1n,0n,0n]
const add = (a,b) => a.map((x,j) => x+b[j])
const neg = a => a.map(x => -x)
function mul(a,b) {
  const r = Array(5).fill(0n)
  for (let i=0;i<4;i++) for (let j=0;j<4;j++) r[(i+j)%5] += a[i]*b[j]
  return r.slice(0,4).map(x => x-r[4])
}
const Id = [I,O,O, O,I,O, O,O,I]
const times = (a,b) => Id.map((_,j) =>
  [0,1,2].map(k => mul(a[j-j%3+k],b[3*k+j%3])).reduce(add))
const prod = (...args) => args.reduce(times,Id)
const power = (g,n) => prod(...Array(n).fill(g))
const inv = g => power(g,4)
const delta = g => g.map((x,i) => add(x,neg(Id[i])))
const trace = g => [g[0],g[4],g[8]].reduce(add)
const S = [z,I,O, O,I,O, O,O,I]
const T = [I,O,O, neg(z),z,I, O,O,I]
const U = [I,O,O, O,I,O, O,neg(z),z]
for (const g of [S,T,U]) assert.deepEqual(power(g,5),Id)
const A = times(U,inv(S)), B = prod(T,A,inv(T))
for (const g of [A,B]) assert.deepEqual(power(g,5),Id)
const g = prod(A,A,B,inv(A),inv(B))
assert.deepEqual(trace(g),[2n,3n,2n,1n])

const mod = n => Number((n%5n+5n)%5n)
const residue = v => mod(v.reduce((a,b) => a+b))
function leading(g) {
  return delta(power(g,5)).map(v => {
    assert(v.every(x => x%5n===0n))
    // 5/(z-1)^4 reduces to -1.
    return residue(v.map(x => -x/5n))
  })
}
const Y = delta(g), Y2 = times(Y,Y)
assert.deepEqual(Y.map(residue),[0,4,0, 0,0,0, 0,4,0])
assert(Y2.every(v => residue(v)===0))
assert.deepEqual(Y2.map(([,b,c,d]) => mod(b+2n*c+3n*d)),[0,3,0, 0,0,0, 0,1,0])
assert.deepEqual(leading(g),[0,2,0, 0,0,0, 0,3,0])
for (let j=0;j<3;j++) {
  const m = leading(prod(power(T,j),g,power(T,5-j)))
  const P = [m[0]-m[6],m[1]-m[7],m[3],m[4]].map(n => mod(BigInt(n)))
  assert.deepEqual(P,[-j,-1,j*j,j].map(n => mod(BigInt(n))))
}
console.log('Verified aabAB at level four and all three spanning blocks over F5.')

// The two powers proposed in the source only span the next layer.
const w = prod(A,A,B,B), w1 = prod(A,B,inv(A),B)
assert.deepEqual(w1,prod(S,w,inv(S)))
assert.deepEqual(leading(w),[4,3,1, 0,0,0, 4,3,1])
assert.deepEqual(leading(w1),[4,4,1, 0,0,0, 4,4,1])
console.log('Verified both original powers at index nine.')
