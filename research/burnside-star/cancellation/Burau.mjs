// research/burnside-star/cancellation/Burau.mjs
// codex-2127. Exact first-order and residue computations for Burau.md §§1–3.
import assert from 'node:assert/strict'

const mod = n => (n % 5 + 5) % 5
const F = [0,1,2,3,4], I = [1,0,0, 0,1,0, 0,0,1], O = I.map(() => 0)
const add = (a,b) => a.map((x,i) => x+b[i])
const scale = (s,a) => a.map(x => s*x)
const mul = (a,b) => I.map((_,i) => {
  const r = i-i%3, c = i%3
  return a[r]*b[c] + a[r+1]*b[c+3] + a[r+2]*b[c+6]
})
const det = ([a,b,c,d,e,f,g,h,i]) => a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
const eq = (a,b) => assert.deepEqual(a.map(mod),b.map(mod))

// Each pair gives value and formal derivative at zeta = 1, over Z.
function times([a,b],[c,d]) {
  for (const m of [a,b,c,d]) assert(m.every(x => Number.isSafeInteger(x) && Math.abs(x)<10000))
  return [mul(a,c),add(mul(a,d),mul(b,c))]
}
const prod = (...args) => args.reduce(times)
const id = [I,O]
const S = [[1,1,0, 0,1,0, 0,0,1],[1,0,0, 0,0,0, 0,0,0]]
const T = [[1,0,0, -1,1,1, 0,0,1],[0,0,0, -1,1,0, 0,0,0]]
const U = [[1,0,0, 0,1,0, 0,-1,1],[0,0,0, 0,0,0, 0,-1,1]]
const Si = [[1,-1,0, 0,1,0, 0,0,1],[-1,1,0, 0,0,0, 0,0,0]]
const Ti = [[1,0,0, 1,1,-1, 0,0,1],[0,0,0, 0,-1,1, 0,0,0]]
const Ui = [[1,0,0, 0,1,0, 0,1,1],[0,0,0, 0,0,0, 0,0,-1]]
for (const [g,h] of [[S,Si],[T,Ti],[U,Ui]]) assert.deepEqual(times(g,h),id)
const A = times(U,Si), Ai = times(S,Ui)
const B = prod(T,A,Ti), Bi = prod(T,Ai,Ti)
const [c,dc] = prod(A,B,Ai,Bi)
assert.deepEqual(c,I)
assert.deepEqual(dc,[-4,-6,0, 0,2,0, -6,-6,2])
const N = (x,y) => [x,y,-x, 0,0,0, x,y,-x]
const D = [1,-1,0, 0,2,0, -1,-1,2]
eq(A[0],add(I,N(0,-1)))
eq(B[0],add(I,N(-1,-1)))
eq(dc,D)

const H0 = [0,1,0, -1,0,1, 0,-1,0]
const dH0 = [1,0,0, -1,1,0, 0,-1,1]
const vRow = [1,0,1, 0,0,0, 0,0,0]
eq(mul(vRow,H0),O)
eq(mul(vRow,dH0),[1,-1,1, 0,0,0, 0,0,0])
for (const x of F) for (const y of F) {
  const n = N(x,y)
  eq(mul(D,n),n)
  eq(mul(n,D),scale(2,n))
  eq(mul(mul(add(I,n),D),add(I,scale(-1,n))),add(D,n))
  for (const u of F) for (const w of F) eq(mul(n,N(u,w)),O)
  for (const k of F) for (const t of F) {
    const m = add(scale(t,I),scale(-1,add(scale(k,D),n)))
    assert.equal(mod(det(m)),mod((t-k)*(t-2*k)**2))
  }
}

// Enumerate nonzero exponents h and nonzero inverse norm residues a,b,c
// of the lines indexed by 0,h,-h in (2). The last two have equal sign.
const units = F.slice(1)
let cases = 0
for (const h of units) for (const a of units) for (const b of units) for (const c of units) {
  if (mod(a+b+c) || mod(h*(b-c))) continue
  cases++
  assert.equal(b,c)
  assert.equal(mod(a*a+b*b),0)
}
assert.equal(cases,16)
console.log('Burau first derivatives, 25 residue matrices, 125 characteristic polynomials and 16 inverse norm cases verified.')
