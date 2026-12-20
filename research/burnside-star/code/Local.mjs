// research/burnside-star/code/Local.mjs
// codex-2127. Run with Node.js >=20. Assumes the HWW presentation of R(2,5).
import assert from 'node:assert/strict'
import {mod,zero,mul,inv,bracket,product,power,ad,v,closure} from './Hww.mjs'

const same = assert.deepEqual
const each = f => Array.from({length:5}, (_,i) => f(i))
const brackets = (xs,ys) => xs.flatMap(x => ys.map(y => bracket(x,y)))
const triple = (x,y,z) => bracket(bracket(x,y),z)
const lower = gens => {
  const bases = [closure(gens)]
  while (bases.at(-1).length) {
    const previous = bases.at(-1)
    const next = closure(brackets(previous,gens),gens)
    assert(next.length < previous.length)
    bases.push(next)
  }
  return bases
}
const ranks = bases => bases.slice(1).map((b,j) => bases[j].length - b.length)
const series = lower(v)
same(ranks(series),[4,3,4,1])
const [,W,G3] = series
for (const comm of brackets(W,W)) same(comm,zero())

// Verify the kernel of the class-two bracket from the finite group alone.
const pairs = [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
const R = [[1,1,1,1,1,1],[2,1,2,1,1,2],[4,0,1,3,1,3]]
const exterior = pairs.map(([i,j]) => bracket(v[i],v[j]))
for (const row of R) {
  const value = product(row.map((n,j) => power(exterior[j],n)))
  assert.equal(closure([...G3,value]).length,G3.length)
}
const candidates = new Set()
const all = new Set()
const normalize = x => x.map(u => mod(u * x.find(Boolean)**3)).join('')
for (let n=0;n<125;n++) {
  const u = pairs.map((_,j) =>
      mod(R.reduce((s,row,i) => s+row[j]*(Math.floor(n/5**i)%5),0)))
  all.add(u.join(''))
  if (!mod(u[0]-u[2])) continue
  if (mod(u[0]*u[5]-u[1]*u[4]+u[2]*u[3])) continue
  candidates.add(normalize(u))
}
assert.equal(all.size,125)
assert.equal(candidates.size,5)
const e = each(i => Array.from({length:4},(_,j) => i===4 ? -1 : +(i===j)))
const sub = (i,j) => e[i%5].map((x,k) => x-e[j%5][k])
const planes = new Set()
for (let i=0;i<5;i++) {
  const a = sub(i,i+3), b = sub(i+1,i+2)
  planes.add(normalize(pairs.map(([r,s]) => a[r]*b[s]-a[s]*b[r])))
  const p = mul(v[i],inv(v[(i+3)%5])), q = mul(v[(i+1)%5],inv(v[(i+2)%5]))
  const I = closure(brackets(W,[p,q]))
  assert.equal(I.length,3)
  assert.equal(closure([...I,bracket(p,q)]).length,4)
}
same(planes,candidates)
console.log('All five projective planes fail to lift to commuting pairs.')

// A product of two commutators with nonzero Heisenberg value.
const [a,b,c,d] = v
const p = mul(a,inv(d)), q = mul(b,inv(c))
const k = product([triple(a,b,a),power(bracket(a,b),2),inv(bracket(a,c))])
const m = product([p,power(q,2),k])
const nontrivial = zero()
nontrivial[28]=3; nontrivial[31]=2; nontrivial[33]=2; nontrivial[34]=4
same(bracket(m,q),nontrivial)
for (const z of v) same(triple(m,z,z),inv(nontrivial))

// Upper triangular triples stand for entries (12,23,13). These calculations
// are on formal words and need no lift of the marking to H or its finite image.
const hm = ([x,y,z],[r,s,t]) => [mod(x+r),mod(y+s),mod(z+t+x*s)]
const hi = ([x,y,z]) => [mod(-x),mod(-y),mod(x*y-z)]
const hc = (x,y) => hm(hi(hm(y,x)),hm(x,y))
const X=[1,0,0], Y=[0,1,0], O=[0,0,0]
const P=hm(X,Y), Q=hm(Y,hi(O))
const K=hm(hc(hc(X,Y),X),hm(hm(hc(X,Y),hc(X,Y)),hi(hc(X,O))))
const M=hm(hm(P,hm(Q,Q)),K)
for (const z of [X,Y,O,hi(Y),hi(X)]) same(hm(hc(M,Q),hc(hc(M,z),z)),[0,0,1])
console.log('All five two-commutator relations checked.')

// The exceptional triple, in the order (l,h,w).
const word='hwllhWLWHHwL'
assert.equal(word.length,12)
const evaluate = (letters,op,invert,identity) => [...word].reduce((value,z) => {
  const t = z.toLowerCase(), g = letters['lhw'.indexOf(t)]
  return op(value, z===t ? g : invert(g))
},identity)
for (const t of 'lhw') assert.equal(word.split(t).length, word.split(t.toUpperCase()).length)
const profiles = each(j => {
  const l=ad(power(b,-j),a), h=d, w=q
  const result=ranks(lower([l,h,w]))
  if (j===1) {
    same(evaluate([l,h,w],mul,inv,zero()),zero())
    same(evaluate([hm(hm(hi(Y),X),Y),hi(Y),Y],hm,hi,O),[0,0,3])
    const correction=product([inv(triple(l,h,l)),power(triple(l,w,l),2),inv(triple(l,w,w))])
    same(bracket(mul(l,inv(h)),w),correction)
  }
  return result
})
same(profiles,each(j=>[3,j===1 ? 2 : 3,3,1]))
console.log('Finite profiles',profiles,'and balanced word',word,'checked.')
