// codex-8e3d, #107. HWW checks and free expansions of the six-factor rows.
import assert from "node:assert/strict"
import {a as x,h as y,mul,pow,inv,bracket,one,first} from "../../../burnside-pentagon/collect.mjs"

const eq = assert.deepEqual
const I = [0,1,2,3,4], K = I.slice(1)
const mod = i => ((i%5)+5)%5

// Same descending order as prev_permutation in SixRow.cpp.
function perms(list) {
  if (!list.length) return [[]]
  return [...new Set(list)].flatMap(i =>
    perms(list.toSpliced(list.indexOf(i),1)).map(w => [i,...w]))
}
const rows = perms([2,2,-3,-3,-4]).map(w => [1,...w])
eq(rows.length,30)
eq(new Set(rows.map(w => w.join())).size,30)

const by = (v,t) => mul(inv(t),v,t)
const mid = (v,w) => mul(pow(mul(v,inv(w)),2),v)
const z = by(y,x), b = mid(mul(z,y),mul(inv(z),inv(y)))
const d = bracket(b,inv(y))
const e1 = bracket(x,y), e2 = bracket(e1,y), e3 = bracket(e2,y)
const at = (g,i) => by(g,pow(y,mod(-i)))

function hits(g) {
  const result = []
  const D = I.map(i => at(g,i))
  for (const k of K) rows.forEach((w,id) => {
    const letters = w.map(i => pow(D[mod(k*Math.abs(i))],i>0?1:4))
    if (first(mul(...letters))===-1) result.push([k,id])
  })
  return result
}
eq(hits(e1),[])
eq(hits(e2),[[2,20],[3,2]])
eq(hits(e3).length,120)
eq(hits(d).length,120)
console.log("HWW hits for E1, E2, E3, S21: 0, 2, 120, 120. E2 steps and cases: (2,20), (3,2).")

// Read D_i = h_i h_{i+1}^-1 in the formal five-dimensional space.
for (const k of K) for (const j of I) {
  const counts = I.map(i => mod(k*i+j))
  const short = counts.map(c => c>2 ? c-5 : c)
  eq(short.reduce((n,x) => n+Math.abs(x),0),6)
  eq(I.map(i => mod(counts[i]-counts[mod(i-1)])), I.map(() => k))
}
const D = I.map(i => at(d,i))
for (const g of D) for (const h of D) eq(bracket(g,h),one)
eq(first(D[0]),8)
const delta = mul(inv(D[0]),D[1])
eq(first(delta),14)
for (const i of I) eq(D[i],mul(D[0],pow(delta,i)))
console.log("The marked S21 difference row spans an abelian plane with pivots 8 and 14.")

// Independent spelling check. Use residues 0,...,4 in choosing the powers
// of y to spell the translates. After that only free cancellation is used.
const inverse = w => [...w].reverse().map(c =>
  c===c.toLowerCase() ? c.toUpperCase() : c.toLowerCase()).join("")
function reduce(w,cyclic=false) {
  const s=[]
  for (const v of w) {
    if (s.at(-1)===inverse(v)) s.pop()
    else s.push(v)
  }
  while (cyclic && s.length>1 && s[0]===inverse(s.at(-1))) {
    s.shift()
    s.pop()
  }
  return s.join("")
}
const conj = (v,t) => reduce(inverse(t)+v+t)
const comm = (v,t) => reduce(inverse(v)+conj(v,t))
const f2 = comm(comm("x","y"),"y")
const p = conj("y",conj("y","x"))
const literal = comm(p+"y"+p, "Y"+p+"Y")
eq(literal,"XYxYXyxYXYxYXyxyXYxYXyxyXYxyXyxyXYxyXyxYXYxyXyxY")
eq(literal.length,48)
eq(reduce(literal,true),literal)
for (const [k,i] of hits(e2)) {
  const w = rows[i].map(j =>
    conj(j>0 ? f2 : inverse(f2),"Y".repeat(mod(k*Math.abs(j))))).join("")
  const v=reduce(w,true)
  eq(v.length,48)
  assert.ok([v,inverse(v)].some(r => (literal+literal).includes(r)))
}
console.log("Both E2 cases agree with the 48-letter commutator up to cyclic inversion or rotation.")

// The image of L=⟨p,q⟩ in R. The six increasing pivots give a lower
// bound, and the degree-four identities and centrality give the upper bound.
const q = y, P = by(q,z), v = bracket(P,q)
const uP = bracket(v,P), uQ = bracket(v,q)
const A = bracket(uP,P), C = bracket(uQ,q)
eq([q,mul(inv(q),P),v,uP,mul(uP,inv(uQ)),A].map(first),[2,5,8,14,22,28])
eq(bracket(uP,q),one)
eq(bracket(uQ,P),one)
eq(mul(A,C),one)
for (const g of [P,q]) eq(bracket(A,g),one)
const seed = mul(inv(q),P,inv(q))
const centered = (s,t) => bracket(bracket(bracket(s,inv(t)),t),s)
eq(centered(P,q),one)
eq(centered(inv(seed),mul(q,inv(seed))),one)
eq(bracket(mul(P,q,P),seed),one)
console.log("L in the marked quotient: six pivots, central fourth layer, both tests trivial.")
