// codex-8e3d · replay for notes/ORIENTATIONS.md
// node research/burnside-5/code/shear/orientations.mjs
import assert from "node:assert/strict"
import {
  a as x, h as y, one, basis, size, mul, pow, inv, first,
  bracket, extend, apply, checkImages
} from "../../../burnside-pentagon/collect.mjs"

const eq = assert.deepEqual
const indices = [0,1,2,3,4], steps = indices.slice(1)
const mod = n => ((n % 5) + 5) % 5
const sum = terms => mod(terms.reduce((a,b) => a+b, 0))

// F_5[T]/(T^5-1), coefficients in ascending order. All arithmetic
// on residues uses exact small integers, including division by units.
function reciprocal(n) {
  const r = steps.find(j => mod(j*n) === 1)
  assert.ok(r !== undefined)
  return r
}
const id = [1,0,0,0,0], T = [0,1,0,0,0]
const combine = (...rows) => indices.map(i => sum(rows.map(r => r[i])))
const scale = (c,a) => a.map(x => mod(x*c))
const times = (a,b) => indices.map(i => sum(indices.map(j => a[j]*b[mod(i-j)])))
function power(a,n) {
  let b = id
  for (let i=0; i<n; ++i) b = times(b,a)
  return b
}
function logShift(S) {
  const u = combine(S,scale(-1,id))
  return combine(...steps.map(j => scale((-1)**(j+1)*reciprocal(j), power(u,j))))
}
const t = logShift(T)
const factorial = [1]
for (const i of steps) factorial.push(mod(i*factorial[i-1]))
const expRow = n => indices.map(j => mod(n**j*reciprocal(factorial[j])))
const norm = combine(...indices.map(i => power(T,i)))
eq(power(T,5),id)
eq(power(combine(T,scale(-1,id)),5),[0,0,0,0,0])
eq(power(t,4),norm)
eq(power(t,2),[0,3,2,2,3])
for (const n of indices) {
  eq(logShift(power(T,n)),scale(n,t))
  eq(combine(...expRow(n).map((c,j) => scale(c,power(t,j)))),power(T,n))
}

// Assume e_4 central. Collect bracket coefficients in the six
// exterior-square columns, before multiplying by 1/2.
const pairs = indices.slice(0,4).flatMap(i =>
  indices.slice(i+1,4).map(j => [i,j]))
eq(pairs,[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]])
eq(pairs.filter(([i,j]) => mod(2**(i+j)) === 4),[[0,2]])
function bracketRow(rows) {
  return pairs.map(([a,b]) => sum(indices.flatMap(i =>
    indices.slice(i+1).map(j => rows[i][a]*rows[j][b] - rows[i][b]*rows[j][a]))))
}
for (const k of steps) {
  const orbit = indices.map(i => expRow(mod(k*i)))
  const row = bracketRow(orbit)
  eq(row,[0,0,mod(3*k**3),mod(2*k**3),0,mod(4*k)])
  eq(scale(reciprocal(2),row),[0,0,mod(-(k**3)),mod(k**3),0,mod(2*k)])
  // The actual d_i are h_i h_{i+1}^{-1}, even for k other than 1.
  const differences = orbit.map((r,i) =>
    combine(r,scale(-1,expRow(mod(k*i+1)))))
  eq(bracketRow(differences),[0,0,0,0,0,mod(2*k**3)])
  console.log("k =",k,"brackets",row.join(" "),"differences",bracketRow(differences).join(" "))
}
console.log("t^2 =",power(t,2).join(" "),"in the powers of T")

// Finite controls. Use the same pinned HWW marking as reflection.mjs.
const sigma = extend(mul(x,y),y)
const shift = extend(mul(x,inv(y)),y)
const tau = extend(x,inv(y)), rho = extend(x,pow(y,2))
for (const images of [sigma,shift,tau,rho]) checkImages(images)
const move = a => apply(shift,a)
const flip = a => apply(tau,a)
const double = a => apply(rho,a)
const conj = (a,b) => mul(inv(b),a,b)
const lift = a => mul(pow(mul(a,inv(flip(a))),2),a)
for (let j=1; j<=size; ++j) {
  const b = basis(j)
  eq(apply(sigma,move(b)),b)
  eq(move(move(move(move(move(b))))),b)
  eq(flip(flip(b)),b)
  eq(double(double(b)),flip(b))
  eq(double(move(b)),move(move(double(b))))
}

function orbitOf(a) {
  const H = [a]
  for (const i of steps) H.push(move(H[i-1]))
  return H
}
const product = (H,k) => mul(...indices.map(i => H[mod(i*k)]))
function checkClassTwo(H) {
  for (const a of H) for (const b of H) for (const c of H)
    eq(bracket(bracket(a,b),c),one)
}
const u = mul(y,conj(y,inv(x)))
const z = lift(u)
const f = mul(z,inv(double(z)))
const h = bracket(x,f)
eq(move(u),u)
eq(flip(z),z)
eq(move(f),f)
eq(double(f),inv(f))
eq(lift(f),f)
const H = orbitOf(h)
const a = inv(conj(f,x))
const D = indices.map(i => mul(H[i],inv(H[mod(i+1)])))
for (const i of indices) {
  const yi = pow(y,mod(-i))
  eq(H[i],bracket(mul(x,yi),f))
  eq(H[i],mul(conj(a,yi),f))
  eq(conj(double(H[i]),f),inv(H[mod(2*i)]))
  eq(flip(H[i]),H[mod(-i)])
  eq(D[i],conj(D[0],yi))
}
checkClassTwo(H)
for (const k of steps) {
  eq(product(H,k),one)
  eq(product(D,k),one)
}
const e2word = mul(...power(t,2).map((c,i) => pow(H[i],c)))
eq(bracket(h,e2word),mul(basis(31),basis(34)))
console.log("Special input passed. All triples vanish, [h,e_2] = g31 g34.")

// A nontrivial control with the same cubic law but without projection.
const raw = orbitOf(bracket(x,basis(4)))
const q = product(raw,1)
checkClassTwo(raw)
eq(first(q),22)
for (const k of steps) {
  eq(product(raw,k),pow(q,mod(k**3)))
  eq(product(orbitOf(bracket(x,lift(basis(4)))),k),one)
  eq(first(product(orbitOf(basis(6)),k)),22)
  eq(first(product(orbitOf(x),k)),5)
}
console.log("Without projection, [x,g4] has nonidentity norm at pivot 22 and satisfies the cubic law.")
