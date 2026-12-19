// codex-8e3d, #102. Compare four norm orientations and test their scope.
// node research/burnside-5/code/shear/norm-rank.mjs
import assert from "node:assert/strict"
import {
  a as x, h as y, basis, one, size, mul, pow, inv, bracket, extend, first, apply, checkImages
} from "../../../burnside-pentagon/collect.mjs"

const eq = assert.deepEqual
const I = [0,1,2,3,4], K = I.slice(1)
const mod = n => ((n%5)+5)%5

// Exterior products in the e_0,...,e_4 coordinates of ORIENTATIONS.md.
// Nothing is assumed central about e_4.
const pairs = I.flatMap(i => I.slice(i+1).map(j => [i,j]))
const add = (...rows) => rows[0].map((_,j) => mod(rows.reduce((s,v) => s+v[j],0)))
const scale = (c,v) => v.map(n => mod(c*n))
const diff = (a,b) => add(a,scale(-1,b))
const wedge = (a,b) => pairs.map(([i,j]) => mod(a[i]*b[j]-a[j]*b[i]))
const E = i => I.map(j => Number(i === j))
const B = (i,j) => wedge(E(i),E(j))
const exp = n => [1,mod(n),mod(3*n**2),mod(n**3),mod(4*n**4)]
const cross = vs => scale(3,add(...pairs.map(([i,j]) => wedge(vs[i],vs[j]))))
const main = diff(B(1,2),B(0,3))
const gap = diff(B(2,3),B(1,4))
for (const k of K) {
  const orbit = I.map(i => exp(k*i))
  eq(add(...orbit),E(4))
  const q = cross(orbit)
  eq(q,add(scale(3,B(0,4)),scale(k**3,diff(main,B(3,4))),scale(2*k,B(2,3))))
  const d = cross(I.map(i => diff(exp(k*i),exp(k*i+1))))
  eq(d,add(scale(k**3,gap),scale(2*(k+k**3),B(3,4))))
  const g = diff(exp(k),exp(-k))
  eq(g,add(scale(2*k,E(1)),scale(2*k**3,E(3))))
  const p = add(q,wedge(E(4),add(scale(3,E(0)),g)))
  eq(p,add(scale(k**3,main),scale(2*k,gap),scale(2*k**3,B(3,4))))
}
// The rows of (gap,B_34) at k=1,2 are independent.
eq(mod(2*(2+2**3) - (2**3)*4),3)
console.log("Class-two bracket coefficients passed in all ten exterior coordinates.")

// R_m is spanned by the generators of weight >= m. Check [R_i,R_j] <= R_(i+j).
const weight = [0,1,1]
extend(x,y,(a,b) => {
  weight.push(weight[first(a)]+weight[first(b)])
  return basis(weight.length-1)
})
eq(weight.length,size+1)
eq(weight.slice(1,4),[1,1,2])
eq(weight[4],3)
eq(weight[8],4)
eq(weight[9],5)
eq(weight[31],10)
const lambda = v => mod(v[10]+v[14]+v[17]+v[18])
for (let i=1; i<=size; i++) {
  assert.ok(weight[i]>=weight[i-1])
  for (let j=1; j<i; j++) {
    const c = bracket(basis(i),basis(j))
    for (let s=1; s<=size; s++) if (c[s]) assert.ok(weight[s]>=weight[i]+weight[j])
    // lambda annihilates all table corrections for [R_5,R_2].
    if (i>=9 && j>=3) eq(lambda(c),0)
  }
}

// The 20 coordinates are the orbit of the assignment X=xy,Y=y,f=x.
// They need not be distinct. The actions are permutations of the labels.
const by = (v,t) => mul(inv(t),v,t)
const coords = I.flatMap(i => [0,1,2,3].map(j => [i,j]))
const T = ([i,j]) => [mod(i+2**j),j]
const rho = ([i,j]) => [i,(j+1)%4]
for (const move of [T,rho]) eq(new Set(coords.map(c => move(c).join())).size,20)
const X = ([i]) => mul(x,pow(y,mod(1-i)))
const Y = ([,j]) => pow(y,mod(2**j))
const f = ([,j]) => pow(x,mod((-1)**j))
for (const c of coords) {
  eq([X(T(c)),Y(T(c)),f(T(c))],[mul(X(c),inv(Y(c))),Y(c),f(c)])
  eq([X(rho(c)),Y(rho(c)),f(rho(c))],[X(c),pow(Y(c),2),inv(f(c))])
  const h = n => bracket(mul(X(c),pow(Y(c),mod(-n))),f(c))
  const d = n => mul(h(n),inv(h(n+1)))
  const other = n => mul(inv(h(n)),h(n+1))
  const product = (v,k) => mul(...I.map(i => v(k*i)))
  for (const k of K) {
    eq(product(d,k),one)
    eq(product(other,k),one)
  }
  // One coordinate separates both words, so one suffices for nonmembership.
  if (c[0] || c[1]) continue
  for (const i of I) {
    assert.ok(first(h(i)) === -1 || first(h(i)) >= 3)
    for (const j of I) {
      const t = bracket(h(i),h(j))
      assert.ok(first(t) === -1 || first(t) >= 9)
      eq(lambda(t),0)
    }
  }
  const q = k => product(h,k)
  assert.ok(first(q(1)) >= 9)
  eq(lambda(q(1)),4)
  const g = k => mul(pow(h(-k),2),h(k),pow(h(-k),2))
  const p = k => by(q(k),mul(pow(h(0),3),g(k)))
  const A = k => mul(pow(p(k),3),inv(p(-k)),pow(p(k),3))
  const defect = mul(pow(A(1),3),inv(A(2)))
  eq(defect,mul(pow(basis(31),2),pow(basis(33),4)))
  console.log("lambda(q_1) = 4. A_1^3 A_2^-1 = g31^2 g33^4 at (0,0).")
}
console.log("All 20 independent-input coordinates passed.")
// Actual fixed input from the two-generator marking and the scaled input of S12.
const flip = extend(x,inv(y))
const double = extend(x,pow(y,2))
const move = extend(mul(x,inv(y)),y)
for (const images of [flip,double,move]) checkImages(images)
const w = mul(y,by(y,inv(x)))
const z = mul(pow(mul(w,inv(apply(flip,w))),2),w)
const zScaled = mul(z,inv(apply(double,z)))
for (const v of [z,zScaled]) {
  eq(apply(move,v),v)
  eq(apply(flip,v),v)
  const b = by(v,x)
  const d = n => by(bracket(b,inv(y)),pow(y,mod(-n)))
  const h = n => bracket(mul(x,pow(y,mod(-n))),v)
  for (const i of I) {
    eq(d(i),mul(h(i),inv(h(i+1))))
    for (const j of I) eq(bracket(d(i),d(j)),one)
  }
  eq(mul(...I.map(h)),one)
  let e = b
  for (let i=0; i<4; i++) e = bracket(e,inv(y))
  eq(e,one)
}
console.log("Both marked inputs have trivial fourth Engel term and commuting differences.")
