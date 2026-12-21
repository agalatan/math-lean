// codex-8e3d, #459. StepSeven.md. No model of u or of the ambient G.
import assert from 'node:assert/strict'
import { a,b,power,zero } from '../code/Hww.mjs'
import { stepMaps } from './StepMaps.mjs'

const { mul, inv, prod, ad, step, left, maps } = stepMaps(19)
const { R,F } = maps(a,b)
function displacement(s,c) {
  const [t,d] = maps(...maps(s,c).F).F
  return [mul(t,inv(s)),prod(t,d,inv(mul(s,c)))]
}
function correction(s,c) {
  const theta = maps(...maps(s,c).F).F
  const xy = displacement(s,c)
  return displacement(...theta).map((w,i)=>mul(w,inv(xy[i])))
}
const [x,y] = displacement(a,b)
const [k,l] = correction(a,b), q = ad(a,l)
const [rk] = correction(...R), [rrk] = correction(...maps(...R).R)
assert.deepEqual([k,rk,rrk].map(w=>w.slice(15,19).join('')),['4321','0042','1242'])
assert.deepEqual(left(x,y).slice(1,11),zero().slice(1,11))
assert.deepEqual(k.slice(1,15),zero().slice(1,15))
assert.deepEqual(l.slice(1,11),zero().slice(1,11))
assert.deepEqual(correction(...maps(...F).F),[k,l])
assert.deepEqual(correction(...maps(...F).B),[inv(k),q])
assert.deepEqual(correction(...F)[0],k)
assert.deepEqual(correction(...maps(...maps(...F).R).R)[0],rk)
assert.deepEqual(prod(k,rk,rrk),zero())
assert.deepEqual(prod(ad(inv(a),ad(inv(step(a,b)),q)),inv(l)),rrk)
console.log('Class seven displacement, plane and substitution identities verified')

// Now use independent B,C up to weight five. Each function returns
// substitutions on this ordered pair. Outer operations act on the left.
const d = (B,C) => {
  const A = mul(B,C)
  const Y = power(prod(A,power(B,2),power(A,2)),2)
  return [mul(A,inv(Y)),Y]
}
const e = (B,C) => [B,d(C,inv(mul(B,C)))[0]]
const f = (B,C) => [d(inv(mul(B,C)),B)[1],C]
const run = (fn,n,pair) => Array.from({length:n}).reduce(r=>fn(...r),pair)
const U = (B,C) => prod(B,inv(mul(B,C)),d(B,C)[1])
const V = (B,C) => prod(power(B,-3),power(mul(B,C),3),power(run(d,3,[B,C])[1],-3))
const diff = (xs,ys) => xs.map((w,i)=>mul(w,inv(ys[i])))
const pair = [a,b]
for (const op of [d,e,f])
  for (const w of diff(op(...pair),pair)) assert.deepEqual(w.slice(1,4),[0,0,0])
const delta3 = run(d,3,pair), v = V(...pair)
const J = prod(v,V(...delta3),inv(U(...pair)))
assert.deepEqual(J.slice(1,9),[0,0,0,0,0,0,2,0])
const errors = diff(run(f,2,run(e,2,pair)),delta3.map(w=>ad(v,w)))
assert.deepEqual(errors.map(w=>w.slice(1,11).join('')),['0000000022','0000000014'])
console.log('Weight four 020 and weight five 22,14 verified')
