// codex-8e3d, #78. All group equalities here are in the marked finite quotient.
import {mul,power,inv,bracket} from '../../../burnside-collision/checks/Pair.mjs'
import {tests} from "./separate.mjs"
import assert from "node:assert/strict"
const by=(g,h)=>mul(inv(h),g,h)
const a=[1],b=by(a,[2]),c=by(b,[2])
const letters={a,b,c,A:inv(a),B:inv(b),C:inv(c)}
const read=w=>mul(...[...w].map(t=>letters[t]))
const d=read("abAB"),q=by(d,inv(a)),P=by(d,mul(inv(q),by(c,b)))
function pivots(rows) {
  const basis = new Map()
  for (let w of rows) {
    while (w.length) {
      const i=w[0]
      if (!basis.has(i)) {
        const n=w.filter(t=>t===i).length
        basis.set(i,power(w,[0,1,3,2,4][n]))
        break
      }
      w=mul(w,inv(basis.get(i)))
    }
  }
  return [...basis.keys()].sort((a,b)=>a-b)
}
assert.equal(tests.length,200)
const L=tests.map(([u,v])=>{
  const z=mul(read(u),inv(read(v)))
  assert.deepEqual(bracket(P,z),[])
  return z
})
const A = ['abaa','abab','abac','abbb'].map(w=>[...w].map(read).reduce(bracket))
assert.deepEqual(pivots(A.map(h=>bracket(P,h))),[23,29,32,34])
assert.deepEqual(pivots([1,2,3,4,5,6,7,8,9,10,11,13,14].map(i=>L[i-1])),
 [15,19,20,23,24,25,26,29,30,31,32,33,34])
console.log('Four independent commutators and thirteen independent centralizing differences.')
const g=bracket(bracket(by(a,mul(inv(q),by(c,b))),P),P)
assert.deepEqual(mul(L[33],L[68],L[115],inv(L[145])),g)
console.log("g from rows 34, 69, 116 and inverse 146 in R.")

// Transport the common conjugator to keep P and g fixed.
const k=mul(inv(q),by(c,b))
function image(i,j){
  const [u,v]=tests[i-1]
  const z=by(c,power(b,j))
  const f=t=>mul(...[...t].map(l=>l==='c'?z:l==='C'?inv(z):letters[l]))
  const kj=mul(inv(q),by(z,b))
  return by(mul(f(u),inv(f(v))),mul(inv(kj),k))
}
assert.deepEqual(mul(image(45,0),image(161,1),inv(image(187,2))),g)
assert.deepEqual([45,161,187].map(i=>tests[i-1]),[
  ["aCbccAABBcBaBBCABaC","AAbcaCaBABCBaBccBBC"],
  ["AccbCaCaBACBBaBcBBA","BccBaBCBABaCacbAACB"],
  ["BaCaCbccAABBcBaBBCA","BBcBaBBCABaCaCbccAA"]
])
console.log("g from rows 45, 161, inverse 187 with shear exponents 0,1,2 in R.")
