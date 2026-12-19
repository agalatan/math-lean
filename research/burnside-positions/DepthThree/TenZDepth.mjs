// codex-2f29. Run with the path to the math-lean checkout.
// The HWW table is used for the finite quotient separation.
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const url = pathToFileURL(resolve(process.argv[2], 'research/burnside-5/code/shear/alternatingRows.mjs'))
const {M:m,N:n,mul,conj,power,inv,comm,normal,flag} = await import(url)
const pos=[0,1,2,3,4],prod=(...xs)=>xs.reduce(mul)
const v=conj(m,n),plain=[],reflected=[],partner=[],direct=[]
for (const r of pos.slice(1)) for (const s of pos.slice(1)) {
   const M=power(m,r), V=power(v,s)
   const A=comm(M,V), T=prod(power(A,2),inv(M),inv(V)), P=power(T,3)
   const Z=g=>comm(A,conj(A,g))
   direct.push(Z(m),Z(v))
   for (const j of pos) {
     const g=prod(power(m,j),n)
     plain.push(Z(g))
     reflected.push(Z(mul(P,g)))
     partner.push(Z(prod(P,power(m,(6-j)%5),n,inv(T))))
   }
}
const N=normal([...plain,...reflected,...partner,...direct])
assert.deepEqual(flag(N),[15,19,20,23,24,25,26,29,30,31,32,33,34])
assert(reflected.every(w=>normal([w]).length===N.length))
const inside=w=>normal([...N,w]).length===N.length
let mark=mul(n,m)
mark=conj(n,conj(n,mark))
const next=conj(n,mark),A=comm(n,power(next,2))
const row=pos.map(j=>comm(A,mul(inv(power(mul(power(n,j),mark),2)),n)))
const t=inv(n),e=[1,conj(m,t)]
for(let i=2;i<=6;i++)e.push(comm(e.at(-1),t))
const D=row[0]
assert(!inside(D))
assert(inside(comm(D,n)) && inside(comm(D,m)))
const coefficient=w=>pos.filter(k=>inside(mul(inv(power(D,k)),w)))
const coeffs=[...row,comm(A,n),comm(A,mark),e[6],comm(e[5],e[3]),comm(e[5],e[4])].map(coefficient)
assert.deepEqual(coeffs,[1,4,2,0,3,1,0,2,2,0].map(k=>[k]))
console.log('Coefficients at depth three in the order-5^21 quotient',coeffs.flat())
