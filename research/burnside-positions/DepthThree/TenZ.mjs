// codex-2f29. Run with the path to the math-lean checkout.
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const url = pathToFileURL(resolve(process.argv[2], 'research/burnside-5/code/shear/alternatingRows.mjs'))
const {M:x,N:y,mul,conj,power,inv,comm,key,normal,flag} = await import(url)
const pos=[0,1,2,3,4],prod=(...xs)=>xs.reduce(mul)
function words(m,n) {
 const v=conj(m,n), out={plain:[],twist:[],direct:[]}
 for (const r of pos.slice(1)) for (const s of pos.slice(1)) {
   const M=power(m,r), V=power(v,s)
   const A=comm(M,V), T=prod(power(A,2),inv(M),inv(V)), P=power(T,3)
   const Z=g=>comm(A,conj(A,g))
   out.direct.push(Z(m),Z(v))
   for (const j of pos) {
     const g=prod(power(m,j),n)
     out.plain.push(Z(g))
     out.twist.push(Z(mul(P,g)))
   }
 }
 return out
}
const {plain,twist,direct}=words(x,y)
for (const family of [plain,twist,direct]) {
  const N=normal(family)
  const ranks=family.map(w=>normal([w]).length)
  const size=family===direct?8:13
  assert(ranks.every(k=>k===size))
  assert.equal(N.length,family===direct?9:13)
  console.log(family.length,flag(N),new Set(ranks))
}
const join=normal([...plain,...twist,...direct])
assert.equal(join.length,13)
console.log('all',flag(join))
let gamma=normal([x,y])
const series=[]
for(let i=1;i<=10;i++) {
  series.push(normal([...gamma,...join]).length-join.length)
  gamma=normal(gamma.flatMap(w=>[comm(w,x),comm(w,y)]))
}
assert.deepEqual(series,[21,19,18,16,13,11,7,4,2,0])
console.log('lower central orders in base five',series)
for(const [m,n] of [[comm(x,y),x],[x,conj(x,y)]]) {
 for (const family of Object.values(words(m,n))) {
   assert(family.every(w=>key(w)==='0'.repeat(34)))
   console.log('marked',family.length,'vanish')
 }
}
