// codex-2f29. Run with the path to the math-lean checkout.
// This is an independent computation in the finite image, outside the Lean proof.
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const url = pathToFileURL(resolve(process.argv[2], 'research/burnside-5/code/shear/alternatingRows.mjs'))
const {M:m,N:n,mul,conj,power,inv,comm,key,normal,flag} = await import(url)
const pos=[0,1,2,3,4], div=(u,v)=>mul(inv(u),v)
function row(n) {
  const v=conj(m,n), A=comm(m,power(v,2))
  return pos.map(j=>comm(A,mul(inv(power(mul(power(m,j),n),2)),m)))
}
const B=row(n)
const differences=B.map(x=>div(B[0],x))
const D=normal(differences), Z=normal(B)
assert.equal(D.length,21)
assert.equal(Z.length,28)
for(const j of pos) for(const h of [1,2,3,4]) {
  const d=div(B[j],B[(j+h)%5])
  // Containment in D, together with equal order, proves equality.
  assert.deepEqual(flag(normal([d])),flag(D))
  // Killing one of the common values is stronger.
  assert.deepEqual(flag(normal([d,B[j]])),flag(Z))
}
function quotient(L) {
  let gamma=normal([m,n])
  const indices=[]
  for(let i=1;i<=14;i++){
    const rank=normal([...L,...gamma]).length-L.length
    indices.push(rank)
    if(!rank) return indices
    gamma=normal(gamma.flatMap(x=>[comm(x,m),comm(x,n)]))
  }
  throw Error('lower central series did not terminate')
}
assert.deepEqual(quotient(D),[13,11,10,8,6,5,3,2,1,0])
assert.deepEqual(quotient(Z),[6,4,3,1,0])
console.log('Inner differences, 20 directed pairs. Log5 lower central orders',quotient(D))
console.log('With either endpoint killed. Log5 lower central orders',quotient(Z))
for(const j of pos) {
  const N=normal([B[j]]), y=B[(j+1)%5]
  assert.equal(N.length,27)
  assert.deepEqual(quotient(N),[7,5,4,2,0])
  assert.deepEqual(flag(normal([...N,comm(y,m),comm(y,n)])),flag(N))
  assert.equal(normal([...N,y]).length,28)
  console.log('single equation at',j,'log5 lower central orders',quotient(N))
}
let mark=n
for(const [expected,zeros] of [[5,[]],[5,[]],[5,[3]],[1,pos]]){
  const values=row(mark).map(key)
  assert.equal(new Set(values).size,expected)
  assert.deepEqual(pos.filter(i=>values[i]==='0'.repeat(34)),zeros)
  console.log('distinct inner values',expected,'identity positions',zeros)
  mark=conj(m,mark)
}
