// codex-8e3d · task #218. Exact HWW computation for Path.md.
// Run with Node.js >=20 from research/burnside-star.
import assert from 'node:assert/strict'
import {pathToFileURL} from 'node:url'
const load = name => import(pathToFileURL(process.cwd()+'/'+name).href)
const {rows} = await load('../burnside-5/tools/hww.mjs')
const {mod,closure,v,inv,a,b,power,product,ad,bracket,mul,zero} = await load('code/Hww.mjs')

const lead = x => x.findIndex(Boolean)
const derived = gens => closure(gens.flatMap(x => gens.map(y => bracket(x,y))),gens)
const G = closure(v), Gp = derived(v)
const pair = [1,2].map(i => ad(power(a,-i),b))
const L = closure(pair)
const z = product([inv(v[0]),power(v[1],3),power(v[2],-3),v[3]])
assert.deepEqual(G.map(lead),[2,5,8,10,14,17,20,22,26,28,31,34])
assert.deepEqual(Gp.map(lead),[8,14,17,22,26,28,31,34])
assert.deepEqual(L.map(lead),[2,3,5,8,10,14,17,18,22,26,28,31,33,34])
assert.equal(lead(z),8)
assert.equal(closure(Gp.concat([z])).length,Gp.length+1)

// For the HWW tails R_i check [R_i,R_j] <= R_k.
for (const [i,j,k] of [[8,8,25],[8,4,13],[14,4,25]]) {
  for (const [[u,w],tail] of rows)
    if ((u>=i && w>=j) || (u>=j && w>=i)) assert(tail.every(e => e>=k))
}
const first = x => [mod(3*x[8]+x[12]),mod(x[8]+4*x[10]+x[12])]
const last = x => mod(4*x[12]+3*x[14]+x[17]+2*x[18]+2*x[20]+x[21]+x[24])
for (const x of [...Gp,z]) assert.deepEqual(first(x),[0,0])
const L8 = L.filter(x => lead(x)>=8)
assert.deepEqual(L8.slice(0,2).map(first),[[3,0],[0,1]])
for (const x of L8.slice(2)) assert.deepEqual(first(x),[0,0])
for (const x of [...Gp,...L8.slice(2)]) assert.equal(last(x),0)
assert.equal(last(z),3)
console.log('Pivots for G, G-prime and L:', ...[G,Gp,L].map(B=>B.map(lead).join(',')))
console.log('Two low forms on the escaping pivots:', L8.slice(0,2).map(first))
console.log('Final form on the fixed-line representative:', last(z))

// In R_a, the subgroup F on three successive b_i has index 25.
// Reduce on the right, so the state of g is its left coset gF.
const F = closure([b,...pair])
assert.deepEqual(Array.from({length:33},(_,i)=>i+2).filter(i=>!F.some(x=>lead(x)===i)),[6,11])
function representative(x) {
  for(const u of F) while(x[lead(u)]) x=mul(x,u)
  return x
}
const orbit=[zero()]
for(const x of orbit) for(const d of v.slice(0,4)) {
  const y=representative(mul(d,x))
  if(orbit.every(z=>z[6]!==y[6] || z[11]!==y[11])) orbit.push(y)
}
assert.equal(orbit.length,25)
console.log('Pivots omitted in R_a: 6,11. Orbit size:',orbit.length)
