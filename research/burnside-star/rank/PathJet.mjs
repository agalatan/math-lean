// codex-8e3d · #218. Exact second-order quotient for the shear tests in Path.md.
import assert from 'node:assert/strict'
import {pathToFileURL} from 'node:url'
const load = name => import(pathToFileURL(process.cwd()+'/'+name).href)
const {central,secondJet:J,dictionaries,active} = await load('code/circuits/Jet.mjs')
const {normal} = await load('code/circuits/Reverse.mjs')
const mirror = w => [...w].map(c=>({b:'B',B:'b'})[c]||c).join('')
const height = q=>[...q].reduce((z,c)=>z+(c==='a')-(c==='A'),0)
const cache = new Map()
function p(w) {
  if(!w) return J.vector()
  if(!cache.has(w)) cache.set(w,J.fifth(w))
  return cache.get(w)
}
// Only use the degree-zero block to compute associated graded maps.
function shear(q,i) {
  const b = 'b'.repeat(i), B = 'B'.repeat(i)
  const w = normal([...q].map(c=>c==='a'?'a'+B:c==='A'?b+'A':c).join(''))
  const law = p(normal('a'+B)), raw = p(w), v = J.vector()
  const e = height(q)
  for(let j=0;j<J.N;j++) v[j]=(raw[j]-e*law[j]+50)%5
  return v
}
const X=v=>J.shift(v,1), Y=v=>J.shift(v,2)
function run(words) {
  const S=words.flatMap(q=>[q,mirror(q)].flatMap(w=>[0,1,2,3,4].map(i=>shear(w,i))))
  J.reset()
  assert.deepEqual(J.stats(),[31,51,84])
  for (const v of S) {
    J.insert(X(Y(v)))
    J.insert(Y(Y(v)))
  }
  const low = J.stats()
  for(const v of S) J.insert(Y(v))
  const y=J.stats()
  for(const v of S) J.insert(X(v))
  const xy=J.stats()
  for(let i=0;i<J.N;i++) {
    const u=J.vector()
    u[2*J.N+i]=1
    J.insert(u)
  }
  const all=J.stats()
  assert.deepEqual(low,[31,51,51])
  assert.deepEqual(y,[31,33,33])
  assert.deepEqual(xy,y)
  assert.deepEqual(all,[31,31,31])
  console.log('Seeds:',words,'dimensions:',low,y,xy,all)
}
run(['AAB','AABAb','AABBaB'])
run(['AAB','AABAb','AABBab'])
run(['AABAbb','AABAb','AABBaB']) // codex-8e3d · #222, Seven.md

// A lower bound on the number of input orbits for this formal row test.
// Pair each spanning column with its shear and mirror on E.
const tuples = []
J.reset()
for(const q of ['AAB','AABAb','AABBaB',...dictionaries[1],...active]) {
  const block = [q,mirror(q)].map(w=>[0,1,2,3,4].map(i=>shear(w,i)))
  for(let j=0;j<2;j++) for(let i=0;i<5;i++) {
    const v = block[j][i]
    tuples.push([v,block[j][(i+1)%5],block[1-j][(5-i)%5]])
    J.insert(v.slice())
  }
  if(J.stats()[0]===0)break
}
console.log('Spanning test:',J.stats(),tuples.length)
assert.equal(J.stats()[0],0)
J.reset()
for(const [v] of tuples) J.insert(Y(Y(v)))
console.log('After YY:',J.stats())
assert.deepEqual(J.stats(),[31,51,66])
for(const i of [1,2]) {
  for(const row of tuples) {
    const diff=row[i].map((c,j)=>(c+5-row[0][j])%5)
    J.insert(X(Y(diff)))
  }
  console.log('After XY differences:',J.stats())
  assert.deepEqual(J.stats(),[31,51,i===1?57:54])
}

// codex-8e3d · #222. The six types also give independent totals.
// Compute (T-1)E on the same spanning set, then adjoin U and the six powers.
const {span,U16} = await load('rank/Check27.mjs')
const image = tuples.map(([v,tv])=>central(tv.map((c,i)=>(c+5-v[i])%5)))
const six = ['AABAbb','AABAb','AABBaB'].flatMap(q=>[q,mirror(q)])
const ranks = [span(image),span(image.concat(U16)),span(image.concat(U16,six.map(q=>central(p(q)))))]
assert.deepEqual(ranks,[21,24,30])
console.log('Shear differences, with U, with the six powers:',ranks)
