// codex-8e3d · #213. See Measure.md. Import from the single-root replay.
// Working directory and STAR_WEIGHTS as for E27.mjs.
import assert from 'node:assert/strict'
import {pathToFileURL} from 'node:url'
const load = name => import(pathToFileURL(process.cwd()+'/'+name).href)
const {C,c,natural} = await load('rank/E27.mjs')
const {plus,mod,one,span,U16:U} = await load('rank/Check27.mjs')
const {central,fifth,dictionaries,active} = await load('code/circuits/Jet.mjs')
const {normal} = await load('code/circuits/Reverse.mjs')

const p = word => central(fifth(word))
const roots = dictionaries[1].concat(active)
const shift = word => normal([...word].map(a=>a==='a'?'aB':a==='A'?'bA':a).join(''))
const height = word => [...word].reduce((z,a)=>z+(a==='a')-(a==='A'),0)
const scale = (k,r) => r.map(x=>mod(k*x))
const zero = one[1]
const inv = [0,1,3,2,4]
const leakage = p('aB')
const powers = roots.map(p)
const shifted = roots.map(w=>plus(p(shift(w)),leakage,-height(w)))

// Construct t = T_D - 1 on E by carrying the output through elimination.
// The correction -height(w) p(aB) is essential for nonvertical roots.
const pivots=[]
function reduce(v,z,insert=false) {
  for(let i=0;i<31;i++)if(v[i]) {
    const row=pivots[i]
    if(!row) {
      assert(insert)
      const k=inv[v[i]]
      pivots[i]=[scale(k,v),scale(k,z)]
      return
    }
    z=plus(z,row[1],-v[i])
    v=plus(v,row[0],-v[i])
  }
  if(insert)assert.deepEqual(z,zero)
  else return scale(-1,z)
}
for(const [i,v] of powers.entries())reduce(v,plus(shifted[i],v,-1),true)
assert.equal(pivots.filter(Boolean).length,31)
const t = v => reduce(v,zero)
const [S2,S3,Fplus,C1,,,,C5] = natural
const F = p('ABBab')
const mix = [C5,plus(C1,c)]
const common = [plus(S3,S2,-2),C1,C5,c]
const inside = (a,b) => assert.equal(span(a.concat(b)),span(b))
assert.equal(span(U),9)
assert.equal(span(C.concat([S2,S3,Fplus,C1,C5,c])),9)
inside(C.concat([S2,S3,Fplus,C1,C5,c,F]),U)
for(const v of C.concat([S2,S3,C1,C5,c,F]))assert.deepEqual(t(v),zero)
assert.deepEqual(t(Fplus),scale(2,c))
inside([plus(plus(plus(plus(F,S2,-1),C1,-2),C5,-1),c,-3)],C)
assert.equal(span(C.concat(common)),7)
assert.equal(span(C.concat(mix)),5)
let layer=powers
const sizes=[]
for(let i=1;i<=5;i++) {
  layer=layer.map(t)
  const L=layer.concat(C)
  const row=[span(layer),span(L),span(L.concat(U))]
  sizes.push(row)
  if(i<=3) {
    inside(common,L)
    assert.equal(row[1]+span(U)-row[2],7)
  } else if(i===4) {
    inside(mix,L)
    assert.equal(row[1],5)
    inside([plus(S2,c)],L.concat([F]))
  }
}
assert.deepEqual(sizes,[[21,22,24],[13,16,18],[7,10,12],[2,5,9],[0,3,9]])
assert.deepEqual([mod(2+3*3),mod(2*4+3*3),mod(4+3*2)],[1,2,0])
console.log('Shear differences on E, ranks with C and with U:',sizes)
