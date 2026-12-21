// codex-8e3d · #222. Fixed points in LineBound.md. Run from research/burnside-star.
import assert from 'node:assert/strict'
import {pathToFileURL} from 'node:url'
const load = name => import(pathToFileURL(process.cwd()+'/'+name).href)
const {rows} = await load('../burnside-5/tools/hww.mjs')
const {zero, a, b, v, times, inv, mul, ad, bracket, closure} = await load('code/Hww.mjs')
const gen = i => times(35, j => Number(i === j))
const lead = g => g.findIndex(Boolean)
const marks = closure(v).map(lead)
assert.deepEqual(marks,[2,5,8,10,14,17,20,22,26,28,31,34])
const defs = []
for(const [[j,i],tail] of rows) {
  assert(tail.every(k=>k>j))
  if(tail.length===1) defs[tail[0]] ??= [j,i]
}
const d = mul(inv(ad(inv(a),b)),inv(b))
function check(x,y,sources,targets) {
  const values = [zero(),x,y]
  for(let i=3;i<=34;i++) {
    const [j,k]=defs[i]
    assert(j<i && k<i)
    assert.deepEqual(gen(i),bracket(gen(j),gen(k)))
    values.push(bracket(values[j],values[k]))
  }
  const pivots = sources.map(i=>lead(mul(values[i],inv(gen(i)))))
  assert.deepEqual(pivots,targets)
  assert(pivots.every((p,i)=>!marks.includes(p) && (i===0 || p>pivots[i-1])))
  console.log('Sources',sources,'difference pivots',pivots)
}
check(ad(d,mul(a,inv(b))),ad(d,b),[6,11,23,29,32],[7,12,24,30,33])
check(a,inv(b),[3,4,6,12,13],[3,4,6,12,13])

// Normalize n to one and use denominator 10*5^5 everywhere.
const m=5**5
const upper=3*m+4+5*5+20
assert(upper*125 < 38*10*m)
assert.equal(3*(1+3*(5-1)),39)
console.log('Dimension at most',upper,'/',10*m,'of n, below 38/125')
