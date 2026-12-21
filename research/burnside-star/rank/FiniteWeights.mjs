// research/burnside-star/rank/FiniteWeights.mjs
// codex-2127 · #226. Read the rows from FiniteWeights.py.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {a,b,ad,inv,mul,power,product,closure} from '../code/Hww.mjs'

const {loops,bins,singles} = JSON.parse(readFileSync(0,'utf8'))
const x = [-1,0,1,2,3].map(i => ad(power(a,-i),b))
const five = [0,1,2,3,4]
const T = five.map(t => {
  const d0 = mul(power(x[2],-t),power(x[1],-t))
  const d3 = power(x[3],t)
  const y = [ad(d0,x[0]),ad(d0,x[1]),x[2],x[3],ad(d3,x[4])]
  return w => product(w.map(i => i>0 ? y[i-1] : inv(y[-i-1])))
})
const read = T[0], U = closure(loops.map(read))
assert.equal(U.length,28)

function reduce(g,limit=35) {
  for (const u of U) {
    const i = u.findIndex(Boolean)
    if (i>=limit) break
    while (g[i]) g = mul(g,u)
  }
  return g
}
const eta = g => reduce(g,23)[23]
const match = (g,h) => !reduce(mul(g,inv(h))).some(Boolean)
for (const [pos,neg] of bins) {
  const left = pos.map(read), right = neg.map(read)
  assert(left.every((g,i) => match(g,right[i])) ||
         left.every((g,i) => match(g,right[right.length-1-i])))
}

const ht = T.map(f => f([-2,1,3]))
const hm = five.map(t => product(ht.slice(0,t)))
const zt = T.map(f => f([2,2,3,3]))
const iz = inv(zt[0])
assert.deepEqual(zt.map(g => eta(mul(iz,g))),[0,2,1,2,0])
for (const p of singles) {
  const pt = T.map(f => f(p))
  for (const m of five) {
    const values = five.map(i => {
      const j = (m+i)%5
      return eta(product([iz,zt[j],power(ht[j],m),pt[j],inv(pt[m]),inv(hm[m])]))
    })
    assert.equal(values.reduce((a,b) => a+b)%5,0)
  }
}
console.log(bins.length,'bins cancel in pairs. Empty trace offsets 0,2,1,2,0.')
console.log(singles.length*5,'singleton and sector combinations pass the slope test.')
