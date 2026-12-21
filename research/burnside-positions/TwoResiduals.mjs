// codex-8e3d, #475. TwoResiduals.md. Uppercase denotes inversion.
import assert from 'node:assert/strict'
import {a,h as u,inv,mul,pow,first,one} from '../burnside-pentagon/collect.mjs'
import {subgroup} from '../burnside-factors/FifthCharacter.mjs'

const change = c => c === c.toUpperCase() ? c.toLowerCase() : c.toUpperCase()
const inverse = s => [...s].reverse().map(change).join('')
const reduce = s => [...s].reduce((r,c) => r.endsWith(change(c)) ? r.slice(0,-1) : r+c,'')
const flip = s => [...s].map(c => ({x:'y',y:'x',X:'Y',Y:'X'})[c]).join('')
const theta = s => [...s].map(change).join('')
const phi = s => reduce('x'+theta(s)+'X')
const next = ([a,b]) => [reduce(a+inverse(b)),reduce(inverse(b)+a)]

function pairs(step) {
  const b = reduce(inverse(step)+'xyXY'+step)
  const rows = [['xyXY',b]]
  for(let i=0;i<3;i++) {
    const [p,q] = rows[i], [r,s] = next(rows[i])
    assert.equal(s,reduce(inverse(p)+r+p))
    assert.equal(r,reduce(p+inverse(q)))
    rows.push([r,s])
  }
  return rows
}
const left = pairs('xyX'), right = pairs('xy')
assert.equal(left[0][1],'YxyX')
assert.equal(right[0][1],'XYxy')
for(const [rows,map] of [[left,phi],[right,theta]]) {
  for(const [i,[p,q]] of rows.entries()) {
    const expected = [[q,p],[inverse(p),inverse(q)],[inverse(q),inverse(p)],[q,p]]
    assert.deepEqual([map(p),map(q)],expected[i])
  }
}
assert.equal(left[3][0],'xyXYxYXyyxYXYxyXYxyXyxYYXyxyXY')
assert.equal(right[3][0],'xyXYYXyxyxYXXYxyXYxyyxYXYXyxxyXY')
assert.equal(right[2][0],'xyXYYXyxyxYXXYxy')
assert.equal(flip(right[2][0]),right[2][1])
assert.deepEqual([left[3],right[3],right[2]].map(r=>r.map(s=>s.length)),
                 [[30,30],[32,32],[16,16]])
console.log('Free identities and the two 30-, 32- and 16-letter pairs checked')

// HWW marking t = a, z = u. Only the 16-letter test needs this computation.
const cj = (x,y) => mul(inv(y),x,y)
const z = [u]
for(let i=1;i<5;i++)z.push(cj(z.at(-1),a))
const [,v,w,x,y] = z
const J = subgroup([v,cj(v,u),mul(inv(u),w)]).sort((r,s)=>first(r)-first(s))
assert.equal(J.length,24)
for(const s of right[2]) {
  const word = mul(...[...s].map(c => ({x,y,X:inv(x),Y:inv(y)})[c]))
  assert.notDeepEqual(word,one)
  let g = word
  for(const b of J) {
    const i = first(b)
    assert.equal(b[i],1)
    if(g[i])g = mul(pow(b,5-g[i]),g)
  }
  assert.deepEqual(g,one)
}
console.log('Both 16-letter words nontrivial in R and in the image of J')
