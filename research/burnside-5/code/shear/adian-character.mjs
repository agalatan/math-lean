// codex-8e3d, #604. A height projection on the second Adian level.
import assert from 'node:assert/strict'
import { a as x, h as y, first, inv, mul, one }
  from '../../../burnside-pentagon/collect.mjs'

const images = ['aBc','bCa','cAb','CbA','AcB','BaC']
let blocks = ['xy','xyx','xyyx','xy','xyx','xyyx']
for (let k=0; k<2; k++) blocks = images.map(w =>
  Array.from(w, c => blocks['abcABC'.indexOf(c)]).join(''))
const [a,b,c,f,g,h] = blocks
const reverse = {x:'X', y:'Y', X:'x', Y:'y'}
const inverse = w => Array.from(w, t => reverse[t]).reverse().join('')
const basis = [b+inverse(a), c+inverse(a), a+f, a+g, a+h]
const letter = {x,y,X:inv(x),Y:inv(y)}
const marked = w => mul(one, ...Array.from(w, t => letter[t]))

// Quotient on coordinates 1 through 5, discarding entries strictly above.
const row = [x, y, inv(y), inv(x), one]
function projection(w) {
  let i = 0, v = one
  for (const t of w) {
    if (t === 'x' || t === 'X') i = (i + (t==='x' ? 1 : 4)) % 5
    else {
      assert(t==='y' || t==='Y')
      v = mul(v, t==='y' ? row[i] : inv(row[i]))
      v.fill(0,6)
    }
  }
  assert.equal(i,0)
  return Array.from(v.slice(1,6))
}

// R x class-three x additive F5 in 40 coordinates.
// The leading dummy zero allows one-based first-nonzero indices.
function pair(u,v) {
  const part = (w,i) => {
    const z = one.slice()
    z.set(w.slice(i,i+5), 1)
    return z
  }
  const combine = i => Array.from(mul(part(u,i),part(v,i)).slice(1,6))
  return [...mul(u.slice(0,35), v.slice(0,35)), ...combine(35), (u[40]+v[40])%5]
}
const zero = Array(41).fill(0)
function power(v,n) {
  let r = zero
  for (let i=0; i<n; i++) r = pair(r,v)
  return r
}
const comm = (u,v) => pair(power(pair(v,u),4),pair(u,v))
const marks = basis.map((w,i) => [...marked(w), ...projection(w), +(i===1)])
const rows = [], pivots = new Map()
function insert(v) {
  for (let i=first(v); i>0; i=first(v)) {
    if (!pivots.has(i)) {
      const row = power(v,[0,1,3,2,4][v[i]])
      assert.equal(row[i],1)
      rows.push(row)
      pivots.set(i,row)
      return
    }
    v = pair(power(pivots.get(i),5-v[i]), v)
  }
}
marks.forEach(insert)
for (let i=0; i<rows.length; i++) for (let j=0; j<i; j++) insert(comm(rows[i],rows[j]))
rows.sort((u,v)=>first(u)-first(v))
function verify(v,start) {
  for (const u of rows.slice(start)) {
    const k = v[first(u)]
    if (k) v = pair(power(u,5-k),v)
  }
  assert.deepEqual(v,zero)
}
for (const v of marks) verify(v,0)
for (const [i,v] of rows.entries()) {
  assert.deepEqual(power(v,5),zero)
  for (let j=0; j<i; j++) verify(comm(v,rows[j]),i+1)
}
const kernel = rows.filter(v => first(v)>34)
assert.equal(rows.length-kernel.length,31)
console.log('rank',rows.length,'kernel rows',kernel.map(v=>v.slice(35).join('')))

assert.deepEqual(kernel.map(v=>v.slice(35).join('')),['000120','000012'])
for (const v of kernel) {
  const [a,b,c,u,w,m] = v.slice(35)
  assert.equal(a+b+c,0)
  assert.equal((u+2*w)%5,m)
}

function norm(q) {
  const z = projection(q.repeat(5))
  assert.deepEqual(z.slice(0,3),[0,0,0])
  return z.slice(3)
}
const r = ['x','xx','XX','X'], t = ['y','yy','YY','Y']
const dist = Array(5).fill(0)
for (let i=1;i<=4;i++) for (let j=1;j<=4;j++)
  for (let k=1;k<=4;k++) for (let l=1;l<=4;l++) {
    const [u,v] = norm(r[i-1]+t[j-1]+r[k-1]+t[l-1])
    const z = (u+2*v)%5
    assert.equal(z,i+k===5 ? 0 : (2*(i-k)*j*l*(j-l)%5+5)%5)
    dist[z]++
  }
assert.deepEqual(dist,[160,24,24,24,24])
console.log('four-syllable counts',dist.join(' '))
