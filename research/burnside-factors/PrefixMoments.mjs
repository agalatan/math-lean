// codex-8e3d, #449. Free lifts and the finite affine-coordinate lists.
import assert from 'node:assert/strict'
const flip=c=>String.fromCharCode(c.charCodeAt(0)^32)
const inv=x=>[...x].reverse().map(flip).join('')
function reduce(x) {
  let r=''
  for(const c of x) r=r.endsWith(flip(c))?r.slice(0,-1):r+c
  return r
}
const v=i=>i<0?'V'.repeat(-i):'v'.repeat(i)
const f=i=>'W'+v(-2*i)+'u'+v(2*i-1)
const expand={l:'WuV',r:'vUVu',v:'v'}
const evalWord=x=>reduce([...x].map(c=>c<'a'?inv(expand[flip(c)]):expand[c]).join(''))
const range=n=>Array.from({length:n},(_,i)=>i), five=range(5)
const lift=i=>'l'+range(2*i).map(j=>v(-j)+'r'+v(j)).join('')
const prefix=(i,c)=>range(i).map(lift).join('')+v(-c*i)
const mod=i=>(i%5+5)%5
const moments=x=>[...'lvr'].map(t=>mod([...x].reduce((a,c)=>a+(c===t)-(c===flip(t)),0)))
for(const i of five) assert.equal(evalWord(lift(i)),reduce(f(i)))
const union=new Set(),freq=[0,0,0,0,0]
for(const c of five) {
  const values=new Set()
  for(const i of five) for(const j of five) {
    if(i===j && i!==0) continue
    const z=moments(prefix(i,c)+inv(prefix(j,c)))
    assert.deepEqual(z,[mod(i-j),mod(-c*(i-j)),mod(i*(i-1)-j*(j-1))])
    values.add(z.join())
    union.add(z.join())
    if(c===0) freq[z[0]]++
  }
  assert.equal(values.size,21)
}
assert.equal(union.size,101)
assert.equal(freq.reduce((s,n)=>s+n*(n-1)/2,0),40)
const all=new Set()
for(const i of five) for(const j of five) for(const k of five)
  all.add(moments('l'.repeat(i)+v(j)+'r'.repeat(k)).join())
assert.equal(all.size,125)
console.log('Free lifts, 40 same-difference comparisons and lists of 21, 101, 125 checked')
