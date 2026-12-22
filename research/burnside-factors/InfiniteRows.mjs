// research/burnside-factors/InfiniteRows.mjs
// codex-2127 · #538. Finite checks for InfiniteRows.md, outside Lean.
import assert from 'node:assert/strict'
const inv=w=>[...w].reverse().map(c=>c===c.toUpperCase()?c.toLowerCase():c.toUpperCase()).join('')
function reduce(w) {
  const a=[]
  for(const c of w) {
    if(a.at(-1)===inv(c)) a.pop()
    else a.push(c)
  }
  return a.join('')
}
const eq=(a,b)=>assert.equal(reduce(a),reduce(b))
const cj=(a,b)=>inv(b)+a+b
const br=(a,b)=>inv(a)+cj(a,b)
const children=i=>['u'.repeat(i)+'V'.repeat(2*i)+'u'.repeat(i),
                   'V'.repeat(i)+'u'.repeat(2*i)+'V'.repeat(i)]
for(const i of [1,2]) {
  const P='u'.repeat(i)+'V'.repeat(i)
  const [s,r]=children(i)
  eq(cj(s,P),r)
}
eq(('U'+children(1)[0]+'U').repeat(2)+'vvvvv','v')
let [p,q]=['uv','vu']
for(let j=0;j<5;j++) {
  const a=p+inv(q), b=inv(q)+p
  eq(cj(a,p),b)
  eq(inv(a)+p,q)
  ;[p,q]=[a,b]
}
assert.equal(p.length,64)

// Run substitution modulo the two generator orders, retaining signed lengths.
function counts(w) {
  const runs=[]
  for(const c of w) {
    const letter=c.toLowerCase()
    let n=c===letter?1:-1
    if(runs.at(-1)?.letter===letter)n+=runs.pop().n
    n=(n+7)%5-2
    if(n)runs.push({letter,n})
  }
  return [1,2].map(j=>runs.filter(r=>Math.abs(r.n)===j).length)
}
for(const i of [1,2])for(const w of children(i)){
  assert.deepEqual(counts(w),i===1?[2,1]:[1,2])
  assert.deepEqual(counts(w+w),i===1?[2,3]:[3,2])
}
function code(i) {
  const k=i.toString(2).slice(1), h=(k.length+1).toString(2).slice(1)
  return '1'.repeat(h.length)+'0'+h+k
}
const addresses=Array.from({length:4096},(_,i)=>code(i+1)).sort()
for(let i=1;i<addresses.length;i++)assert(!addresses[i].startsWith(addresses[i-1]))

// Map each pair of vertex words to one slot at a time. In the shared
// earlier slots both entries belong to an abelian group. Use two powers
// of one letter there, and independent free letters in the active slot.
const n=5
let cases=0
for(let mask=0;mask<2**(n*(n-1)/2);mask++) {
  const edge=(i,j)=>mask & (1<<(j*(j-1)/2+i))
  function slot(i,h,k) {
    if(i===h)return 'a'.repeat(k)
    return h<i&&!edge(h,i)?'b'.repeat(k):''
  }
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    for(let h=0;h<n;h++) {
      const a=slot(i,h,1),b=slot(j,h,2)
      const active=h===i&&!edge(i,j)
      eq(br(a,b),active?br('a','bb'):'')
      eq(br(cj(a,b),cj(b,a)),active?br(cj('a','bb'),cj('bb','a')):'')
    }
    cases++
  }
}
assert.equal(cases,10240)
console.log('Child conjugations, recovery, five recursions, run counts,',
  addresses.length,'addresses and',cases,'vertex pairs verified.')
