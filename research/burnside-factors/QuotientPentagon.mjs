// codex-8e3d, #530. QuotientPentagon.md. Reduction in Z * C5 only.
// Products with composite fifth powers are checked BEFORE imposing them.
import assert from 'node:assert/strict'
import {I,reduce as red,cj,k,e,d,v,psi,J} from './LiteralB.mjs'

const five=[0,1,2,3,4], mod=n=>(n%5+5)%5
const sub=(x,a,b)=>red([...x].map(c=>({a,b,A:I(a),B:I(b)})[c]).join(''))
const sigma=x=>sub(x,'aBB','b'), eps=x=>sub(x,'babb','B')
const it=(f,x,n)=>Array.from({length:n}).reduce(f,x)
const pow=(x,n)=>red((n<0?I(x):x).repeat(Math.abs(n)))
const product=xs=>red(xs.join(''))
const norm=x=>product(five.map(i=>it(psi,x,i)))
const c=red(e+e), z=[''], blocks=[]
for(const x of ['a','b']) {
  assert.equal(it(sigma,x,5),x)
  assert.equal(it(psi,x,5),cj(x,I(J)))
  assert.equal(eps(eps(x)),x)
  assert.equal(psi(eps(psi(eps(x)))),x)
}
assert.equal(sigma(e),e)
assert.equal(sigma(d),cj(d,c))
assert.equal(eps(J),I(J))
assert.equal(psi(eps(k)),I(k))
assert.equal(norm(k),I(J))
for(const i of five) {
  blocks.push(it(sigma,k,i))
  assert.equal(blocks[i],red('b'+cj(v,pow(c,i))))
  z.push(red(blocks[i]+z[i]))
  assert.equal(z[i+1],red(z[i]+it(psi,k,i)))
}
assert.equal(z[5],I(J))
assert.equal(red(I(blocks[0])+blocks[1]),red(I(cj(c,v))+c))

const triples=new Set()
for(const i of five) for(const r of [1,2]) {
  const j=mod(i+r), l=mod(i+2*r)
  triples.add([i,j,l].sort().join(''))
  assert.equal(cj(I(blocks[i])+blocks[j],pow(c,r)),red(I(blocks[j])+blocks[l]))
}
assert.equal(triples.size,10)

const u=eps('a'), w='bbaB', s='abaB'
assert.equal(s,red('a'+u+'bb'))
assert.equal(red(s+s),red('a'+u+w+w))
assert.equal(psi('a'),cj(u,w+w+'AA'))
assert.equal(psi(u),red('aa'+w+'AA'))

for(const m of five) {
  const g=red('b'+pow(e,m)), h=red(pow(e,-m)+v), p=red(c+g)
  assert.equal(eps(g),I(g))          // R = psi^-1 eps
  assert.equal(psi(eps(h)),I(h))    // R = eps
  const hs=[], ts=[]
  for(const i of five) {
    const hi=cj(h,pow(c,i)), t=red(pow(c,i)+pow(g,i))
    hs.push(hi)
    ts.push(t)
    const r=it(psi,g,i), lower=it(psi,h,i)
    assert.equal(r,cj(g,z[i]))
    assert.equal(lower,cj(hi,z[i]))
    assert.equal(red(g+hi),blocks[i])
    assert.equal(z[i+1],red(hi+z[i]+psi(r)))
    assert.equal(z[i+1],red(g+z[i]+lower))
    const q=red(pow(g,-i)+z[i])
    const next=red(pow(g,-i-1)+z[i+1])
    assert.equal(next,red(q+lower))
    assert.equal(next,red(cj(h,t)+q))
  }
  assert.equal(ts[1],p)
  assert.equal(cj(p,g),red(I(ts[1])+ts[2]))
  const reverse=product(hs.slice().reverse())
  assert.equal(reverse,red(pow(hs[4]+c,5)+pow(c,-5)))
  assert.equal(red(reverse+psi(norm(g))),I(J))
  assert.equal(norm(h),red(pow(g,-5)+I(J)))
}
console.log('10 triples, first-letter identities, five splittings and eleven reflections checked')

// The given partial permutation for psi^j has 0 -> 0, l -> i, -i -> -l.
// Follow tau^s psi^j from 0 until it returns, using only these three arrows.
let cases=0
for(const i of five.slice(1)) for(const l of five.slice(1)) if(i!==l) {
  const f=new Map([[0,0],[l,i],[mod(-i),mod(-l)]])
  const s=l===mod(-i)||l===mod(-2*i)?l:mod(-i)
  const cycle=[0]
  do {
    assert(cycle.length<=3 && f.has(cycle.at(-1)))
    cycle.push(mod(f.get(cycle.at(-1))+s))
  } while(cycle.at(-1)!==0)
  assert(25%(cycle.length-1)!==0)
  cases++
}
assert.equal(cases,12)
const n=1+4*25
assert.equal(n,101)
assert.equal(n*(n-1)/2,5050)
console.log(cases,'cycle cases,',n,'indices and',n*(n-1)/2,'pairs per list')
