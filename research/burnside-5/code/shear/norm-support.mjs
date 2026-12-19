// codex-8e3d, #121. Exact counts for S43 and S45 in LEFTNORMS.md.
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"

// A scaled B4 word must leave every section in the infinite case.
const source = readFileSync(new URL("../../Burnside5/Statement.lean",import.meta.url),"utf8")
const spell = source.match(/def text42 := "([xyXY]+)"/)[1]
assert.equal(spell.length,42)
assert.equal(spell.match(/[yY]/g).length,18)
for (let mask=1;mask<32;++mask) {
  // All partitions also occur among the ordered compositions of 5.
  if (!(mask&16)) continue
  let size=0, parts=0, cross=0
  for (let j=0;j<5;++j) {
    ++size
    if (mask&(1<<j)) { ++parts; cross+=size*(5-size); size=0 }
  }
  if (parts>1) assert(cross<=6*parts)
  else assert.equal(cross,0)
}
assert.equal(18*6*5,4*5*27)
console.log("18 y letters, normalized transversal support gap 5/27")

// c^a d^b c^i d^e c^f, where i is fixed or summed.
// Reduced strings with endpoints of type c, and Heisenberg coordinates
// c^A d^B [d,c]^Z. Every intermediate string has at most five syllables.
function count(choices) {
  const ordinary = new Map(), finite = new Map()
  const inc = (m,k) => m.set(k, ((m.get(k) || 0)+1)%5)
  for (const i of choices) for (let a=0;a<5;++a) for (let b=0;b<5;++b)
    for (let e=0;e<5;++e) for (let f=0;f<5;++f) {
      const row = []
      for (const [letter,t] of [a,b,i,e,f].entries()) if (t) {
        const base = letter%2
        let r = t
        if (row.at(-1)?.[0]===base) r = (r+row.pop()[1])%5
        if (r) row.push([base,r])
      }
      inc(ordinary, JSON.stringify(row))
      inc(finite, [(a+i+f)%5,(b+e)%5,(b*i+(b+e)*f)%5].join(','))
    }
  for (const v of finite.values()) assert.equal(v,0)
  return [1,2,3,4].map(t=>[...ordinary.values()].filter(z=>z===t).length)
}
for (const i of [1,2,3,4]) assert.deepEqual(count([i]),[400,100,0,0])
assert.deepEqual(count([0,1,2,3,4]),[1600,0,100,0])
console.log("norm product supports 500 and 1700 (infinite), 0 and 0 (finite)")

// Lower bound on sum d(d-1) for n degrees summing to e.
function pairs(n,e) {
  if (!n) { assert.equal(e,0); return 0 }
  const d = Math.floor(e/n)
  return d*(2*e-(d+1)*n)
}
// Upper bound for edges in a square-free bipartite graph on n vertices.
function cap(n) {
  let best = 0
  for (let a=0;a<=n;++a) {
    const b = n-a
    for (let e=best+1;e<=a*b;++e)
      if (pairs(a,e)<=b*(b-1) && pairs(b,e)<=a*(a-1)) best = e
  }
  return best
}
const caps = Array.from({length:22},(_,n)=>cap(n))

// Degree counts of the five-label graph. In orbit mode s,t,u,v,w
// count nonfixed orbits and f counts fixed columns of degree five.
function* possibilities(n,orbit) {
  const scale = orbit ? 5 : 1, total = 5*n/scale
  const limit = orbit ? (n-1)/5 : n+1
  for (let s=0;s<=limit;++s)
    for (let u=0;s+3*u<=total;++u)
      for (let v=0;s+3*u+4*v<=total;++v)
        for (let w=0;s+3*u+4*v+5*w<=total;++w)
          for (let f=0;f<=(orbit ? total-s-3*u-4*v-5*w : 0);++f) {
            const t = (total-s-3*u-4*v-5*w-f)/2
            if (!Number.isInteger(t)) continue
            const D = scale*(2*t+6*u+12*v+20*w)+20*f
            const loss = scale*(6*u+24*v+60*w)+60*f
            if (D*D <= n*(n*(n-1)+loss)) yield {t,u,v,h:limit-s}
          }
}
for (let n=1;n<=21;++n) {
  for (const {t,u,v,h} of possibilities(n,false)) {
    if (t+u+v-h>caps[n]) continue
    const split = caps.slice(1,n).some((z,i)=>t-h<=z+caps[n-i-1])
    if (!split && (t-1>caps[n] || u>h)) continue
    assert.fail("surviving unrestricted tuple "+JSON.stringify({n,t,u,v,h}))
  }
}

// On m<=5 free row orbits one bipartition side has at most two orbits.
// Enumerate matching counts by column with zero padding to two rows.
function orbitCap(m) {
  let best = 0
  function visit(j,two,pairsA,pairsB,cross,e) {
    if (pairsA>10 || pairsB>10 || cross>25) return
    if (!j) { best=Math.max(best,e); return }
    for (let a=0;a<=2;++a) for (let b=0;b<=(two?2:0);++b)
      visit(j-1,two,pairsA+5*a*(a-1)/2,pairsB+5*b*(b-1)/2,cross+5*a*b,e+a+b)
  }
  for (let i=1;i<=m/2;++i) visit(m-i,i===2,0,0,0,0)
  return best
}
const orbits = Array.from({length:6},(_,m)=>orbitCap(m))
assert.deepEqual(orbits,[0,0,2,4,6,8])
for (let q=0;q<6;++q) {
  for (const {t,u,h} of possibilities(1+5*q,true)) {
    for (let m=0;m<=q;++m) {
      const lim = orbits[m]+orbits[q-m]+(m>0?1:0)
      if (t-h>lim) continue
      if (m===q && (t>lim || u>h)) continue
      if (m===0 && (t>lim+1 || u>h+1)) continue
      assert.fail("surviving normalized tuple "+JSON.stringify({q,m,t,u,h}))
    }
  }
}
console.log("excluded support 1..21 and normalized support 1,6,11,16,21,26")
