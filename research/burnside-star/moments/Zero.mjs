// research/burnside-star/moments/Zero.mjs
// codex-2127 · #223. Exact checks for Z = 0. See Zero.md.
import assert from 'node:assert/strict'
const k = [0,1,2,3,4], inv = [0,1,3,2,4]
const mod = n => (n%5+5)%5
// Same entries as Target.mjs, grouped in the order of the Polar column.
const target = '004000440043004200410322000000003401001040003244010211'
assert.deepEqual(target.slice(0,24).match(/.{4}/g),['0040','0044','0043','0042','0041','0322'])
assert.deepEqual(target.slice(24,39).match(/.{3}/g),['000','000','003','401','001'])

// Height and weight multisets of three terms of total weight zero.
const shapes = new Map()
for (let i=0;i<20;i++) for (let j=i;j<20;j++) for (let l=j;l<20;l++) {
  const a = [i,j,l].map(x => [Math.floor(x/4),x%4+1])
  const m = [0,1,2,3].map(d => mod(a.reduce((z,[h,s]) => z+s*h**d,0)))
  if (m[0]) continue
  const key = m.slice(1).join('')
  if (!shapes.has(key)) shapes.set(key,[])
  shapes.get(key).push(a)
}
assert.equal(shapes.get('341').length,4)
for (const q of shapes.get('341')) assert(q.every(([h])=>h===1||h===2))

// The first 13 high moments for a single normalized term.
const goal = Array.from(target.slice(39,52),Number)
assert.deepEqual(goal,[0,4,0,0,0,3,2,4,4,0,1,0,2])
function contribute(out,t,h,s,u,v) {
  const x = +(t!==5), y = x?t:1
  const d = s*(x*v-y*u+3*h*h)
  const terms = [h*h*x,h*h*y,x*x*u,x*x*v,x*y*u,x*y*v,y*y*u,y*y*v,
                 h**3,h*x*u,h*x*v,h*y*u,h*y*v]
  for (let i=0;i<13;i++) out[i]=mod(out[i]+d*terms[i])
}

// For two prescribed distinct heights solve U and H. In a triple,
// the cubic vector at the remaining position has already been chosen.
function pair(out,t,[[h,s],[g,r]],U,V,F,G) {
  assert.notEqual(h,g)
  const a = mod(inv[s]*inv[mod(g-h)])
  const u = mod(a*(g*U-F)), v = mod(a*(g*V-G))
  contribute(out,t,h,s,u,v)
  contribute(out,t,g,r,mod(inv[r]*(U-s*u)),mod(inv[r]*(V-s*v)))
}

const cache = new Map()
function triples(delta,t,m2,m3,V,F,G) {
  const key = [t,m2,m3,V,F,G].join('')
  if (cache.has(key)) return cache.get(key)
  const ans = []
  for (const q of shapes.get('0'+m2+m3)??[]) {
    const [h,s] = q[2]
    for (const u of k) for (const v of k) {
      const row = new Uint8Array(13)
      contribute(row,t,h,s,u,v)
      pair(row,t,q,delta-1-s*u,V-s*v,F-s*h*u,G-s*h*v)
      ans.push(row)
    }
  }
  assert.equal(ans.length,50)
  cache.set(key,ans)
  return ans
}

const vertical = []
for (const h of k) for (const g of k) if (g>h) {
  const s = mod(3*inv[mod(h-g)])
  vertical.push([[[h,s],[g,5-s]],mod(s*(h*h-g*g)),mod(s*(h**3-g**3))])
}

assert.deepEqual(vertical.filter(([,a,b])=>a===4&&b===1),[[[[1,2],[2,3]],4,1]])

// Base-five packing of 13 entries is injective and below 2^31.
function sum(a,b) {
  let n=0
  for (let j=0;j<13;j++) n=5*n+(a[j]+b[j])%5
  return n
}

// When direction i is missing, delta = 1 and r = 0. Otherwise
// delta = 0 and the pair at i has common height r.
for (const delta of [1,0]) {
  let cases=0
  cache.clear()
  for (const i of k) for (const [q,Linf,m] of vertical) if (Linf!==4)
  for (const P of k) for (const A of k) for (const B of k)
  for (const r of delta ? [0] : k) {
    const Q=mod(m-1), L=mod(Linf-4)
    const inf = new Uint8Array(13)
    pair(inf,5,q,2+delta,mod(2+i*delta),A,mod(1+B-2*i))
    // At a finite pair J is parallel to p_i and M = rJ.
    const ref = [0,0,1,i,i,i*i,i*i,i**3,0,r,r*i,r*i,r*i*i]
    const proj = row => delta ? row : row.map((x,j)=>mod(x-row[2]*ref[j]))
    const target = proj(goal.map((x,j)=>mod(x-inf[j])))
    const [a,b,c,d]=k.filter(t=>t!==i).map(t =>
      triples(delta,t,mod((t-i)*L),mod((t-i)*(P+Q*t)),mod(i*delta-t),
              mod(A*(t-i)-r),mod((t-i)*(2*t+B)-i*r)).map(proj))
    const left = new Set()
    for (const x of a) for (const y of b) left.add(sum(x,y))
    for (const x of c) {
      const rest = target.map((z,j)=>z+10-x[j])
      for (const y of d) {
        let n=0
        for (let j=0;j<13;j++) n=5*n+(rest[j]-y[j])%5
        if (left.has(n)) assert.fail('Compatible cubic labels')
      }
    }
    cases++
  }
  assert.equal(cases,delta?5000:25000)
  console.log('Four finite triples, vertical pair and',delta?'missing slope':'finite pair',cases,'cases, no match.')
}

// Two heights on a four-term finite slope. Each has total weight zero.
// Solve a+b=i-t and ha+jb=H_y for the two contributions to U_y.
// For a single height require H_y=(i-t)h instead.
function contributions(t,i,c,r,split) {
  const d=i-t, H=(3*t+c)*d+r
  const list=[]
  for (const h of k) {
    if (!split) {
      if (!mod(h*d-H)) list.push([h*h*d,h**3*d])
      continue
    }
    for (const j of k) if (j>h) {
      const a=mod((j*d-H)*inv[j-h]), b=d-a
      list.push([h*h*a+j*j*b,h**3*a+j**3*b])
    }
  }
  return list
}
let cases=0
for (const i of k) for (const c of k) for (const r of k) {
  const other=k.filter(t=>t!==i)
  const slopes=r?k:other
  const patterns=r?[[i]]:other.flatMap(t=>other.filter(j=>j>t).map(j=>[t,j]))
  for (const split of patterns) {
    const choices=slopes.map(t=>contributions(t,i,c,r,split.includes(t)))
    function check(index,K,K1,T) {
      if (index===slopes.length) {
        ++cases
        // At infinity K=1,T=2.
        assert.notDeepEqual([K,K1+1,T+2].map(mod),[0,4,4])
        return
      }
      for (const [a,b] of choices[index]) check(index+1,K+a,K1+slopes[index]*a,T+b)
    }
    check(0,0,0,0)
  }
}
assert.equal(cases,16000)
console.log('Finite slopes with two heights,',cases,'scalar tests, no match.')
