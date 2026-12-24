// codex-2f29, #640. Signed radius 23. See ADIANREPAIR23.md.
import assert from 'node:assert/strict'
import {one, mul} from '../../../burnside-pentagon/collect.mjs'
import {letters, inverse, read, encode, block, radix, table, run, half, head, next,
        words, fits, flipSigns, orbit} from './adian-half.mjs'

const vertex=v=>v.slice(2).join('')
const origin=vertex(one)
const direct=w=>mul(one,...Array.from(w,c=>letters[c]))
const r=['xyXyxYXYxyXyxyXYxYXyxyX','xyXYxYXyxyXYxyXyxYXYxyX']
const s=['xYXYxyXyyxyXYxYXyxyXy','xYXyxyXYYxyXyxYXYxyXY']
const marks=[...r.map(w=>w.repeat(5).slice(0,31)),
             ...s.map(w=>w.repeat(5).slice(0,48))]
const potential=new Map()
for(const [i,m] of marks.entries())for(let j=0;j<4;j++) {
  const v=vertex(direct(flipSigns(m,j)))
  assert(!potential.has(v)&&v!==origin)
  potential.set(v,[2,-2,-2,2][i]*(j&2?-1:1))
}

// Check all possible turns, including the seam l=0. Reverse if l>n/2.
// At w^i U in <y>m, T^-1=(U m^-1 y^k)^(1/i) P for some k.
const hits=new Set()
function scan(m,expected) {
  const target=vertex(direct(m)), low=encode(read(m))%block
  const inv=inverse(m)
  const edge=table.M=new Uint32Array(radix)
  for(let n=0;n<radix;n++)edge[n]=run(n,inv)
  let queries=0,matches=0,turns=0
  const found=new Set()
  for(let h=1;h<words.length;h++) {
    const p=words[h]
    if(run(0,p)%block===low)assert.notEqual(vertex(read(p)),target)
    const n0=p.length
    const maxLength=n0===half ? 23 : n0
    for(let l=0;2*l<=maxLength;l++) {
      if(l && p[l-1].toLowerCase()===p[l].toLowerCase())continue
      const u=p.slice(0,l)
      for(let k=0;k<5;k++) {
        const a=u+'M'+'y'.repeat(k)
        let z=0
        for(let j=1;j<=4;j++) {
          z=run(z,a)
          const i=[0,1,3,2,4][j]
          queries++
          for(let b=head[run(z,p)];b;b=next[b]) {
            const t=words[b], n=n0+t.length
            if(n>23||l*2>n||(n0<half&&t.length)||!fits(p,t))continue
            const w=p+t
            if(w.at(l-1).toLowerCase()===w[l].toLowerCase())continue
            const path=i*n+l<=5*n/2 ? w.repeat(i)+u :
              inverse(w.slice(l)+w.repeat(4-i))
            const v=read(path)
            matches++
            assert.equal(encode(v)%block,low)
            if(vertex(v)===target) {
              hits.add(w)
              found.add(w)
              turns++
            }
          }
        }
      }
    }
  }
  assert.deepEqual([queries,matches,turns,found.size],[67340500,...expected])
  console.log({m,queries,matches,turns,roots:found.size})
}
const counts=[[563877,5,5],[570240,5,5],[2389547,4,4],[2414772,4,4]]
marks.forEach((m,j)=>scan(m,counts[j]))
assert.equal(hits.size,10)

const tests=new Set([...hits].flatMap(orbit))
assert.equal(tests.size,72)
for(const w of r.flatMap(orbit))assert(tests.has(w))
const pot=v=>potential.get(vertex(v))??0
// Retrace every x letter, not just the turns. On hitting an origin loop
// with nonzero displacement the additive rule no longer applies.
function trace(w) {
  let v=one, a=0
  const events=[]
  const z=w.repeat(5)
  for(let i=0;i<z.length;i++) {
    const c=z[i], u=mul(v,letters[c])
    if(c.toLowerCase()==='x') {
      const t=pot(v)-pot(u)
      if(t)events.push([i,'x',t])
      a+=t
    } else if(vertex(u)===vertex(v)) {
      if(vertex(v)===origin) {
        events.push([i,'base',a])
        if(a%5!==0)return {events,stopped:true}
      } else {
        const t=c==='y'?1:-1
        events.push([i,'remote',t])
        a+=t
      }
    }
    v=u
  }
  assert.deepEqual(v,one)
  return {events,stopped:false,closed:a%5===0}
}
const sums={remote:0,base:0,x:0}
for(const w of tests) {
  const {events,closed}=trace(w)
  assert(closed,w)
  for(const [,kind] of events)sums[kind]++
}
assert.deepEqual(sums,{remote:8,base:128,x:144})
for(let i=0;i<2;i++) {
  const sign=i===0?1:-1
  assert.deepEqual(trace(r[i]).events,
    [[31,'x',2*sign],[57,'remote',sign],[83,'x',2*sign]])
  assert.deepEqual(trace(s[i]).events,
    [[48,'x',-2*sign],[67,'x',2*sign],[104,'base',0]])
}
assert.deepEqual(trace('xyXyxYXyxyXYxYXYxyXYxYXy'),
  {events:[[31,'remote',1],[119,'base',1]],stopped:true})
console.log({roots:tests.size,vertices:potential.size,...sums})
