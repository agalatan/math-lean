// research/burnside-factors/FixedActor.mjs
// codex-2127 · #548. Importing the coset routine also replays CrossPartners.
import assert from 'node:assert/strict'
import {enumerate} from './CrossPartners.mjs'
import {a,h,mul,inv,pow,bracket,first} from '../burnside-pentagon/collect.mjs'

const I=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
const p=(w,i)=>(i<0?I(w):w).repeat(Math.abs(i))
const cj=(w,s)=>I(s)+w+s
const comm=(w,s)=>I(w)+cj(w,s)
const sub=(w,u,v)=>[...w].map(c=>({u,v,U:I(u),V:I(v)})[c]).join('')
const nonzero=[1,2,-2,-1]
function free(w) {
  let s=''
  for(const c of w)s=s.endsWith(I(c))?s.slice(0,-1):s+c
  return s
}

// At a replacement P c^3 -> P c^-2, save P c^5 P^-1 on the left.
// Verify the entire product in the free group, including the final suffix.
function reduce(w) {
  let s='',factors=''
  for(const c of w) {
    if(s.endsWith(I(c)))s=s.slice(0,-1)
    else if(s.endsWith(c+c)) {
      s=s.slice(0,-2)
      factors+=s+p(c,5)+I(s)
      s+=I(c+c)
    } else s+=c
  }
  assert.equal(free(factors+s),free(w))
  return s
}
const eq=(w,v)=>assert.equal(reduce(w+I(v)),'')
const Z='tttQttt', k='TTTqqq', d=I(k)+Z+Z
const swap=w=>[...w].map(c=>({t:'q',q:'t',T:'Q',Q:'T'})[c]).join('')
eq(k,cj(Z,'t')+cj(Z,'tt'))
eq(Z+k+cj(k,'tt'),'')
eq(swap(Z),cj(I(Z),k))
eq(swap(d),I(d))
eq(d,'qqtQtQTT')
eq(swap(comm('t','q')),I(comm('t','q')))
eq('TTTqTTT',I(Z))
eq(cj('uV','uuu'),I('uuvuu'))

// Four transports on formal letters u=s, v=t. For Ow=C, Ov=O, Cu=C,
// the following list consists of loops at O.
const rot=w=>sub(w,'v','U')
const paths=w=>[w,I(rot(w)),rot(rot(w)),I(rot(rot(rot(w))))].map(reduce)
const loops=w=>['v',cj('u',I(w)),...paths(w).slice(1).map(z=>z+I(w))]
const changes=[
  ['u','v',[]],
  ['uu','vvu',['uvuuvv','uVVuVV','uVVUUvv','uVVUvv']],
  ['uV','VV',['uvUUVV','uvvuvv','uvvUVV']],
  ['uV','vv',['uvvUUVV','uVUUvv']],
  ['uuv','vv',['uVuuVV']]
]
// In every change one of u,v is recovered by taking powers. Cancel
// it in the other image and take powers again.
const counts=changes.map(()=>0)
const exceptional=['uvUUvv','uVUUVV']
for(const j of nonzero)for(const l of nonzero)for(const m of nonzero) {
  const w='u'+p('v',j)+p('u',l)+p('v',m)
  if(exceptional.includes(w))continue
  const i=changes.findIndex(row=>row[2].includes(w))
  const [u,v]=changes[Math.max(0,i)]
  assert.equal(enumerate(loops(w).map(z=>reduce(sub(z,u,v)))),1)
  counts[Math.max(0,i)]++
}
assert.deepEqual(counts,[52,4,3,2,1])
console.log('Normalized four-run positions closed by each marking:',counts)

// Invert v in the first exceptional orbit to get the second orbit as a set.
const orbit=nonzero.map(j=>reduce(p('u',j)+p('v',-j)+p('u',-2*j)+p('v',-2*j)))
assert.deepEqual(paths(exceptional[0]).map(w=>sub(w,'u','V')).sort(),[...orbit].sort())
assert.deepEqual(paths(exceptional[1]).sort(),[...orbit].sort())
// v=a u^2. The substitution uses u^5 only after the exponents in
// each path have been reduced, since (a u^2)^5 need not reduce freely.
const row={a:'a',b:cj('a','u'),c:cj('a','uu')}
const expand=w=>[...w].map(c=>row[c]??I(row[c.toLowerCase()])).join('')
const spelled=['BAC','ACb','caB','bca']
for(const [i,w] of orbit.entries())eq(sub(w,'u','auu'),expand(spelled[i])+p('u',[-7,1,-1,7][i]))
const small=['Vu','uv','UV','vU']
assert.deepEqual(small.map(w=>sub(w,'AC','b')),spelled)
const shortLoops=small.slice(1).map(w=>reduce(sub(w+I(small[0]),'u','vu')))
assert.deepEqual(shortLoops,['uvvu','UUVUvu','vUvu'])
assert.equal(enumerate(shortLoops,['u','v','uV','uvv','uVUvv']),1)
console.log('Both remaining orbits closed. Normalized cases:',counts.reduce((x,y)=>x+y)+2)

// Independent and adjacent HWW evaluations. Slots are one-based.
const slots=(v,i)=>Array.from(v.slice(i,i+4)).join('')
const power=(a,n)=>pow(a,(n%5+5)%5)
const conj=(v,w)=>mul(inv(w),v,w)
const marks=(u,v,r)=>[1,2].flatMap(i=>{
  const P=mul(pow(u,i),power(v,-i)),Q=mul(power(v,-i),pow(u,i))
  return [power(mul(P,Q),r),power(mul(Q,P),r)]
})
function tests(u,v,r) {
  const [s,,t,q]=marks(u,v,r)
  const k=mul(pow(t,2),pow(q,3))
  const z=mul(pow(t,3),inv(q),pow(t,3))
  const d=mul(inv(k),pow(z,2))
  return [bracket(s,bracket(t,q)),bracket(s,d)]
}
for(const r of nonzero) {
  const independent=tests(a,h,r)
  const adjacent=tests(a,conj(a,h),r)
  for(const w of adjacent)assert.equal(first(w),-1)
  for(const w of independent)assert.equal(first(w),15)
  console.log('r',r,'layer seven',independent.map(w=>slots(w,15)),'adjacent targets trivial')
}
assert.equal(slots(tests(a,h,1)[0],15),'3401')
function fourth(x,y) {
  for(let i=0;i<4;i++)x=bracket(x,y)
  return x
}
const z=fourth(a,h),w=fourth(h,a)
assert.deepEqual([first(z),first(w),first(bracket(w,z))],[14,11,-1])
const pair=[bracket(a,z),bracket(h,w)]
assert.deepEqual(pair.map(first),[18,15])
assert.deepEqual(pair.map(v=>slots(v,15)),['0001','3400'])
const next=pair.flatMap(v=>[a,h].map(x=>bracket(v,x)))
assert(next.every(v=>first(v)>=19))
assert.deepEqual(next.map(v=>slots(v,19)),['0010','0001','3000','0320'])
console.log('Engel generators, layers seven and eight verified. [w,z] trivial in R.')
