// codex-2f29, #640. Signed length. HWW g1=y, g2=x.
import assert from 'node:assert/strict'
import {a as y,h as x, first, bracket, one, pow, mul} from '../../../burnside-pentagon/collect.mjs'
import {blank, append} from './adian-collect.mjs'

const flip={x:'X',X:'x',y:'Y',Y:'y'}
const inverse=w=>Array.from(w,c=>flip[c]).reverse().join('')
const letters={x, y, X:pow(x,4), Y:pow(y,4)}
const dir={x:1, X:4, y:6, Y:9}
const read=(w,v=blank())=>{
  for (const c of w)
    for (let k=dir[c]%5;k>0;--k) append(v,dir[c]<5?2:1)
  return v
}
const base=v=>v.every((z,j)=>j<2 || !z)
const remote=v=>!base(v) && first(bracket(v,y))<0

// The low quotient keeps the first ten positions, including the first.
// Right multiplication ignores the initial y-coordinate except for addition.
// Positions 9 and 10 add centrally. Tabulate the four signed generators.
const radix=5**7, block=25*radix, size=5*block
function encode(v) {
  let n=v[1]
  for(let j=10;j>=2;--j) n=n*5+v[j]
  return n
}
const table={}
for(const c of 'xXyY') {
  const edge=table[c]=new Uint32Array(radix)
  for(let n=0;n<radix;n++) {
    const v=blank()
    for(let i=2,m=n;i<=8;i++,m=Math.floor(m/5)) v[i]=m%5
    edge[n]=encode(read(c,v))
  }
}
function step(n,c) {
  const e=table[c][n%radix]
  const j=Math.floor(n/radix), k=Math.floor(e/radix)
  return e%radix+radix*((j%5+k%5)%5+5*((Math.floor(j/5)%5+Math.floor(k/5)%5)%5)
      +25*((Math.floor(j/25)+Math.floor(k/25))%5))
}
function run(n,w) {
  for(let i=0;i<w.length;i++) n=step(n,w[i])
  return n
}

function allowed(s,c) {
  const z=s.at(-1)
  return !z || z.toLowerCase()!==c.toLowerCase() || (z===c && s.at(-2)!==c)
}
function fits(p,t) {
  if(!t.length)return true
  return allowed(p,t[0]) && !(t[0]===p.at(-1) && t[1]===t[0])
}
// Include the empty word. Keep every spelling, including collisions.
const half=12
const head=new Uint32Array(size), next=[0], words=['']
function visit(s,n) {
  const j=words.length
  words.push(inverse(s))
  next.push(head[n])
  head[n]=j
  if(n%block===0) assert(!remote(read(s)))
  if(s.length===half)return
  for(const c of 'xXyY')if(allowed(s,c)) visit(s+c,step(n,c))
}
visit('',0)
assert.equal(words.length-1,430249)
function flipSigns(w,k) {
  return Array.from(w,c=>k&(c.toLowerCase()==='x'?1:2)?flip[c]:c).join('')
}
function orbit(w) {
  return Array.from({length:8},(_,k)=>flipSigns(k<4?w:inverse(w),k%4))
}

// Write w=P T, with P the first min(half,|w|) letters. By inverting
// the whole power if necessary, inspect only y-letters within P.
// In R/Tail, w^i U = y^-k implies T^-1=(U y^k)^(1/i) P.
// i=0 was ruled out when generating the half dictionary.
const raw=new Set()
let queries=0,matches=0
function split(p) {
  // Restore both sign changes in orbit().
  if(/^[xX]*Y|^[yY]*X/.test(p))return
  for(let l=0;l<p.length;l++) {
    if(p[l].toLowerCase()!=='y') continue
    const u=p.slice(0,l)
    for(let k=0;k<5;k++) {
      let a=0
      for(let j=1;j<=4;j++) {
        a=run(run(a,u),'y'.repeat(k))
        const i=[0,1,3,2,4][j]
        const key=run(a,p)
        queries++
        for(let b=head[key];b;b=next[b]) {
          const t=words[b]
          if((p.length<half&&t.length)||!fits(p,t))continue
          const n=p.length+t.length
          // Both sides must reach a remote loop, by VerticalPair section 4.
          if(i*n+l<21 || (5-i)*n-l-1<21)continue
          const w=p+t
          const v=read(w.repeat(i)+u)
          matches++
          assert.equal(encode(v),((5-k)%5)*block)
          if(remote(v))raw.add(w)
        }
      }
    }
  }
}
for(let j=1;j<words.length;j++)split(words[j])

const reps=['xyXyxYXYxyXyxyXYxYXyxyX','xyXYxYXyxyXYxyXyxYXYxyX']
const short=new Set(reps.flatMap(orbit))
assert.equal(short.size,8)
const exception='XyxYXYxyXyxyXYxYXyxyXYxy'
function reduced(w) {
  const b=[]
  for(const c of w) {
    const s=c.toLowerCase(),a=dir[c]%5
    let j=a
    if(b.length && b.at(-1)[0]===s) j=(b.pop()[1]+a)%5
    if(j)b.push([s,j])
  }
  return b.map(([s,j])=>j<=2?s.repeat(j):flip[s].repeat(5-j)).join('')
}
function cuts(w) {
  const a=[]
  let v=one
  for(let i=0;i<w.length;i++) {
    if(w[i].toLowerCase()==='y' && first(bracket(v,y))<0) a.push([i,w[i],base(v)?'base':'remote'])
    v=mul(v,letters[w[i]])
  }
  assert.deepEqual(v,one)
  return a
}

assert.equal(queries,12286540)
assert.equal(matches,740477)
assert.equal(raw.size,14)
const all=new Set([...raw].flatMap(orbit))
assert.equal(all.size,104)
assert(all.has(exception))
assert.deepEqual(new Set([...all].filter(w=>w.length<=23)),short)
for(const w of all) {
  const z=reduced(w.repeat(5))
  assert.equal(encode(read(w)),run(0,w))
  const remoteSteps=cuts(z).filter(a=>a[2]==='remote')
  assert.equal(remoteSteps.length,1)
  if(short.has(w)) {
    assert.equal(z.length,107)
    assert.equal(remoteSteps[0][0],53)
  }
}

console.log({halves:words.length-1,queries,matches,normalized:raw.size,
             length23:short.size,length24:all.size-short.size})
