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

export {letters, dir, inverse, read, base, remote, encode, block, radix, table,
        run, half, head, next, words, fits, flipSigns, orbit, flip}
