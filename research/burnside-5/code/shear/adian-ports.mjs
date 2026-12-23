// codex-8e3d, #640. Search for cuts at nonbase y-loops.
import assert from 'node:assert/strict'
import {a as y,h as x, first, bracket, one, pow, mul} from '../../../burnside-pentagon/collect.mjs'

import {readFileSync} from 'node:fs'
const rows=JSON.parse(readFileSync(new URL('../../../burnside-pentagon/hww.json',import.meta.url)))
// Cached ascending collection as in tools/FixedLift.mjs

// x = g2, y = g1. The tail on g11,...,g34 is abelian.
const blank = () => new Uint32Array(35)
const tab = Array.from({length:35}, () => Array(35).fill([]))
for (const [[j,i],w] of rows) {
  assert(j > i && j <= 34 && i >= 1 && i <= 10 && w.every(k => k > j && k <= 34))
  tab[j][i] = w
}

// Append gi. Cache the conjugate by gi of the part on g(i+1),...,g10.
// Each recursive call has strictly larger generator index.
const cache = Array.from({length:11}, (_,i) => i ? new Uint8Array(35*5**(10-i)) : null)
const work = Array.from({length:11}, blank)
function append(v,i) {
  if (i > 10) { v[i] = (v[i]+1)%5; return }
  let key = 0
  for (let j=i+1;j<=10;j++) key = key*5+v[j]
  const p = cache[i], idx = key*35, t = work[i]
  if (!p[idx]) {
    t.fill(0)
    for (let j=i+1;j<=10;j++) for (let r=0;r<v[j];r++) {
      append(t,j)
      for (const z of tab[j][i]) append(t,z)
    }
    t[0] = 1
    p.set(t,idx)
  }
  for (let j=11;j<=34;j++) t[j] = p[idx+j]
  for (let j=11;j<=34;j++) if (v[j]) {
    t[j] += v[j]
    for (const z of tab[j][i]) t[z] += v[j]
  }
  v[i] = (v[i]+1)%5
  for (let j=i+1;j<=10;j++) v[j] = p[idx+j]
  for (let j=11;j<=34;j++) v[j] = t[j]%5
}


function vertex(i) {
  const v=blank()
  for(let h=0;h<i;h++)
    for(let k=path[h]%5;k>0;k--) append(v,path[h]<5?2:1)
  return v
}
const example='XyxYXYxyXyxyXYxYXyxyXYxy'
const m=example.repeat(5), letters={x,y,X:pow(x,4),Y:pow(y,4)}
const prefix=[one]
for (const t of m) prefix.push(mul(prefix.at(-1),letters[t]))
assert.deepEqual(prefix.at(-1),one)
const same=(v,w)=>v.every((s,k)=>k<2||s===w[k])
const remote=v=>!same(v,one)&&first(bracket(v,y))<0
const positions=pred=>Array.from(m).flatMap((t,i)=>pred(prefix[i],t)?[i]:[])
const pivot=58
const special=Array.from({length:5},(_,i)=>mul(prefix[pivot],pow(x,i)))
assert.deepEqual(positions((v,t)=>t.toLowerCase()==='y'&&remote(v)),[31])
assert.deepEqual(positions((v,t)=>t.toLowerCase()==='y'&&same(v,one)),[119])
assert.deepEqual(positions((v,t)=>t.toLowerCase()==='x'&&special.some(u=>same(u,v))),[pivot])
assert.equal(m[31]+m[pivot],'yx')
const watch=[]
for (const u of [x,pow(x,4)]) for(const v of [y,pow(y,4)]) {
  const flipped={x:u,y:v,X:pow(u,4),Y:pow(v,4)}
  const a=mul(one,...Array.from(m.slice(0,pivot),t=>flipped[t]))
  for(let i=0;i<5;i++) watch.push(mul(a,pow(x,i)))
}
const count=5**7
const next=Array.from({length:10},()=>new Uint32Array(count))
const factor=t=>t<5?x:y
const onT=Array.from({length:10},(_,i)=>pow(factor(i),i%5))
function pack(v) {
  let n=0
  for(let i=8;i>=2;i--) n=n*5+v[i]
  return n
}
const wanted=new Uint8Array(count*25)
for(const v of watch) wanted[pack(v)+count*(v[9]+5*v[10])]=1
for(let n=0;n<count;n++) {
  const v=one.slice()
  for(let i=2,m=n;i<=8;i++,m=Math.floor(m/5)) v[i]=m%5
  for(const t of [1,6]) {
    const a=mul(v,onT[t])
    next[t][n]=pack(a)+count*(a[9]+5*a[10])
  }
}
function step(n,t) {
  const p=next[t][n%count]
  const j=Math.floor(n/count), k=Math.floor(p/count)
  return p%count+count*((j%5+k%5)%5+5*((Math.floor(j/5)+Math.floor(k/5))%5))
}
for(let n=0;n<count;n++) for(const t of [1,6]) {
  let k=n
  for(let r=1;r<5;r++) k=next[t+r-1][n]=step(k,t)
  assert.equal(step(k,t),n)
}

const max=Number(process.argv[2]||18)
assert(Number.isInteger(max) && max>=2 && max<=18)
const word=new Uint8Array(max), path=new Uint8Array(5*max)
const price=[0,1,2,2,1,0,1,2,2,1]
const show=v=>Array.from(v,t=>['','x','xx','XX','X','','y','yy','YY','Y'][t]).join('')
const lengths=Array(max+1).fill(0)
let checked=0, watched=0, dangerous=0, hits=0
function test(n,len) {
  lengths[len]++
  let j=0
  for(let h=0;h<5;h++) for(let i=0;i<n;i++) {
    const t=word[i]
    if(j && ((path[j-1]<5)===(t<5))) {
      const r=(path[--j]+t)%5
      if(r) path[j++]=(t<5?0:5)+r
    } else path[j++]=t
  }
  let m=0
  for(let i=0;i<j;i++) m+=price[path[i]]
  let a=0, cost=0
  for(let i=0;i<j;i++) {
    const t=path[i]
    if(a===0 && t>5 && cost>=21 && m-cost-price[t]>=21) {
      checked++
      const v=vertex(i)
      if(v.some((s,k)=>s && k>1) && first(bracket(v,y))<0) {
        if(++dangerous<=8) console.log('danger',len,show(word.subarray(0,n)),show(path.subarray(0,i)),i,cost,m,Array.from(v).join(''))
      }
    }
    if(t<5 && wanted[a]) {
      watched++
      const v=vertex(i)
      if(watch.some(u=>same(u,v)) && ++hits<=3) console.log('hit',len,show(word.subarray(0,n)),i)
    }
    a=step(a,t)
    cost+=price[t]
  }
  assert.equal(a,0)
}
function visit(n,len) {
  if(n>1)test(n,len)
  const base=n%2?5:0
  for(let t=1;t<=(n<2?2:4);t++) {
    const l=len+price[t]
    if(l>max)continue
    word[n]=base+t
    visit(n+1,l)
  }
}
// Check agreement with the direct collector on the example prefixes fitting the buffer.
for(let j=0;j<max*5;j++) path[j]=({x:1,X:4,y:6,Y:9})[m[j]]
for(let j=0;j<=max*5;j++) assert.deepEqual(Array.from(vertex(j)),Array.from(prefix[j]))
visit(0,0)
assert.equal(hits+dangerous,0)
if(max===18) {
  assert.equal(lengths.reduce((a,b)=>a+b),22364756)
  assert.equal(checked,5499)
  assert.equal(watched,11078)
}
console.log({lengths,checked,dangerous,watched,hits})
