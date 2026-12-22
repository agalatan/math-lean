// codex-8e3d · #505. Exact half-word search for [y,y^w]=1.
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {a as y,h as x,mul,inv,bracket,first} from '../burnside-pentagon/collect.mjs'

const table=JSON.parse(readFileSync(new URL('../burnside-pentagon/hww.json',import.meta.url)))
const rel=(j,i)=>table.find(([[a,b]])=>a===j && b===i)?.[1]??[]
for (const [[j,i],tail] of table) {
  assert(i<j && tail.every(k=>k>j))
  assert(i<=10)
  if (i>=6 && j>=11) assert(tail.every(k=>k>=27))
}
assert.deepEqual(Array.from({length:8},(_,i)=>rel(i+3,1)[0]),[4,6,7,11,9,10,11,13])
for (let i=6;i<=34;i++) {
  assert.equal(rel(i,1).filter(k=>k===26).length,i===6?2:0)
  if(i>=11) assert(rel(i,1).every(k=>k>13))
}

const I = w => [...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(w) {
  let a=''
  for (const c of w) {
    if (a.endsWith(I(c))) a=a.slice(0,-1)
    else if (a.endsWith(c+c)) a=a.slice(0,-2)+I(c+c)
    else a+=c
  }
  return a
}
function canonical(w) {
  w=reduce(w).replace(/^[yY]+|[yY]+$/g,'')
  return w<I(w)?w:I(w)
}

function ordinary(word) {
  const exp=[...word].reduce((n,c)=>n+(c==='y')-(c==='Y'),0)
  let w=reduce(word+'y'.repeat((25-exp)%5))
  next: while (w.length) {
    for(let i=0;i<w.length;i++) {
      const t=w.slice(i)+w.slice(0,i)
      const r=reduce(t)
      if(r.length<w.length) {
        w=r
        continue next
      }
      for(let j=2;2*j<t.length;j++) {
        const n=Math.floor(5*j/2)+1
        if(n>t.length) break
        const power=t.slice(0,j).repeat(5)
        if(t.startsWith(power.slice(0,n))) {
          w=reduce(I(power.slice(n))+t.slice(n))
          assert(w.length<t.length)
          continue next
        }
      }
    }
    assert.fail('Failed to reduce '+word+' at '+w)
  }
}

const letter={x,y,X:inv(x),Y:inv(y)}
const encode=v=>String.fromCharCode(...v)
function key(v) {
  const tail=v.slice()
  tail.fill(0,0,11)
  const p=v.slice()
  p.fill(0,11)
  const result=mul(tail,p)
  for(let i=11;i<=34;i++) result[i]=(result[i]+5-tail[i])%5
  return encode(result)
}
const buckets=new Map()
const same=new Set(), different=new Set()
function visit(w,v) {
  const k=key(v), full=encode(v)
  if(!buckets.has(k)) buckets.set(k,[])
  const list=buckets.get(k)
  for(const [u,value] of list) {
    if(u.length+w.length>21) continue
    const a=canonical(w+I(u))
    if(a) (value===full?same:different).add(a)
  }
  list.push([w,full])
}
let front=[['',y]], halves=0
for(let n=0;n<=11;n++) {
  const next=[]
  for(const [w,v] of front) {
    visit(w,v)
    halves++
    if(n===11) continue
    for(const c of w?'xyXY':'xX') {
      if(w.endsWith(I(c))||w.endsWith(c+c)) continue
      next.push([w+c,mul(letter[I(c)],v,letter[c])])
    }
  }
  front=next
  if(n>=10) {
    const row=[halves,buckets.size,same.size,different.size]
    console.log(n,row)
    assert.deepEqual(row,n===10?[28821,24691,706,0]:[78741,65389,1068,12])
  }
}
for(const w of same) ordinary(w)
const expected=new Set()
function a(i,r,X) {
  const b=I(X)+'y'+X
  const p=b.repeat(i)
  return reduce(I(p)+(r===1?'y':'Y')+p)
}
for(const X of ['x','X']) for(const r of [1,-1]) {
  const f=i=>a(i,r,X)
  expected.add(canonical(f(1)+f(3)+f(2)+f(4)))
  for(const s of [1,-1]) {
    const u=f(2),v=a(3,s,X)
    expected.add(canonical(u+v+I(u)+I(v)))
  }
}
assert.deepEqual(different,expected)
for(const w of different) {
  assert.equal(w.length,21)
  const d=mul(...[...w].map(c=>letter[c]))
  assert.notEqual(first(bracket(y,d)),-1)
  assert.equal(first(bracket(y,mul(inv(d),y,d))),-1)
}
console.log('All equal vectors reduced in the ordinary group. Twelve exceptions verified.')
