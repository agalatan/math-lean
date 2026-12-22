// research/burnside-factors/SharpCuts.mjs
// codex-2127 · #603
import assert from 'node:assert/strict'
import {a,h as b,mul,inv,first,one} from '../burnside-pentagon/collect.mjs'

const flip=x=>x==='a'?'b':'a'
const reverse=w=>[...w].reverse().join('')
const inverse=w=>[...reverse(w)].map(x=>x===x.toLowerCase()?x.toUpperCase():x.toLowerCase()).join('')
function reduce(w){
  const r=[]
  for(const x of w)if(r.at(-1)===inverse(x))r.pop()
  else r.push(x)
  return r.join('')
}
function pair(k){
  let x='a',y='b'
  for(let i=0;i<k;i++) [x,y]=[x+y,y+x]
  return [x,y]
}
let l=a,r=b
for(let i=0;i<5;i++) [l,r]=[mul(l,r),mul(r,l)]
assert.equal(first(mul(l,inv(r))),-1)
const letters={a,b,A:inv(a),B:inv(b)}
const evaluate=w=>[...w].reduce((g,x)=>mul(g,letters[x]),one)
const [T]=pair(5)
assert.equal(T.slice(0,16),'abbabaabbaababba')
assert.equal(T[5],'a')
for(const i of [5,7]){
  const end=flip(T.at(-1))+T.slice(0,i)
  const width=i===5?2:8
  const c0=T.slice(i+2,i+2+width)
  assert.notEqual(c0,reverse(end).slice(0,width))
  console.log('cut',i,c0,reverse(end).slice(0,width))
}

function neighbors(w,p){
  const n=w.length,ww=w+w,hits=[]
  assert.equal(4*p+2,2*n)
  for(let q=1;q<=p;q++){
    const m=Math.min(n,Math.ceil(5*q/2))
    for(let i=0;i<n;i++)
      if(ww.slice(i,i+m-q)===ww.slice(i+q,i+m))hits.push([q,i])
  }
  assert.deepEqual(hits,[[p,0]])
}
function distinct(w,v){
  for(const x of 'abAB')for(const y of 'abAB'){
    if(x.toLowerCase()===y.toLowerCase())continue
    const f={a:x,b:y,A:inverse(x),B:inverse(y)}
    const z=[...w].map(t=>f[t]).join('')
    assert(!(z+z).includes(v) && !(z+z).includes(inverse(v)))
  }
}
for(const k of [5,7]){
  const [X,Y]=pair(k),P=X+Y+Y+X+Y,L=P.length
  assert.equal(P,pair(k+3)[0].slice(0,L))
  assert.equal(first(evaluate(P)),-1)
  assert.equal(reduce(inverse(X+Y)+P+inverse(X+Y)),Y)
  for(const i of [5,7]){
    const x=T[i],h=P.slice(0,i),c=P.slice(i+2)+h,C=inverse(c)
    assert.equal(x+x+c+x+x,pair(k+3)[0].slice(i,L+i+2))
    assert.equal(reduce(inverse(h)+P+h),x+x+c)
    const s=x+c+x+C,t=x+C+x+c,w=s+s+x,v=t+t+x
    assert.equal(w.length,4*L-3)
    assert.equal(s.repeat(5),w+c+v+C)
    assert.equal(t.repeat(5),v+C+w+c)
    distinct(w,v)
    for(const z of [w,v]){
      assert.equal(first(evaluate(z)),-1)
      assert.equal(reduce(z+z),z+z)
      neighbors(z,s.length)
    }
    console.log({k,i,root:s.length,cap:w.length})
  }
}
