// codex-8e3d, #441. The two restrictions of the wreath product marking.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {a,h as b,first,inv,mul,one} from '../burnside-pentagon/collect.mjs'

const k=[0,1,2,3,4], zero=k.map(()=>0), unit=[1,0,0,0,0]
const id=[one,0,zero]
function product([x,e,f],[y,g,h]) {
  return [mul(x,y),(e+g)%5,f.map((c,i)=>(c+h[(i+5-e)%5])%5)]
}
const times=(...xs)=>xs.reduce(product,id)
const inverse=([x,e,f])=>[inv(x),(5-e)%5,f.map((_,j)=>(5-f[(j+e)%5])%5)]
const power=(x,n)=>times(...Array(n).fill(x))
const conjugate=(x,y)=>times(inverse(y),x,y)
const comm=(x,y)=>times(inverse(x),conjugate(x,y))

// Sift on the R coordinates only. Every vanishing R remainder
// in the generating, power and commutator checks must vanish in W.
function graph(gens,size) {
  const pivots=new Map(),table=[]
  function sift(x) {
    for(;;) {
      const i=first(x[0])
      if(!pivots.has(i)) return x
      x=times(power(pivots.get(i),5-x[0][i]),x)
    }
  }
  function add(y) {
    const x=sift(y), i=first(x[0])
    if(i<0) {
      assert.deepEqual(x,id)
      return
    }
    const p=power(x,[0,1,3,2,4][x[0][i]])
    assert.equal(p[0][i],1)
    pivots.set(i,p)
    table.push(p)
  }
  for(const x of gens) add(x)
  for(let i=0;i<table.length;i++) {
    add(power(table[i],5))
    for(let j=0;j<i;j++) add(comm(table[i],table[j]))
  }
  assert.equal(table.length,size)
  return y=>{
    const s=sift(y)
    assert.deepEqual(s[0],one)
    return s
  }
}

const src=readFileSync(new URL('./Coset125.py',import.meta.url),'utf8')
const words=JSON.parse('['+src.match(/^GENERATORS = \((.*)\)$/m)[1]+']')
assert.deepEqual(words,['v','Uvu','uvvuvUU','uVuvuVVuu'])
for(const t of k) {
  const shift=[a,(5-t)%5,unit],u=[b,1,zero]
  const v=conjugate(u,shift),w=conjugate(v,shift)
  const A=graph([u,v],14)
  const J=graph([v,conjugate(v,u),times(inverse(u),w)],24)
  const letters={u,v,U:inverse(u),V:inverse(v)}
  for(const [i,s] of words.entries()) {
    const x=times(...[...s].map(c=>letters[c]))
    assert.deepEqual(A(x),id)
    assert.deepEqual(J(x),[one,0,k.map(()=>[0,0,1,3][i])])
  }
}

// For given two rotations it suffices to check a basis of the two lamps.
const source=readFileSync(new URL('./FifthCharacter.cpp',import.meta.url),'utf8')
const control=source.match(/const string control = "([aAbB]+)"/)[1]
for(const e of k) for(const f of k) for(let j=0;j<10;j++) {
  const left=[one,e,k.map(i=>Number(i===j))]
  const right=[one,f,k.map(i=>Number(i+5===j))]
  const letters={a:left,b:right,A:inverse(left),B:inverse(right)}
  assert.deepEqual(times(...[...control].map(c=>letters[c])),id)
}
console.log('Both graphs and all four discrepancies checked at five slopes')
console.log('J1 checked on 250 tests of the two lamp vectors')
