// codex-8e3d · #535. FourTransverse.md. All arithmetic modulo five.
import assert from 'node:assert/strict'
import {a,h as b,basis,extend,apply,bracket,first,mul,pow}
  from '../burnside-pentagon/collect.mjs'
import {subgroup,derived} from './FifthCharacter.mjs'

const I=[0,1,2,3,4], mod=x=>((x%5)+5)%5
const scale=(v,q)=>v.map(x=>mod(q*x))
const add=(...vs)=>vs[0].map((_,i)=>mod(vs.reduce((s,v)=>s+v[i],0)))
const det=([x,y],[z,w])=>mod(x*w-y*z)
const spans=vs=>vs.some(v=>vs.some(w=>det(v,w)))
const dot=(v,w)=>mod(v.reduce((s,x,i)=>s+x*w[i],0))
const shift=(v,i)=>v.slice(i).concat(v.slice(0,i))
const words=n=>Array.from({length:5**n},(_,k)=>
  Array.from({length:n},(_,i)=>Math.floor(k/5**i)%5))
function insert(bank,row) {
  for(let i=0;i<row.length;i++) if(row[i]) {
    if(bank.has(i)) row=add(row,scale(bank.get(i),-row[i]))
    else {
      bank.set(i,scale(row,[0,1,3,2,4][row[i]]))
      return
    }
  }
}
function rank(rows) {
  const b=new Map()
  for(const v of rows)insert(b,v)
  return b.size
}

// Layer bases and brackets from the HWW group.
const lo=[0,1,3,4,6,9,11,15,19,23]
let term=subgroup([a,b])
for(const i of lo.slice(1)) {
  assert.deepEqual(term.map(first).sort((j,k)=>j-k),
    Array.from({length:35-i},(_,j)=>i+j))
  term=derived(term,[a,b])
}
function graded(i,j) {
  const g=bracket(basis(i),basis(j))
  const k=[i,j].reduce((s,t)=>s+lo.filter(v=>v<=t).length-1,0)
  assert(first(g)===-1||first(g)>=lo[k])
  return Array.from(g.slice(lo[k],lo[k+1]))
}
for(const [i,j] of [[4,5],[6,8]])
  assert.equal(rank(I.slice(0,j-i+1).map(d=>graded(3,i+d))),j-i+1)
assert.equal(rank([graded(4,5)]),1)
const P=[[1,2,0,0],[0,0,4,2]], Q=[[3,2,0,0],[0,0,3,2]]
assert.equal(rank([...P,...Q]),4)
assert.equal(rank([...Q,graded(3,9),graded(3,10)]),2)
for(const i of [4,5]) for(const j of [6,7,8])
  assert.equal(rank([...P,graded(i,j)]),2)

// GL2 generators. Singular maps factor through a line on layer one.
for(const [x,y] of [[b,a],[mul(a,b),b],[pow(a,2),b]]) {
  const A=Array.from(x.slice(1,3)), B=Array.from(y.slice(1,3))
  const images=extend(x,y)
  for(const plane of [P,Q])for(const i of [0,1]) {
    const z=mul(...plane[i].map((n,j)=>pow(basis(15+j),n)))
    const [c,d]=[A,B][i]
    assert.deepEqual(Array.from(apply(images,z).slice(15,19)),
      scale(add(scale(plane[0],c),scale(plane[1],d)),det(A,B)**3))
  }
}

// Linear constraint from two sparse assignments.
const linear=words(4).map(w=>[...w,mod(-w.reduce((s,x)=>s+x,0))])
const pass=linear.filter(w=>[0,1].every(e=>!spans([1,2,3].map(i=>[
  mod(w[mod(-i)]+e*w[mod(4-i)]),mod(w[mod(1-i)]+e*w[mod(2-i)])]))))
assert.deepEqual(pass,I.map(x=>Array(5).fill(x)))
console.log('Layer and action checks passed. Constant linear survivors:',pass.length)

// A test that kills every quadratic norm.
const lines=[[0,1],...I.map(x=>[1,x])]
function differences(v,[r,s]) {
  const L=v.map((a,i)=>{
    const b=v[(i+1)%5]
    return scale(add(scale(a,r),scale(b,s)),det(a,b)**3)
  })
  return L.map((a,i)=>add(L[(i+1)%5],scale(a,-1)))
}
const test=[[1,0],[0,1],[0,2],[2,3],[2,4]]
assert.deepEqual(add(...test),[0,0])
for(const l of lines)assert(spans(differences(test,l)))
for(const j of I)
  assert.equal(mod(I.reduce((s,i)=>s+det(test[i],test[(i+j)%5]),0)),0)
for(const w of words(5)) {
  const b=I.map(i=>add(...shift(test,i).map((v,j)=>scale(v,w[j]))))
  let area=0
  for(const i of I)for(const j of I)if(i<j)area+=det(b[i],b[j])
  assert.equal(mod(area),0)
}
console.log('Quadratic norm vanishes for all 3125 coefficient vectors.')

// A weight-eight input. Check fixed-vector ranks in the layer-seven bracket.
const third=[4,5], fourth=[6,7,8]
for(const [block,other,minimum] of [[third,fourth,2],[fourth,third,1]]) {
  for(const w of words(block.length)) if(w.some(x=>x!==0)) {
    const rows=other.map(t=>add(...block.map((k,r)=>scale(graded(k,t),w[r]))))
    assert(rank(rows)>=minimum)
  }
}
assert.equal(rank([graded(6,7),graded(6,8),graded(7,8)]),3)
const tail=mul(basis(19),pow(basis(20),3),pow(basis(21),3),pow(basis(22),2))
const marks=test.map(([x,y])=>mul(pow(a,x),pow(b,y)))
const values=marks.map((x,i)=>Array.from(apply(extend(x,marks[(i+1)%5]),tail).slice(19,23)))
assert.deepEqual(values.map(w=>w.join('')),['1332','0000','1210','0212','3143'])
assert.equal(rank(values.map((x,i)=>add(values[(i+1)%5],scale(x,-1)))),4)
console.log('Layer eight: four independent differences for 1332.')

// Rotations of the same cubic on each assignment.
function matrices(v,D) {
  const M=I.map(i=>{
    const h=shift(v,i), cols=[]
    for(let j=0;j<4;j++)for(let k=j+1;k<4;k++)for(let l=0;l<4;l++)
      cols.push(scale(h[l],det(h[j],h[k])))
    return [0,1].map(a=>cols.map(w=>w[a]))
  })
  const N=[0,1].map(a=>add(...M.map(g=>g[a])))
  // In the zero-sum case the same linear map sends every D_i to f_i.
  for(const i of I)for(const j of I)if(det(D[i],D[j])) {
    const zero=[]
    for(const k of I)for(const a of [0,1])
      zero.push(add(scale(M[i][a],det(D[j],D[k])),scale(M[j][a],det(D[k],D[i])),
                    scale(M[k][a],det(D[i],D[j]))))
    return {M,N,zero}
  }
  assert.fail('Expected rank two')
}
function check(line) {
  const allM=new Map(), allN=new Map(), tests=[]
  for(const [a,b,c,d] of words(4)) {
    const v=[[1,0],[0,1],[a,b],[c,d],[mod(-1-a-c),mod(-1-b-d)]]
    const D=differences(v,line)
    if(!spans(D)) continue
    const t=matrices(v,D)
    tests.push(t)
    for(const m of t.M)for(const row of m)insert(allM,row)
    for(const row of t.N)insert(allN,row)
  }
  assert.equal(allM.size,20)
  assert.equal(allN.size,4)
  for(const seed of words(4)) {
    const eq=new Map(), x=Array(24).fill(0)
    // Pivot columns give representatives for all stacked norm outputs.
    let j=0
    for(const k of allN.keys())x[k]=seed[j++]
    for(const {M,N,zero} of tests) {
      const n=N.map(row=>dot(x,row))
      N.forEach((v,a)=>insert(eq,v.concat(n[a])))
      if(n.some(t=>t!==0)) {
        for(const [a,b] of M)insert(eq,add(scale(a,n[1]),scale(b,-n[0])).concat(0))
      } else {
        for(const row of zero)insert(eq,row.concat(0))
      }
      if(eq.has(24))break
    }
    if(seed.some(t=>t!==0))assert(eq.has(24))
    else {
      assert(!eq.has(24))
      assert.equal(eq.size,20)
      for(const row of allM.values())insert(eq,row.concat(0))
      assert.equal(eq.size,20)
    }
  }
  return tests.length
}
const counts=lines.map(check)
assert.deepEqual(counts,[622,622,602,605,605,592])
console.log('Rank-two tests by direction',counts,'ranks 20/4, no nonzero solution')
