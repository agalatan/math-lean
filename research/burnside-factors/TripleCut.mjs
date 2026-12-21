// codex-8e3d, #443. Independent triple, two successive coset actions.
import assert from 'node:assert/strict'
import {relations,red,restore,N,C} from './TripleNorms.mjs'
import {letters,bracket,piv,close,reduce,first,reset,ranks,five,inv,line,comm,value}
  from './ShiftTensors.mjs'
import {a,h as u,inv as inverse,mul,pow,bracket as cm} from '../burnside-pentagon/collect.mjs'
import {v,subgroup} from './FifthCharacter.mjs'

const w=mul(inverse(a),v,a)
const row=five.map(i=>mul(pow(u,(5-i)%5),v,pow(u,i)))
const finiteJ=[v,row[1],mul(inverse(u),w)]
assert.equal(subgroup(finiteJ.slice(0,2)).length,6)
assert.equal(subgroup(finiteJ).length,24)
for(let i=2;i<5;i++) for(let j=i+1;j<5;j++) {
  assert.equal(subgroup([...finiteJ,cm(row[i],row[j])]).length===24,i===2 && j===4)
}


// Subgroups of the consecutive marking realizing both intermediate indices.
const cj=(x,y)=>mul(inverse(y),x,y)
const p=row[1], q=cj(v,w), r=mul(v,inverse(p))
const E=[v,p], H=[...E,q], U=[...E,cm(r,q),cm(cm(v,q),v)]
const fh=mul(u,v,v,u,v,inverse(u),inverse(u)), fm=cm(row[2],row[4])
assert.deepEqual(fm,mul(v,cj(inverse(r),inverse(row[3])),inverse(p)))
const finiteRep=(i,j)=>mul(pow(fh,i%5),pow(fm,j%5))
const finiteMoves=[v,p,fh,fm]
for(const [gens,full,dim] of [[H,false,16],[U,true,12]]) {
  const basis=subgroup(gens)
  assert.equal(basis.length,dim)
  const inside=x=>subgroup([...basis,x]).length===dim
  assert(!inside(fh))
  assert.equal(inside(fm),!full)
  for(const i of five) for(const j of full?five:[0]) {
    const next=[[i,j+3*i],[i,j+3*i],[i+1,j],[i,j+1]]
    for(const [z,g] of finiteMoves.entries()) {
      const [x,y]=next[z]
      assert(inside(mul(finiteRep(i,j),g,inverse(finiteRep(x,full?y:0)))))
    }
  }
}
console.log('Checked the same actions for H and U in the marked finite quotient')

// From here on a,b,c denote independent u,v,w in row notation.
const h='abbabAA',k='aBabaBBaa',m=comm('AAbaa','abA')
const J=['b','Ac','BAba'] // v, u^-1 w, [v,u]
const low=new Map(),seq=[],high=[]
function redLow(w) {
  while(true){
    const x=value(w),i=x.findIndex(Boolean)
    if(i<0||i>=40||!low.has(i))return w
    w=red((x[i]<=2?inv(low.get(i)).repeat(x[i]):low.get(i).repeat(5-x[i]))+w)
  }
}
function addJ(w) {
  w=redLow(w)
  const x=value(w),i=x.findIndex(Boolean)
  if(i<0)return
  if(i>=40) {
    high.push(w)
    return
  }
  const q=[0,1,3,2,4][x[i]],p=q<=2?w.repeat(q):inv(w).repeat(5-q)
  assert.equal(value(p)[i],1)
  low.set(i,p)
  seq.push(p)
}
J.forEach(addJ)
for(let i=0;i<seq.length;i++)for(let j=0;j<i;j++)addJ(comm(seq[i],seq[j]))
assert.equal(seq.length,8)

// Close the high space only under J, keeping the given normal space as input.
function collectJ(rows){
  restore(rows)
  const list=high.slice()
  let dim=0
  for(let i=0;i<list.length;i++){
    const w=list[i],t=value(w)
    if(!close(t,false))continue
    dim++
    if(t.findIndex(Boolean)>=1093)continue
    for(let s of J)list.push(comm(w,s))
  }
  return dim+seq.length
}
assert.equal(collectJ(N),24)
reset()
for(const x of C) for(const t of letters) close(bracket(x,t),false)
const second=piv.filter(Boolean)
assert.deepEqual(ranks(),[0,21,107,312])
assert.equal(N.length-second.length,40)
const contains=s=>first(value(redLow(red(s))))===-1
const rep=(i,j)=>h.repeat(i%5)+m.repeat(j%5)
for(const depth of [1,2]) {
  const full=depth===2
  assert.equal(collectJ(full?second:C),full?35:29)
  assert(!contains(h))
  assert.equal(contains(m),!full)
  for(const i of five) for(const j of full?five:[0]) {
    const moves=[['b',i,j+3*i],['Aba',i,j+3*i],[h,i+1,j],[m,i,j+1],[k,i+3,j+1+2*i]]
    for(const [g,x,y] of moves) {
      assert(contains(rep(i,j)+g+inv(rep(x,full?y:0))),JSON.stringify([depth,i,j,g]))
    }
  }
}
console.log('Orders of J at the three levels have base-five logarithms 24, 29, 35')
console.log('Checked the 5- and 25-point actions on all five generators')

// Columns of the normal closures, reduced modulo the second J lift.
const project=s=>reduce(value(s))
const blocks=relations.map(r=>[r,...[...'abc'].map(z=>comm(r,z))].map(project))
const targets=[h,k,m].map(x=>project(redLow(x)))
for(const q of five) assert(contains(line(q)))

// These 29 coordinate positions separate the span. Check that the columns
// alone give the claimed rank and that the three queries add no rank.
const slots=[]
for(const x of blocks.flat()) {
  const i=first(x)
  if(i>=0) {
    slots.push(i)
    assert(close(x,false))
  }
}
assert.equal(slots.length,29)
for(const x of targets) assert.equal(first(x),-1)
const cut=t=>slots.map(i=>t[i])
const marks=targets.map(cut)
const raw=blocks.map(list=>list.map(cut))
function insert(b,x){
  x=x.slice()
  for(let i=0;i<x.length;i++)if(x[i]){
    if(!b[i]){
      b[i]=x.map(t=>t*[0,1,3,2,4][x[i]]%5)
      return true
    }
    let g=5-x[i]
    for(let j=i;j<x.length;j++)x[j]=(x[j]+g*b[i][j])%5
  }return false
}

const stats=marks.map(()=>({count:0,min:16,best:0,common:32767}))
function search(mask,b,i,n) {
  if(i<15) {
    search(mask,b,i+1,n)
    const c=b.slice()
    for(const x of raw[i]) insert(c,x)
    search(mask+(1<<i),c,i+1,n+1)
    return
  }
  const hit=marks.map(z=>!insert(b.slice(),z))
  assert.equal(hit[0],hit[1])
  if(hit[0]) assert(hit[2])
  hit.forEach((yes,j)=>{
    if(!yes) return
    const s=stats[j]
    s.count++
    s.common&=mask
    if(n<s.min) {
      s.min=n
      s.best=0
    }
    if(n===s.min) s.best++
  })
}
search(0,[],0,0)
const common=[6,7,9].reduce((a,i)=>a+(1<<(i-1)),0)
const firstRow={count:1224,min:8,best:64,common}
assert.deepEqual(stats,[firstRow,firstRow,{count:20242,min:5,best:10,common:0}])
console.log('h, k, m support statistics',stats)
