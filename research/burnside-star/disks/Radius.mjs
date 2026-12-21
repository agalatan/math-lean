// research/burnside-star/disks/Radius.mjs
// codex-2127. Paper argument and local replay outside Lean. See Radius.md.
import assert from 'node:assert/strict'
import { centralData } from '../lifts/ZeroPair.mjs'
const { overlaps, collect, fifth, table }=centralData
const mod=x=>(x%5+5)%5, inv=[0,1,3,2,4]
function remove(v,pivots){
 const r=Array.from(v)
 for(let i=0;i<r.length;i++)if(r[i]&&pivots.has(i)){
  const a=r[i],u=pivots.get(i)
  for(let j=i;j<r.length;j++)r[j]=mod(r[j]-a*u[j])
 }
 return r
}
function reduce(rows){
 const pivots=new Map()
 for(const v of rows){
  const r=remove(v,pivots),i=r.findIndex(Boolean)
  if(i>=0)pivots.set(i,r.map(x=>mod(x*inv[r[i]])))
 }
 return {rank:pivots.size,project:v=>remove(v,pivots)}
}
const image=v=>remove(v,overlaps).filter((_,i)=>!overlaps.has(i))
const pc=w=>image(collect(Array(5).fill(w).flat())[1])
const zero=v=>!v.some(Boolean)
const sub=(u,v)=>u.map((x,i)=>mod(x-v[i]))
const rank=rows=>reduce(rows).rank
assert.equal(overlaps.size,595-31)
assert.deepEqual(table[1][2],[3])
assert.deepEqual(table[1][3],[4])
assert.deepEqual(table[2][3],[5])
const omega=pc([3])
assert.deepEqual(omega,image(fifth('BAba')))
const diff=i=>sub(pc([3,i]),omega)
const tails=[6,7,8].map(diff)
assert.equal(rank([omega,...tails]),4)
for(let i=4;i<=34;i++){
 assert(zero(pc([i])))
 if(i>=9)assert(zero(diff(i)))
}
console.log('Zero-vector powers span four coordinates, with three possible deviations.')

// Cyclically reduced roots, up to rotation and inversion. Short powers of one
// generator need no column. Proper powers are harmless redundant columns.
const flip=x=>({a:'A',A:'a',b:'B',B:'b'})[x]
function canonical(w){
 let t=w
 for(let i=0;i<w.length;i++){
  const r=[...w].reverse().map(flip).join('')
  if(t>w)t=w
  if(t>r)t=r
  w=w.slice(1)+w[0]
 }
 return t
}
const columns=new Map()
function enumerate(w,n,x,y){
 if(n&&n%2===0&&(mod(x)||mod(y))){
  const u=canonical(w)
  if(!columns.has(u))columns.set(u,{v:image(fifth(u)),n})
 }
 if(n>=4&&w.length>=6)return
 for(const i of [1,-1,2,-2]){
  const a=n%2?'b':'a',b=i<0?flip(a):a
  const p=w+b.repeat(Math.abs(i))
  if(p.length<=6||n<4)enumerate(p,n+1,n%2?x:x+i,n%2?y+i:y)
 }
}
enumerate('',0,0,0)
const filter=test=>[...columns].filter(([w,c])=>test(w.length,c.n)).map(([,c])=>c.v)
function summary(rows){
 return [rows.length,rank(rows),rank([...rows,omega]),rank([...rows,...tails]),rank([...rows,...tails,omega])]
}
const table1=[2,3,4,5,6].map(m=>summary(filter(n=>n<=m)))
table1.push(summary(filter((n,l)=>l<=4)))
assert.deepEqual(table1,[[2,2,3,5,6],[6,6,7,9,10],[12,10,11,13,14],[28,20,21,23,24],[64,29,29,30,30],[72,27,28,29,29]])
console.log('Columns, rank, with omega, with tails, with both',table1)

const short=filter(n=>n<=5),long=filter(n=>n===6)
for(const extra of [[],tails]){
 const {project}=reduce([...short,...extra])
 const target=project(omega),dirs=new Map()
 let active=0
 for(const v of long){
  const r=project(v)
  if(zero(r))continue
  active++
  const scale=inv[r.find(Boolean)],t=r.map(x=>x*scale%5)
  dirs.set(t.join(''),t)
 }
 assert.equal(active,20)
 assert.equal(dirs.size,10)
 const arr=[...dirs.values()]
 function hit(start,k,a){
  if(!k)return zero(a)
  for(let i=start;i<=arr.length-k;i++)for(let f=1;f<=4;f++){
   if(hit(i+1,k-1,a.map((x,j)=>mod(x-f*arr[i][j]))))return true
  }
  return false
 }
 assert.deepEqual([0,1,2,3,4].map(i=>hit(0,i,target)),[false,false,false,false,true])
 console.log('Tail space included',!!extra.length,'minimum length-six support',4)
}

// The first 31 powers in ZeroPair form a basis modulo the generator powers.
const words='AB Ab AAB AAb ABB Abb AABB AAbb ABAb ABaB AABAB AABAb AABaB AABab AAbAB AAbAb ABAbb ABBaB ABBab ABaBB AABABB AABAbb AABBAb AABBaB AABBab AABabb AAbAbb ABABab ABaBab AABABaB AABABab'.split(' ')
const units=words.map((_,i)=>words.map((_,j)=>+(i===j)))
const powerBasis=words.map(w=>image(fifth(w)))
assert.equal(rank(powerBasis),31)
const decode=reduce(powerBasis.map((r,i)=>[...r,...units[i]]))
assert.equal(decode.rank,31)
function vector(v){
 const r=decode.project([...v,...Array(31).fill(0)])
 assert(zero(r.slice(0,31)))
 return r.slice(31).map(x=>mod(-x))
}
const label=w=>vector(image(fifth(w)))
const operators=[['b','a','B','A'],['A','b','a','B'],['ab','b','BA','B']].map(sub=>
 words.map(w=>label([...w].map(c=>sub['abAB'.indexOf(c)]).join(''))))
const apply=(v,m)=>v.map((_,j)=>mod(v.reduce((a,x,i)=>a+x*m[i][j],0)))
function stable(rows){
 const b=[label('ab')]
 for(const v of rows)if(rank([...b,v])>b.length)b.push(v)
 for(const r of b)for(const m of operators){
  const u=apply(r,m)
  if(rank([...b,u])>b.length)b.push(u)
 }
 return b
}
const spaces=[1,2,3,4,5,6].map(n=>stable(filter(m=>m<=n).map(vector)))
assert.deepEqual(spaces.map(b=>b.length),[8,8,8,14,27,31])
const small=reduce(spaces[4])
const charge=v=>small.project(vector(v))
assert(tails.every(v=>zero(charge(v))))
const goal=charge(omega)
assert(!zero(goal))
function orbit(seeds){
 const all=new Map()
 function add(r){if(!zero(r))all.set(r.join(''),r)}
 for(const v of seeds)for(let f=1;f<=4;f++)add(v.map(x=>mod(x*f)))
 for(const v of all.values())for(const m of operators)add(small.project(apply(v,m)))
 return all
}
const pool=orbit([...columns.values()].map(({v})=>charge(v)))
assert.equal(pool.size,120)
assert(!pool.has(goal.join('')))
assert.equal(orbit([charge(image(fifth('AAbabb')))]).size,120)
const partners=new Set()
for(const r of pool.values())if(pool.has(sub(goal,r).join(''))){
 const f=inv[r.find(Boolean)],d=r.map(x=>mod(f*x)).join('')
 assert(!partners.has(d))
 partners.add(d)
}
assert.equal(partners.size,30)
console.log('Nielsen spans',spaces.map(b=>b.length),'nonzero vectors',pool.size,'paired directions',partners.size)

const U=charge(pc([1,14])),V=charge(pc([1,8]))
assert.equal(rank([U,V]),2)
for(const [a,b] of [[2,3],[3,4],[4,6],[5,7],[7,9],[8,10]])assert.deepEqual(table[1][a],[b])
for(let i=0;i<5;i++)for(let j=0;j<5;j++){
 const x=[1,...Array(i).fill(5),...Array(j).fill(8)]
 const c=charge(pc(x))
 assert.deepEqual(c,U.map((u,h)=>mod(j*V[h]+i*(i-1+j)*(u-V[h]))))
 for(let a=11;a<=34;a++){
  const d=sub(charge(pc([...x,a])),c)
  if(a===14)assert.deepEqual(d,U)
  else assert(zero(d))
 }
}
console.log('All 625 horizontal tests verified.')

// Matrix coordinates on the four-dimensional quotient.
const ids=[24,25,29,30]
const M=[[1,4,1,4],[4,4,1,1],[3,0,2,0],[0,3,0,4]]
const matrix=r=>{
 assert(r.every((v,i)=>!v||ids.includes(i)))
 return apply(ids.map(i=>r[i]),M)
}
assert.equal(rank(M),4)
assert.deepEqual(matrix(goal),[0,1,4,0])
assert.deepEqual(matrix(U),[1,0,0,0])
assert.deepEqual(matrix(V),[1,1,0,0])
for(const v of units.map(small.project)){
 const [a,b,c,d]=matrix(v)
 const transforms=[[d,c,b,a],[a,-b,-c,d],[a,a+b,a+c,a+b+c+d]]
 operators.forEach((op,i)=>assert.deepEqual(matrix(small.project(apply(v,op))),transforms[i].map(mod)))
}
console.log('Nielsen congruence action and matrix coordinates verified.')

import { density } from './Walk.mjs'
const equalPairs=[
 ['AAbAB','BAbaaBAbaa'],
 ['AAbaB','AABAbAABAb'],
 ['ABaBB','BAbbaBAbba'],
 ['ABabb','bAbbabAbba'],
 ['AABABB','bABababABaba'],
 ['AAbAbb','BaBAbaBaBAba'],
 ['ABBaBB','ABaBABaB'],
 ['AABBAB','BAbabaBAbaba'],
 ['AAbbAb','ABaBabABaBab'],
 ['AABAAb','ABAbABAb'],
 ['BAbbaB','BAbaBAba'],
 ['ABAbbab','AABaBB'],
 ['ABBabAb','ABABabb'],
 ['AABaBAB','Babbaba'],
 ['AABaBAb','baBBaa'],
 ['AAbabAb','BBaBaba'],
 ['AAbabAB','Babbaa']
]
const equalDiffs=equalPairs.map(([u,v])=>{
 assert.deepEqual(density(u),density(v))
 return sub(image(fifth(u)),image(fifth(v)))
})
assert.equal(rank(equalDiffs),17)
console.log('17 independent differences of fifth powers with identical walk labels.')

// On elements of ker(F -> R), evaluate the central correction modulo W_5.
// The lifted generators have order five, so four copies give an inverse.
export function relationMatrix(w){
 const letters={a:[1],b:[2],A:[1,1,1,1],B:[2,2,2,2]}
 const [point,tail]=collect([...w].flatMap(c=>letters[c]))
 assert(zero(point))
 return matrix(charge(image(tail)))
}
