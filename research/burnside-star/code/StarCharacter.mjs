// research/burnside-star/code/StarCharacter.mjs
// codex-2127, research only.
// Run with Node.js >= 20. No network or npm packages required.
// Finite computation only. Assumes the Havas-Wall-Wamsley table for R(2,5).
// Numeric rows from agalatan/math-lean, research/burnside-5/Burnside5/Core/HWWData.lean.
// The marked subgroup is the one in "Two star products in the same subgroup", main.tex.
// Capitals denote inverses. [x,y] = x^-1 y^-1 x y.
import assert from 'node:assert/strict'
import { mod,times,zero,mul,inv,bracket,product,v,closure } from './Hww.mjs'
const base=closure(v)
const V=base.map(row=>row.findIndex(Boolean))
assert.deepEqual(V,[2,5,8,10,14,17,20,22,26,28,31,34])
const toCode=g=>{
  let z=0
  for(let j=0;j<12;j++){
    let n=0
    while(g[V[j]]) {g=mul(inv(base[j]),g);n++;assert(n<5)}
    z+=n*5**j
  }
  assert.deepEqual(g,zero())
  return z
}
const comm=base.map((g,i)=>base.slice(0,i).map(h=>toCode(bracket(g,h))))
for(let j=0;j<12;j++) for(let i=0;i<j;i++){
  assert.equal(comm[j][i]%(5**(j+1)),0)
  if(i>=4)assert.equal(comm[j][i],0)
}
const generators=[...v,...v.map(inv)].map(toCode)
const H2=closure(base.flatMap(x=>v.map(y=>bracket(x,y))),v)
const H3=closure(H2.flatMap(x=>v.map(y=>bracket(x,y))),v)
assert.deepEqual([base.length,H2.length,H3.length],[12,8,5])
// Fast right multiplication. Split a normal form into a four-digit prefix
// and an abelian tail of eight digits. For g a letter, (p t)g=(p g)(g^-1 t g).
function append(x,i){
  x+=5**i
  if(Math.floor(x/5**i)%5===0)x-=5**(i+1)
  let j=i+1
  while(j<12 && (!(Math.floor(x/5**j)%5)||!comm[j][i]))j++
  let n=Math.floor(x/5**j)
  x%=5**j
  for(;n;j++,n=Math.floor(n/5))
    for(let k=n%5;k;k--)x=collect(append(x,j),comm[j][i])
  return x
}
function collect(x,y){
  for(let i=0;y;i++,y=Math.floor(y/5))
    for(let m=y%5;m;m--)x=append(x,i)
  return x
}
const add=new Uint32Array(625*625)
for(let i=0;i<625;i++)for(let j=0;j<625;j++)for(let k=0;k<4;k++)
  add[625*i+j]+=mod(Math.floor(i/5**k)%5+Math.floor(j/5**k)%5)*5**k
function plus(x,y){return add[625*(x%625)+y%625]+625*add[625*Math.floor(x/625)+Math.floor(y/625)]}
const tab=generators.map((letter,i)=>[0,1,2].map(k=>times(625,j=>{
  if(!k)return collect(j,letter)
  const value=collect(generators[(i+5)%10],collect(j*5**(4*k),letter))
  assert.equal(value%625,0)
  return value/625
})))
function step(x,i){
  const t=tab[i], l=t[0][x%625]
  x=Math.floor(x/625)
  return l%625+625*plus(Math.floor(l/625),plus(t[1][x%625],t[2][Math.floor(x/625)]))
}
const alphabet='abcdeABCDE'
const paths=['','a','aa','AA','A'].flatMap((prefix,i)=>
  [...'bcdBCD'].map(l=>[...prefix+l+['','A','AA','aa','a'][i]].map(c=>alphabet.indexOf(c))))
const lift=paths.map(path=>product(path.map(i=>[...v,...v.map(inv)][i])))
assert.equal(closure(lift.slice().filter((_,j)=>j%6<3)).length,11)
for(let j=0;j<30;j++)assert.equal(toCode(lift[j]),paths[j].reduce(step,0))
const flip=j => j%6<3 ? j+3 : j-3
const point=j=>3*Math.floor(j/6)+j%3
// Any closed word of length <=8 is a sum of the closed words on its edges
// formed by joining each endpoint to the origin by its BFS path. Each such
// loop has length <= the original length. We can omit reversed duplicates.
const relations=times(9,()=>[])
function insert(basis,m){
  m=m.slice()
  for(let j=0;j<m.length;j++) if(m[j]){
    const p=basis[j]
    if(!p){basis[j]=m.map(x=>mod(x*m[j]**3));return}
    const k=m[j]
    for(let l=j;l<m.length;l++)m[l]=mod(m[l]-k*p[l])
  }
}
const visited=new Map([[0,[]]])
let layer=[0]
const spheres=[1]
for(let depth=1;depth<=4;depth++){
  const next=[]
  for(const x of layer){
    const p=visited.get(x)
    for(let j=0;j<30;j++){
      const y=paths[j].reduce(step,x)
      const q=visited.get(y)
      if(!q){next.push(y);visited.set(y,p.concat(j));continue}
      const length=p.length+1+q.length
      if(length<2*depth-1)continue
      const m=Array(15).fill(0)
      for(const k of [...p,j,...q.map(flip)])m[point(k)]+=k%6<3?1:-1
      insert(relations[length],m.map(mod))
    }
  }
  layer=next
  spheres.push(next.length)
}
const rank=b=>b.filter(Boolean).length
const moment=(m,n)=>mod(m.reduce((s,c,i)=>s+c*[1,0,-1][i%3]*Math.floor(i/3)**n,0))
const starMoment=m=>mod(m.reduce((s,c,i)=>s+c*[0,1,-1][i%3]*Math.floor(i/3),0))
const basis=[],dims=[],flags=[]
for(let length=0;length<=8;length++){
  for(const r of relations[length])if(r)insert(basis,r)
  for(const r of basis)if(r){
    for(let col=0;col<3;col++)assert.equal(mod(r.reduce((s,x,i)=>s+(i%3===col?x:0),0)),0)
    if(length<=7)for(const n of [1,2])assert.equal(moment(r,n),0)
  }
  dims.push(15-rank(basis))
  flags.push(Number(basis.some(r=>starMoment(r)!==0)))
}
assert.deepEqual(spheres,[1,30,870,24660,659354])
assert.deepEqual(dims,[15,15,15,15,15,12,5,5,3])
assert.deepEqual(flags,[0,0,0,0,0,0,1,1,1])
// A direct second check of an obstruction using the 34 original HWW coordinates.
const witness='B4 d0 C1 c3 c0 D0 b0 C4'
const letters=witness.split(' ').map(([l,i])=>6*Number(i)+'bcdBCD'.indexOf(l))
assert.deepEqual(product(letters.map(j=>lift[j])),zero())
const counts=Array(15).fill(0)
for(const j of letters)counts[point(j)]+=j%6<3?1:-1
assert.equal(moment(counts,1),1)
console.log({spheres,dims,flags,witness,lambda:moment(counts,1),quadratic:moment(counts,2)})
console.log('All checks passed for the finite image. No assumption that its relations hold in B.')

// Independent six-coordinate calculation. Enumerate alternating forms on V,
// using (01,02,03,12,13,23) on e0,e1,e2,e3. Count projective, nonzero
// decomposable forms killing the relation subspace for each possible d.
// Each such point specifies a plane. Central choices yield 25 kernels per plane.
const r1=[1,1,1,1,1,1], Z=[2,1,2,1,1,2], delta3=[-1,0,1,3,1,-2]
const dot=(x,y)=>mod(x.reduce((s,n,i)=>s+n*y[i],0))
const heis=[1,0,-1,0,0,0]
assert.deepEqual([r1,Z,delta3].map(r=>dot(heis,r)),[0,0,3])
const planes=[0,0,0]
for(let j=1;j<5**6;j++){
  const t=times(6,i=>Math.floor(j/5**i)%5)
  if(t.find(Boolean)!==1)continue
  if(mod(t[0]*t[5]-t[1]*t[4]+t[2]*t[3]))continue
  if(dot(t,r1))continue
  planes[2]++
  if(dot(t,Z))continue
  planes[1]++
  if(!dot(t,delta3))planes[0]++
}
assert.deepEqual(planes,[6,31,156])
const kernels=planes.map(n=>n*5**4/5**2)
assert.deepEqual(kernels,[150,775,3900])
console.log('UT3 planes and kernels for d = 3, 4, 5 respectively:',planes,kernels)

// A second marking has value one on the first star in the Schreier alphabet.
const starForm=[0,1,-1,0,0,0]
assert.deepEqual([r1,Z].map(r=>dot(starForm,r)),[0,4])
const starWord='c1 D1 C1 B1 b0 d0'.split(' ').map(([l,i])=>6*Number(i)+'bcdBCD'.indexOf(l))
const starCounts=Array(15).fill(0)
for(const j of starWord)starCounts[point(j)]+=j%6<3?1:-1
assert.deepEqual(product(starWord.map(j=>lift[j])),zero())
assert.equal(starMoment(starCounts),1)
assert.equal(moment(starCounts,1),0)
assert.equal(starMoment(counts),3)

// Exterior square generated by the adjacent wedges modulo the pentagon relation.
const e=times(5,i=>times(4,j=>i===4?4:Number(i===j)))
const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
const wedge=(i,j)=>pairs.map(([s,t])=>mod(e[i][s]*e[j][t]-e[i][t]*e[j][s]))
const sum=rows=>times(6,i=>mod(rows.reduce((s,r)=>s+r[i],0)))
const z=times(5,i=>wedge(i,(i+1)%5))
const area=k=>sum(times(5,i=>times(5,j=>i<j?wedge(i*k%5,j*k%5):null)).flat().filter(Boolean))
const exterior=[]
for(const row of [...z,r1])insert(exterior,row)
assert.equal(rank(exterior),6)
assert.deepEqual(area(1),r1)
assert.deepEqual(area(2),sum([r1,Z]).map(c=>mod(c*3)))
assert.deepEqual(sum(z),Z)
assert.deepEqual(sum(z.slice(0,4).map((w,j)=>w.map(x=>x*[-1,3,-3,1][j]))),delta3.map(mod))
const ranks=[]
for(let d=3;d<=5;d++){
  const rel=[]
  for(const row of [r1,Z,delta3].slice(0,6-d))insert(rel,row.slice(0,3))
  ranks.push(3-rank(rel))
}
assert.deepEqual(ranks,[0,1,2])
console.log('Dimensions of the first differences modulo second differences:',ranks)
