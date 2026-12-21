// research/burnside-star/rank/Check27.mjs
// codex-2127 · research only, task #195
// Run from research/burnside-star, following the instructions in Character27.md.
// Paired collection adapted from code/circuits/Cost.mjs.
import assert from 'node:assert/strict'
import {pathToFileURL} from 'node:url'
const load=rel=>import(pathToFileURL(process.cwd()+'/'+rel).href)
const {central,collect,fifth}=await load('code/circuits/Jet.mjs')
const h=await load('code/Hww.mjs')
const {v}=h
const zeros=n=>Array(n).fill(0)
const mod=n=>(n%5+5)%5
const C=i=>i*(i-1)/2
const plus=(x,y,k=1)=>x.map((a,i)=>mod(a+k*y[i]))
// Coordinates 1, s, t, s^2, st, t^2, s^3, s^2 t. Multiplication by s.
const shift=([a,b,c,d,e,f,g,h])=>[0,a,0,b,c,0,mod(d-f),e]
const action=(i,m)=>{
  const u=shift(m),v=shift(u),w=shift(v)
  return plus(plus(plus(m,u,i),v,C(i)),w,i*(i-1)*(i-2)/6)
}
const times=([i,...a],[j,...b])=>[mod(i+j),...plus(a,action(i,b))]
const prod=xs=>xs.reduce(times,zeros(9))
const m=Array.from({length:5},(_,i)=>[1,i,0,C(i),0,0,i*(i-1)*(i-2)/6,0,i===4?-1:0].map(mod))
const star=j=>prod(m.map((_,i)=>m[i*j%5]))
assert.deepEqual(star(1),zeros(9))
assert.deepEqual(star(4),zeros(9))
assert.deepEqual(star(2),zeros(7).concat(1,3))
assert.deepEqual(star(3),zeros(7).concat(4,3))
assert.deepEqual(prod(m.map(x=>times(x,x))),zeros(7).concat(3,1))
// Projection onto the group of order 625 keeps the coefficients of t, st, s^2 t.
for(const [i,z] of m.entries()){
  assert.deepEqual([z[0],z[3],z[5],z[8]],[1,mod(C(i)),0,i===4?4:0])
}
// Compute the actual index-five subgroup and its derived group in G.
const r=v.map(x=>h.mul(x,h.inv(v[0])))
const gen=r.flatMap(x=>v.map((_,j)=>h.ad(h.power(v[0],j),x)))
const A=h.closure(gen)
const Ap=h.closure(A.flatMap(x=>A.map(y=>h.bracket(x,y))),A)
assert.equal(A.length,11)
assert.equal(Ap.length,5)
for(const j of [1,2,3,4])assert.deepEqual(h.product(v.map((_,i)=>v[(j*i)%5])),h.zero())
console.log('Finite index-five subgroup and derived ranks',A.length,Ap.length)
console.log('Star coordinates',star(2).slice(7),star(3).slice(7))
// Pair lifts with the marks. Reduce in order of increasing HWW pivot.
const line=g=>g.flatMap((e,i)=>Array(e).fill(i))
const one=[zeros(35),zeros(31),zeros(9)]
function mul([x,a,p],[y,b,q]){
  const [g,t]=collect(line(x).concat(line(y)))
  return [[...g],plus(plus(a,b),central(t)),times(p,q)]
}
const power=(a,n)=>Array(n).fill(a).reduce(mul,one)
const inverse=a=>{
  const [g,z,p]=power(a,5)
  assert.deepEqual([g,p],[one[0],one[2]])
  const [u,w,q]=power(a,4)
  return [u,plus(w,z,-1),q]
}
const bracket=(x,y)=>mul(inverse(mul(y,x)),mul(x,y))
const basis=[]
const reduce=a=>{
  let z=a
  for(let i=1;i<=34;i++)if(z[0][i]){
    if(!basis[i])return [z,i]
    for(let j=0;z[0][i];j++){assert(j<5);z=mul(z,basis[i])}
  }
  return [z,0]
}
function extend(z){
  const [r,i]=reduce(z)
  if(i)basis[i]=r
}
const marks=v.slice(0,4).map((g,i)=>[g,zeros(31),m[i]])
marks.forEach(extend)
for(;;){
  const old=basis.filter(Boolean)
  for(const x of old)for(const y of old)extend(bracket(x,y))
  if(old.length===basis.filter(Boolean).length)break
}
const B=basis.filter(Boolean)
assert.equal(B.length,12)
const rows=[]
function check(a){
  const [[g,c,p],j]=reduce(a)
  assert.equal(j,0)
  assert.deepEqual(g,one[0])
  assert.deepEqual(p.slice(0,7),zeros(7))
  let x=c.concat(p.slice(7))
  for(let i=0;i<31;i++)if(x[i]){
    if(!rows[i]){rows[i]=x.map(t=>t*[0,1,3,2,4][x[i]]%5);return}
    x=plus(x,rows[i],-x[i])
  }
  assert.deepEqual(x.slice(31),zeros(2))
}
marks.forEach(check)
for(const x of B){
  check(power(x,5))
  for(const y of B)check(bracket(x,y))
}
console.log('Pivots over G and over E', B.length,rows.filter(Boolean).length)
assert.equal(rows.filter(Boolean).length,9)
const expected=['0000000100004000000000000000000','0000000300202004000000000000000']
const target=central(fifth('ABaB'))
let t=target
for(let i=0;i<31;i++)if(t[i]){
  assert(rows[i])
  t=plus(t,rows[i],-t[i])
}
assert.deepEqual(t,zeros(31))
for(const j of [31,32]){
  const lambda=zeros(31)
  for(let i=30;i>=0;i--)if(rows[i]){
    lambda[i]=mod(rows[i][j]-lambda.reduce((s,t,k)=>s+t*rows[i][k],0))
  }
  const value=x=>mod(lambda.reduce((s,t,i)=>s+t*x[i],0))
  for(const row of rows.filter(Boolean))assert.equal(value(row),row[j])
  assert.equal(lambda.join(''),expected[j-31])
  assert.equal(value(target),1)
  console.log('lambda',lambda.join(''),'on ABaB',value(target))
}
// Evaluate the relevant relators on the chosen lifts and check independence.
for(const j of [2,3]){
  const five=marks.concat([inverse(marks.reduce(mul,one))])
  const z=v.map((_,i)=>five[(i*j)%5]).reduce(mul,one)
  assert.deepEqual(z[0],one[0])
  assert.deepEqual(z[2],star(j))
  check(z)
}
assert.equal(rows.filter(Boolean).length,9)
console.log('Verified both central coordinates.')

// Shortest signed marked word in Q on the target line.
const invQ=x=>prod([x,x,x,x])
const moves=m.concat(m.map(invQ))
const signed=[...'abcdeABCDE']
const str='bdacBDAebda'
const word=[...str].map(c=>signed.indexOf(c))
assert.deepEqual(prod(word.map(i=>moves[i])),zeros(7).concat(3,3))
assert.deepEqual(h.product(word.map(i=>i<5?v[i]:h.inv(v[i-5]))),h.zero())
const expr=(j,k)=>m.map((_,i)=>(i*j+k)%5)
const reduced=[]
for(const x of [...expr(2,1),...expr(3,2).reverse().map(i=>i+5),...expr(2,2)]){
  if(reduced.length&&(reduced.at(-1)+5)%10===x)reduced.pop()
  else reduced.push(x)
}
assert.deepEqual(reduced,word)
const key=x=>x.reduce((acc,j)=>acc*5+j,0)
let front=[zeros(9)]
const ball=new Map([[0,front[0]]])
const spheres=[1]
for(let n=1;n<=5;n++){
  const next=[]
  for(const x of front)for(const y of moves){
    const z=times(x,y),k=key(z)
    if(!ball.has(k)){ball.set(k,z);next.push(z)}
  }
  front=next
  spheres.push(next.length)
}
assert.deepEqual(spheres,[1,10,90,720,5170,32474])
for(const x of ball.values())for(let j=1;j<=4;j++)
  assert(!ball.has(key(times(x,zeros(7).concat(j,j)))))
console.log('Verified minimum length 11 on the target line, spheres',spheres)

// Rank for prescriptions on all based roots through radius 16.
function span(vectors){
  const piv=[]
  for(let row of vectors){
    for(let i=0;i<31;i++)if(row[i]){
      if(!piv[i]){piv[i]=row.map(x=>x*[0,1,3,2,4][row[i]]%5);break}
      row=plus(row,piv[i],-row[i])
    }
  }
  return piv.filter(Boolean).length
}
const {active,dictionaries}=await load('code/circuits/Jet.mjs')
const short=dictionaries[1].concat(active)
assert(short.every(w=>w.length<=7))
assert.equal(span(short.map(w=>central(fifth(w)))),31)
const powers=[]
function projective(x,i,seen){
  if(i===4){
    if(seen){
      const [g,a]=power(x,5)
      assert.deepEqual(g,one[0])
      powers.push(a)
    }
    return
  }
  projective(x,i+1,seen)
  for(let j=1;j<=(seen?4:1);j++){
    x=mul(x,marks[i])
    projective(x,i+1,true)
  }
}
projective(one,0,false)
assert.equal(powers.length,156)
assert.equal(span(powers),2)
const {normal}=await load('code/circuits/Reverse.mjs')
const small=['abABAba',normal('abABAbaABaBabAAbba')]
assert.deepEqual(small.map(q=>q.length),[7,12])
const constraints=small.map(q=>central(fifth(q)))
assert.equal(span(constraints),2)
assert.equal(span(powers.concat(constraints)),2)
assert.deepEqual(constraints[0],power(marks[0],5)[1])
assert.deepEqual(constraints[1],power(mul(marks[0],marks[1]),5)[1])
const five=marks.concat([inverse(marks.reduce(mul,one))])
const [g,reversed,p]=five.reverse().reduce(mul,one)
assert.deepEqual(g,one[0])
assert.deepEqual(p,one[2])
assert.equal(span(constraints.concat([reversed])),3)
console.log('Short corrections 31, fifth-power rank 2, with reverse 3.')

// Restrictions to the sixteen root types of StarCircuits §9.
const family16='AB Ab AAB AAb ABB Abb AABB AAbb ABAb AAbAB AAbaB AABBAB AAbbAB ABab ABaBB ABabb'
  .split(' ').map(w=>central(fifth(w)))
const U16=rows.filter(Boolean).map(r=>r.slice(0,31))
assert.equal(span(U16.concat(family16.slice(0,13))),22)
assert.equal(span(U16.concat(family16.slice(13))),9)
assert.deepEqual(family16.slice(13).map(c=>expected.map(l=>
  mod(c.reduce((s,x,i)=>s+x*Number(l[i]),0)))),[[0,3],[3,4],[0,2]])
console.log('Verified the 13 independent images modulo U and the final three pairs.')

// codex-8e3d · #207. Reuse the paired collection for the central test.
export {plus,mod,mul,inverse,power,bracket,one,five,span,U16,constraints,reversed}
