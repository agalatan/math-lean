// Run node Lower.mjs /path/to/math-lean. No other local files are required.
import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
import {readFileSync} from 'node:fs'

assert.equal(process.argv.length,3,'pass the math-lean checkout root')
const source=pathToFileURL(resolve(process.argv[2],'research/burnside-pentagon/collect.mjs'))
const {size,one,basis,mul,pow,inv,first,extend}=await import(source)
assert.equal(size,34)
const rel=JSON.parse(readFileSync(new URL('hww.json',source),'utf8'))
const tail=Array.from({length:35},()=>Array(35).fill(one))
for(const [[j,i],list] of rel) {
  assert(0<i && i<j && j<=size && tail[j][i]===one)
  const t=one.slice()
  for (const ell of list) {
    assert(j<ell && ell<=size)
    t[ell]++
    assert(t[ell]<5)
    if(i>=6) assert(i<=10 && j<19 && ell>=19)
  }
  tail[j][i]=t
}
const g=Array.from({length:35},(_,i)=>i?basis(i):one)
const product=xs=>mul(one,...xs)
const comm=(a,b)=>mul(inv(a),inv(b),a,b)
const walk=(v,images)=>product(Array.from(v,(n,i)=>pow(images[i],n)))
const unit=v=>first(v)===-1
// Check all suffix actions without assuming that arbitrary elements have order five.
let triples=0
for(let i=size;i>=1;i--) {
  const phi=g.map((v,j)=>mul(v,tail[j][i]))
  for(let j=i+1;j<=size;j++) {
    assert(unit(pow(phi[j],5)))
    let v=g[j]
    for(let n=0;n<5;n++)v=walk(v,phi)
    assert.deepEqual(v,g[j])
    assert.deepEqual(mul(g[j],g[i]),mul(g[i],phi[j]))
    for(let k=j+1;k<=size;k++) {
      assert.deepEqual(mul(phi[k],phi[j]),mul(phi[j],phi[k],walk(tail[k][j],phi)))
      triples++
    }
  }
}
assert.equal(triples,5984)
console.log('suffix triples',triples)
const words=[
  'eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED',
  'abEDBeAcEdadEBCaBabCDBBCBDaccbddBAeBebcdeAc',
  'dBcdAAbEBdEcecbEDABcBeaBdEBEaEaDBCCaCbcecEaC',
  'dEcecdBcdAAbEbbeeBADbeBBDCbdEEBdecAAeebCEcbdAc']
const digits='abcde'
const eps=[2,1,1,2]
const lens=[41,43,44,46]
const mod=n=>((n%5)+5)%5
function spell(w,alphabet,images) {
  return product([...w].map(c=>{
    const i=alphabet.indexOf(c.toLowerCase())
    assert(i>=0)
    return c===alphabet[i]? images[i]:inv(images[i])
  }))
}
// Build actual strings first. The upper and lower alphabets start equal.
const tri=[0,1,2]
let lo=['xy','xyx','xyyx'], hi=lo
for(let r=0;r<2;r++) {
  const p=tri.map(i=>lo[i]+hi[(i+1)%3]+lo[(i+2)%3])
  const q=tri.map(i=>hi[(i+2)%3]+lo[(i+1)%3]+hi[i])
  lo=p
  hi=q
}
const rev=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
const ambient=[lo[1]+rev(lo[0]),lo[2]+rev(lo[0]),...hi.map(q=>lo[0]+q)]
const evalXY=w=>spell(w,'xy',[g[1],g[2]])
const marks=ambient.map(evalXY)
const value=w=>spell(w,digits,marks)
for(const [i,w] of words.entries()) {
  const expanded=[...w].map(c=>{
    const v=ambient[digits.indexOf(c.toLowerCase())]
    return c===c.toLowerCase()?v:rev(v)
  }).join('')
  const ex=[...digits].map(d=>mod([...w].reduce((z,c)=>z+(c===d)-(c===d.toUpperCase()),0)))
  assert.equal(w.length,lens[i])
  assert.deepEqual(ex,[2,1,2,2,1].map(n=>mod(n*eps[i])))
  assert.deepEqual(value(w),one)
  assert.deepEqual(evalXY(expanded),one)
  console.log('UVWZ'[i],w.length,ex.join(''), 'HWW identity')
}
// Full exponent test. At fixed head all coordinates of a fifth power
// are quadratic in the 29 tail digits. Include the repeated pairs.
const headImages=[]
const actTail=(w,phi)=>{
  const pieces=[]
  for(let i=6;i<=34;i++) for(let n=0;n<w[i];n++) pieces.push(phi[i])
  return product(pieces)
}
let tested=0
for(let h=0;h<3125;h++) {
  const t=one.slice()
  for(let k=1,n=h;k<=5;k++,n=Math.floor(n/5)) {
    t[k]=n%5
  }
  assert(unit(pow(t,5)))
  tested++
  // For a nonempty head t = u_i t' use (v^u_i)^t'.
  const phi=g.slice()
  if(h) {
    const i=first(t), prev=headImages[h-5**(i-1)]
    for(let j=6;j<=34;j++) phi[j]=actTail(mul(g[j],tail[j][i]),prev)
  }
  headImages.push(phi)
  const orbit=[]
  for(let i=6;i<=34;i++) {
    const a=orbit[i]=[g[i],phi[i]]
    for(let k=2;k<=4;k++) a.push(actTail(a[k-1],phi))
    assert(unit(mul(one,a[4],a[3],a[2],a[1],a[0])))
    tested++
    for(let j=6;j<=i;j++) {
      const b=orbit[j]
      assert(unit(mul(one,b[4],a[4],b[3],a[3],b[2],a[2],b[1],a[1],b[0],a[0])))
      tested++
    }
  }
}
assert.equal(tested,1453125)
console.log('exponent tests',tested)

// A triangular sequence, cancelling pivots by right multiplication.
// The optional operators close the generated subgroup under conjugation.
function subgroup(seed,operators=[]) {
  const rows=[]
  function reduce(w) {
    for(const v of rows) {
      const t=w[first(v)]
      if(t) w=mul(w,pow(v,5-t))
    }
    return w
  }
  const has=w=>unit(reduce(w))
  const pending=seed.slice()
  for(let i=0;i<pending.length;i++) {
    const w=reduce(pending[i])
    if(unit(w))continue
    const j=first(w)
    assert(j>0 && !rows.some(v=>first(v)===j))
    const b=pow(w,[0,1,3,2,4][w[j]])
    assert.equal(b[j],1)
    for(const v of [...rows,...operators])pending.push(comm(b,v))
    rows.push(b)
    rows.sort((u,v)=>first(u)-first(v))
    assert(rows.length<=34)
  }
  // These postconditions independently certify the upper bound.
  assert(seed.every(has))
  for(const [i,v] of rows.entries()) {
    assert(unit(pow(v,5)) && v[first(v)]===1)
    for(const u of rows.slice(0,i)) {
      const c=comm(v,u)
      assert(unit(c) || first(c)>first(v))
      assert(has(c))
    }
    for(const u of operators)assert(has(comm(v,u)))
  }
  return {rows,has,n:rows.length}
}
const seq=[subgroup(marks)]
for(let k=0;seq[k].n;k++) {
  const prev=seq[k]
  const nxt=subgroup(prev.rows.flatMap(v=>marks.map(u=>comm(v,u))),marks)
  assert(nxt.n<prev.n && nxt.rows.every(prev.has))
  for(const v of prev.rows)for(const u of seq[0].rows)assert(nxt.has(comm(v,u)))
  seq.push(nxt)
}
assert.deepEqual(seq.map(s=>s.n),[31,27,24,17,9,4,0])
console.log('log5 orders',seq.map(s=>s.n).join(' '))
const [G,G2,G3]=seq
const basis4=[marks[0],...marks.slice(2)]
const ix=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
const six=ix.map(([i,j])=>comm(basis4[i],basis4[j]))
const ref=[six[0],six[2],six[4]]
const lift=(vec,b)=>product(b.map((v,i)=>pow(v,vec[i])))
function* vectors(n) {
  if(!n){yield [];return}
  for(const v of vectors(n-1))for(let k=0;k<5;k++)yield [...v,k]
}
const zero=v=>v.every(n=>n===0)
const plus=(v,w,m=1)=>v.map((a,i)=>mod(a+m*w[i]))
const wedge=(v,w)=>ix.map(([i,j])=>mod(v[i]*w[j]-v[j]*w[i]))
const project=([ac,ad,ae,cd,ce,de])=>[mod(ac+ad+cd),mod(ae-de),mod(ce+de)]
const vec=[[1,0,0,0],[3,3,3,4],[0,1,0,0],[0,0,1,0],[0,0,0,1]]
const u4=[...vectors(4)]
const u3=[...vectors(3)]
function independent(b,vs,S) {
  for(const v of vs) assert.equal(S.has(lift(v,b)),zero(v))
}
independent(basis4,u4,G2)
independent(ref,u3,G3)
assert.equal(subgroup([...G2.rows,...basis4]).n,G.n)
assert.equal(subgroup([...G3.rows,...ref]).n,G2.n)
const same=(v,w,S)=>S.has(mul(v,inv(w)))
for(const [i,v] of marks.entries()) {
  assert(same(v,lift(vec[i],basis4),G2))
  for(const [j,w] of marks.entries())
    assert(same(comm(v,w),lift(project(wedge(vec[i],vec[j])),ref),G3))
}
for(const v of ref)for(const w of marks)assert(G3.has(comm(v,w)))
let collisions=0
for(const v of vectors(6)) {
  const w=lift(v,six)
  assert(same(w,lift(project(v),ref),G3))
  if(G3.has(w))collisions++
}
assert.equal(collisions,125)
console.log('bracket kernel',collisions,'of',5**6)
function rank(rows) {
  const bas=[]
  for(let v of rows) {
    for(const [j,b] of bas)if(v[j])v=plus(v,b,-v[j])
    const j=v.findIndex(n=>n!==0)
    if(j>=0)bas.push([j,v.map(n=>mod(n*[0,1,3,2,4][v[j]]))])
  }
  return bas.length
}
const triplesRanks={}
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++){
  const name=digits[i]+digits[j]+digits[k]
  const pairs=[[i,j],[i,k],[j,k]]
  const r=subgroup([...G3.rows,...pairs.map(([s,t])=>comm(marks[s],marks[t]))]).n-G3.n
  assert.equal(r,rank(pairs.map(([s,t])=>project(wedge(vec[s],vec[t])))))
  assert.equal(r,['acd','bce'].includes(name)?1:3)
  triplesRanks[name]=r
}
console.log('triple ranks',JSON.stringify(triplesRanks))
const complement=subgroup([...G3.rows,marks[0],marks[2],marks[4]])
assert.equal(complement.n-G3.n,6)
assert(!complement.has(value('aCd')))
assert(marks.every(m=>G3.has(comm(value('aCd'),m))))
const radial=[1,4,1,0]
const inRad=v=>zero(plus(v,radial,-v[0]))
assert(u4.filter(inRad).length===5)
let zeros=0
for(const v of u4) {
  const rows=vec.map(t=>project(wedge(v,t)))
  assert.equal(rank(rows),inRad(v)?0:2)
  const z=lift(v,basis4)
  for(const [i,m] of marks.entries())assert(same(comm(z,m),lift(rows[i],ref),G3))
  for(const t of u4) {
    const vanishes=zero(project(wedge(v,t)))
    assert.equal(vanishes,rank([radial,v,t])<3)
    if(vanishes)zeros++
  }
}
assert.equal(zeros,5*625+620*25)
console.log('radical',radial.join(''),'commuting vector pairs',zeros,'of',625**2)

// Seven central coordinates, with the b exponent first.
function area(path) {
  let v=[0,0,0,0], z=Array(6).fill(0)
  for(const w of path) {
    z=plus(z,wedge(v,w),3)
    v=plus(v,w)
  }
  return {v,z}
}
function tag(w) {
  let b=0
  const path=[]
  for(const c of w) {
    const j=digits.indexOf(c.toLowerCase()), sign=c===digits[j]?1:-1
    if(j===1)b+=sign
    path.push(vec[j].map(n=>mod(sign*n)))
  }
  const {v,z}=area(path)
  assert(zero(v))
  return [mod(b),...z]
}
const tags=words.map(tag)
assert.deepEqual(tags,[[2,4,0,2,4,0,3],[1,3,2,1,4,0,4],[1,2,4,0,3,1,3],[2,2,3,2,3,0,3]])
assert.equal(rank(tags),4)
const compress=([b,...z])=>plus(project(z),[4,2,4],-b)
const rels=tags.map(t=>plus(t,tags[1],-t[0]).slice(1))
assert.equal(rank(rels),3)
assert(tags.every(t=>zero(compress(t))))
const pivot='aabccdde'
assert.deepEqual(tag(pivot),[1,3,3,4,2,1,1])
assert.deepEqual(compress(tag(pivot)),[4,1,3])
assert(same(value(pivot),lift(compress(tag(pivot)),ref),G3))
console.log('tags',tags.map(t=>t.join('')).join(' '),'rank 4; zero-charge rank 3')
console.log('pivot',pivot,tag(pivot).join(''),compress(tag(pivot)).join(''))
// Independently recheck the 125-vertex relation ranks. Retain all
// edges, even the 124 tree edges, and gauge using a y-first tree.
const range=n=>Array.from({length:n},(_,i)=>i)
function point(u){return [Math.floor(u/25),Math.floor(u/5)%5,u%5]}
function step(u,c) {
  const [i,j,k]=point(u)
  return c==='x'?25*mod(i+1)+5*j+mod(k+j):
    25*i+5*mod(j+3*(i-2)**2)+mod(k+j+2*i**3+i)
}
function weight(e) {
  if(e%2===0)return [0,0,0,0]
  const [i,j,k]=point((e-1)/2)
  const d=i**4+2*i*j+(i+3)*k
  return [2+i+4*d,i+2*i**3+d,4+3*i+i**3+4*d,i+2*i**3].map(mod)
}
const pot=[[0,0,0,0]],queue=[0]
for(const u of queue)for(const c of 'yx') {
  const v=step(u,c)
  if(!pot[v]){
    pot[v]=plus(pot[u],weight(2*u+Number(c==='y')))
    queue.push(v)
  }
}
assert.equal(queue.length,125)
const weights=range(250).map(e=>{
  const u=Math.floor(e/2), v=step(u,e%2?'y':'x')
  return plus(plus(pot[u],weight(e)),pot[v],-1)
})
function edgeRow(start,w,j=-1) {
  const col=Array(250).fill(0),path=[]
  let u=start
  for(const c of w)for(let k=0;k<(c===c.toLowerCase()?1:4);k++) {
    const a=c.toLowerCase(), e=2*u+Number(a==='y')
    col[e]=mod(col[e]+1)
    path.push(weights[e])
    u=step(u,a)
  }
  assert.equal(u,start)
  const {v,z}=area(path)
  assert.deepEqual(v,j<0?[0,0,0,0]:vec[j])
  return [...col,...z,j===1?4:0]
}
const rows=[],growth=[]
for(const r of ['x','y','xy','xyy','xxy','xxxy','xyyy','xxyy','xxyxyyyy']) {
  for(let u=0;u<125;u++)rows.push(edgeRow(u,r.repeat(5)))
  growth.push(rank(rows))
}
rows.push(edgeRow(0,'yXYxx'.repeat(5)))
growth.push(rank(rows))
for(const i of [0,2,3,4,1])rows.push(edgeRow(0,ambient[i],i))
growth.push(rank(rows))
assert.deepEqual(growth,[25,49,74,97,113,119,121,122,124,125,130])
console.log('edge-area rank sequence',growth.join(' '))
assert.equal(rows.length,1131)
assert.equal(rank(rows.map(t=>t.slice(0,250))),126)
assert.equal(rank(rows),130)
const central=tags.map(([b,...z])=>[...Array(250).fill(0),...z,b])
assert.equal(rank([...rows,...central]),130)
console.log('edge rank 126; extended rank 130; all four tags in row span')

// Certify the action factors through this exact table. Permutations act on the right.
const id=range(125)
const compose=(...factors)=>factors.reduce((a,b)=>a.map(i=>b[i]),id)
const inverse=p=>{
  const q=Array(125)
  p.forEach((v,i)=>{q[v]=i})
  assert.deepEqual(compose(p,q),id)
  return q
}
const perms=extend(id.map(u=>step(u,'x')),id.map(u=>step(u,'y')),
  (v,w)=>compose(inverse(v),inverse(w),v,w))
const image=w=>compose(...w.reduce((acc,n,i)=>acc.concat(Array(n).fill(perms[i])),[]))
for(let j=1;j<=34;j++) {
  assert.deepEqual(compose(...Array(5).fill(perms[j])),id)
  for(let i=1;i<j;i++)
    assert.deepEqual(compose(perms[j],perms[i]),compose(perms[i],perms[j],image(tail[j][i])))
}
for(const v of G.rows)assert.equal(image(v)[0],0)
assert.equal(5**(34-G.n),queue.length)
console.log('HWW action checked; index',queue.length)
