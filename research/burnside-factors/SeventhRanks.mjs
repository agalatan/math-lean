// research/burnside-factors/SeventhRanks.mjs
import assert from 'node:assert/strict'
import {a,h as b,basis,inv,pow,mul,bracket as comm,first,one} from '../burnside-pentagon/collect.mjs'
const cj=(x,y)=>mul(inv(y),x,y)
const range=n=>Array.from({length:n},(_,i)=>i),F=range(5)
const block=(w,i)=>[...w.slice(i,i+4)]
const v7=w=>block(w,15)
const v8=w=>block(w,19)
const add=(x,y,n=1)=>x.map((v,i)=>(v+n*y[i])%5)
const weights=(blocks,x)=>blocks.reduce((v,row,i)=>add(v,row,x[i]),[0,0,0,0])
function pivots(rows) {
  const b=[]
  for(let row of rows) {
    for(let i=0;i<row.length;i++) if(row[i]) {
      if(!b[i]) {
        const d=[0,1,3,2,4][row[i]]
        b[i]=row.map(x=>d*x%5)
        break
      }
      row=add(row,b[i],5-row[i])
    }
  }
  return b
}
const rank=rows=>pivots(rows).filter(Boolean).length
const vec=i=>range(4).map(j=>+(i===j))
const W=[[4,4,0,0],[0,0,3,1]],Fword=[[2,4,0,0],[0,0,2,1]]
const planes=[...F.map(j=>W.map((r,i)=>add(r,Fword[i],j))),Fword]
const brackets=[a,b].map(x=>range(4).map(i=>v8(comm(basis(15+i),x))))
const br=V=>V.flatMap(v=>brackets.map(B=>weights(B,v)))

// Exact row derivation. Capital letters denote inverses.
const inverse=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
const free=w=>[...w].reduce((r,c)=>r.endsWith(inverse(c))?r.slice(0,-1):r+c,'')
const sh=(w,n)=>[...w].map(c=>String.fromCharCode((c===c.toLowerCase()?97:65)+(c.toLowerCase().charCodeAt(0)-97+n+50)%5)).join('')

const eq=(a,b)=>assert.equal(free(a),free(b))
const rot=(w,k)=>w.slice(k)+w.slice(0,k)
const bracket=(u,v)=>inverse(u)+inverse(v)+u+v
const norm=(start,step)=>F.map(i=>sh(start,i*step)).join('')
const word='aeeDDeCE'
const D=sh(rot(inverse(word),5),1)
assert.equal(D,'AABadAee')
const x=rot(sh(D,1),1)
assert.equal(x,'BCbeBaaB')
const R=free(inverse(norm('B',1))+x)
const S=free(inverse(norm('C',2))+norm('C',4))
assert.deepEqual([R,S],['aedbeBaaB','adbeBAED'])
const T=free(inverse(rot(inverse(R),3))+rot(inverse(S),3))
assert.equal(T,'aaBaeAdea')
const U='AABaeAde'
eq(rot(T,8),'aaaaa'+U)
const V=free(inverse(U)+D)
eq(V,'E'+inverse(bracket('Ae','Ed'))+'e')
eq(sh('Ae',-1),'Ed')
eq('AbAbEc','AbAb'+inverse('De')+inverse('Cd'))
eq('AbCaBc','Ab'+inverse('Bc')+inverse('Ab')+'Bc')

// Return the free word in X,Y with each index i represented literally.
// The shift from index 4 to 0 uses Y^5=1.
const conjWord=(x,y)=>inverse(y)+x+y
const expand=s=>free([...s].map(c=>conjWord(c===c.toLowerCase()?'x':'X',
  'y'.repeat(c.toLowerCase().charCodeAt(0)-97))).join(''))
const short='xyxx yXXY xyyX YYXY'.replaceAll(' ','')
function row(w){
  let r='',i=0
  for(const c of w){
    if(c==='y'||c==='Y')i+=c==='y'?-1:1
    else r+=sh(c==='x'?'a':'A',i)
  }
  assert.equal(i,0)
  return r
}
assert.equal(row(short),word)
// Reinsert the conjugated fifth powers before comparing in the free group.
function replayY(w){
  let t='',factors=''
  for(const c of w) {
    t=free(t+c)
    if((c==='y'||c==='Y')&&t.endsWith(c.repeat(3))){
      const head=t.slice(0,-3)
      factors+=conjWord(c.repeat(5),inverse(head))
      t=head+inverse(c+c)
    }
  }
  eq(factors+t,w)
  return t
}
assert.equal(replayY(expand(word)+inverse(short)),'')
console.log('Row comparisons checked in the free group')

function rowValue(s,X,Y){
  const r=F.map(i=>cj(X,pow(Y,i)))
  return mul(...[...s].map(j=>{
    const v=r[j.toLowerCase().charCodeAt(0)-97]
    return j.toLowerCase()===j?v:inv(v)
  }))
}
const at=(s,j)=>(u,v)=>rowValue(s,u,mul(cj(u,v),pow(u,j)))
const W0=(m,z)=>{const n=cj(m,z);return comm(comm(m,cj(m,n)),n)}
const F0=(m,z)=>{
  const n=cj(m,z),M=inv(m),N=inv(n)
  return mul(m,N,M,N,M,n,M,n,m,n,m,N)
}
const tests=[W0,at(word,0),at('AbAbEc',4),at('AbAbEc',1),at(D,4),F0]
const ranks=[3,4,4,1,4,4], extras=[[20],[],[],[19,20,22],[],[]]
for(const [i,test] of tests.entries()){
  const pair=[test(a,b),test(b,a)]
  assert(pair.every(u=>first(u)>=15&&first(u)<19))
  const rows=pair.map(v7)
  assert.equal(rank(rows),2)
  assert.equal(rank([...rows,...planes[i]]),2)
  const next=pair.flatMap(u=>[comm(u,a),comm(u,b)])
  assert(next.every(t=>first(t)===-1||first(t)>=19))
  assert.deepEqual(next.map(v8),br(rows))
  assert.equal(rank(br(rows)),ranks[i])
  assert.equal(rank([...br(rows),...extras[i].map(j=>vec(j-19))]),4)
  console.log(i===5?'inf':i,...rows.map(v=>v.join('')),'bracket rank',ranks[i],
    'normal rank',6-ranks[i])
}

const adj=at('AbCaBc',0)
const gens=[a,b,mul(a,b),mul(pow(a,2),b),mul(pow(a,3),b),mul(pow(a,4),b)]
const eighth=gens.map(x=>adj(x,x===a?b:a))
assert(eighth.every(t=>first(t)>=19&&first(t)<23))
const pool8=eighth.map(v8)
assert.equal(rank(pool8),3)
console.log('Layer eight choices',pool8.map(w=>w.join('')))

// Enumerate all row-reduced subspaces exactly once by their pivot columns.
function *spaces(k,n=4,prefix=[]) {
 if(prefix.length<k){
    for(let i=prefix.length?prefix.at(-1)+1:0;i<=n-k+prefix.length;i++)yield*spaces(k,n,[...prefix,i])
    return
 }
 const free=prefix.flatMap((p,i)=>range(n).filter(j=>j>p&&!prefix.includes(j)).map(j=>[i,j]))
 for(let m=0;m<5**free.length;m++){
   let M=prefix.map(vec)
   for(let z=m,j=0;j<free.length;j++,z=Math.floor(z/5)){
     const [a,b]=free[j]
     M[a][b]=z%5
   }
   yield M
 }
}
const counts=[]
for(let k=0;k<=4;k++){
  const c=[0,0,0]
  for(const L of spaces(k)){
    const low=br(L)
    if(planes.some(P=>rank([...P,...L])<k+2))c[0]++
    else if(rank([...low,...pool8])>rank(low))c[1]++
    else {
      assert.equal(k,2)
      assert.equal(rank(low),4)
      c[2]++
    }
  }
  counts.push(c)
}
assert.deepEqual(counts,[[0,1,0],[36,120,0],[606,40,160],[156,0,0],[1,0,0]])
console.log('Degree seven, degree eight, remaining by dimension',counts)

// For fixed adjacent marks, a cyclically alternating word with 2k blocks
// is a product of one k-block half and the inverse of another.
const powers=[a,cj(a,b)].map(x=>F.map(i=>pow(x,i)))
function half(k,start,cap,visit){
  function go(i,cost,w){
    if(i===k){visit(cost,w);return}
    for(const j of [1,2,3,4]){
      const n=cost+Math.min(j,5-j)
      if(n+k-i-1<=cap)go(i+1,n,mul(w,powers[(start+i)%2][j]))
    }
  }
  go(0,0,one)
}
const prefix=w=>w.slice(1,15).join('')
let hits=0,inner=0
for(let k=1;k<=8;k++){
  const cap=k<=6?2*k:Math.max(16-k,28-3*k)
  const groups=new Map()
  half(k,0,cap,(i,w)=>{
    const key=prefix(w)
    if(!groups.has(key))groups.set(key,[])
    groups.get(key).push([i,w])
  })
  half(k,1,cap,(j,u)=>{
    for(const [i,w] of groups.get(prefix(u))??[]){
      const length=i+j,expanded=length+2*k
      if(k>6&&length>16&&expanded>28)continue
      const z=mul(w,inv(u))
      if(first(z)<15||first(z)>=19||rank([...planes[1],v7(z)])!==2)continue
      assert(2*k>=12&&length>=16&&expanded>=28)
      if(expanded===28)hits++
      if(length===16)inner++
    }
  })
}
assert.equal(hits,48)
assert.equal(inner,104)
console.log('Ordered hits at 28 expanded letters and at 16 inner letters',hits,inner)

// Columns of the bracket maps from P0 and P3 in the chosen bases.
const columns=['4400','0024','0100','0011'].map(s=>[...s].map(Number))
assert.deepEqual(br(columns).map(t=>t.join('')),
  ['4000','0240','0240','0002','0000','0440','0110','0000'])
assert.equal(rank(columns),4)
for(const [i,p] of [0,3].entries()){
  assert.equal(rank([...planes[p],...columns.slice(i*2,2*i+2)]),2)
}

// Singular substitutions in weight at least three, through degree seven.
const tail=(x,s)=>first(x)===-1||first(x)>=s
const record=(w,i)=>w.slice(i,i+4).join('')
const layer=(i,j)=>record(comm(basis(i),basis(j)),15)
assert.deepEqual([layer(3,9),layer(3,10)],['3200','0014'])
assert.equal(rank([...planes[2],...[9,10].map(i=>v7(comm(basis(3),basis(i))))]),2)
assert.equal(rank([...planes[5],...[4,5].flatMap(i=>[6,7,8].map(j=>v7(comm(basis(i),basis(j)))))]),2)
assert.equal(layer(6,4),'0000')
const example=comm(mul(basis(12),basis(14)),a)
assert.equal(first(example),15)
assert.equal(record(example,15),'1001')
assert(planes.every(p=>rank([...p,v7(example)])===3))
for(const [i,j] of [[11,1],[11,3]])assert(tail(comm(basis(i),basis(j)),19))
const E=w=>tail(w,11)&&![12,13,14,17,18].some(i=>w[i])
const marks=(indices,n,v=one.slice())=>{
  for(const i of indices){
    v[i]=n%5
    n=Math.floor(n/5)
  }
  return v
}
for(let n=0;n<5**5;n++){
  const v=marks([4,5,6,7,8],n,basis(3))
  const c=comm(v,a),d=comm(c,a),e=comm(c,v)
  assert.deepEqual([c,d,e].map(first),[4,6,9])
  assert([comm(d,a),comm(d,v),comm(e,a),comm(e,v)].every(E))
}
for(let n=0;n<5**6;n++){
  const v=marks([4,6,7,8,9,10],n)
  const d=comm(comm(v,a),a),f=comm(d,a)
  assert([d,f].every(w=>!w[17]&&!w[18]))
  assert(tail(comm(f,a),19))
}
for(let n=0;n<5**5;n++){
  const v=marks([4,5,6,7,8],n)
  if(!v[5])continue
  const d=comm(comm(v,a),a),f=comm(d,a)
  assert(first(d)===9&&d[9]===v[5])
  assert(first(f)===11&&record(f,11)===v[5]+'000')
  assert(tail(comm(f,a),19))
}
console.log('Singular substitutions checked through degree seven')
