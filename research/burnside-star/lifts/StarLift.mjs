// research/burnside-star/lifts/StarLift.mjs
// codex-2127. Research only, external to Lean.
// Replay for StarLift.md, Node.js 20+. See --full and --word below.
import assert from 'node:assert/strict'
import {pathToFileURL} from 'node:url'
import { rows as hww } from '../../burnside-5/tools/hww.mjs'
assert.equal(hww.length,151)
const raw=hww.map(([[j,i],w])=>[j,i,...w])
const table=Array.from({length:35},()=>Array.from({length:35},()=>[]))
for(const [j,i,...w] of raw){
  assert(i>0&&i<j&&j<=34&&w.every(t=>t>j&&t<=34))
  assert(!table[i][j].length)
  table[i][j]=w
}

import * as R from '../code/Hww.mjs'
const {v,closure,product,power,mul,bracket,inv}=R
const mod=x=>(x%5+5)%5,zero=n=>Array(n).fill(0)
const add=(x,y,n=1)=>x.map((a,i)=>mod(a+n*y[i]))
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const w8='aBAAcdCEADCaD aBBCBBdcEBAeD aBcAeedeeCDbe aBcaDCaECCDcda aCBEaaDEDeCdca aCBaCEaCDcEcae aBBeeBCAeBceeB aBCecBEbEAbAea'.split(' ')
function basis(rows=[]){
  const piv=[]
  function reduce(r,insert=false){
    for(let i=0;i<r.length;i++) if(r[i]){
      if(piv[i])r=add(r,piv[i],-r[i])
      else {if(insert)piv[i]=r.map(k=>mod(k*[0,1,3,2,4][r[i]]));break}
    }
    return r
  }
  const addrow=r=>reduce(r,true).some(Boolean)
  const rank=()=>piv.filter(Boolean).length
  rows.forEach(addrow)
  return {piv,reduce,addrow,rank}
}
const unit=i=>seq(35,j=>+(i===j))
const L=[...w8,'aedcb']
function coords(b,x){
  x=x.slice()
  let word=[]
  for(let i=0;i<b.length;i++){
    const p=b[i].findIndex(Boolean)
    while(x[p]){x=R.mul(R.inv(b[i]),x);word.push(i+1)}
  }
  assert(!x.some(Boolean))
  return word
}
function pc(b){
 const n=b.length
 const B=seq(n+1,()=>seq(n+1,()=>[]))
 for(let i=1;i<=n;i++)for(let j=i+1;j<=n;j++){
  const w=coords(b,R.bracket(b[j-1],b[i-1]))
  assert(w.every(k=>k>j))
  B[i][j]=w
 }
 return B
}
function lift(table){
  const n=table.length-1, N=n*(n+1)/2
  const idx=(i,j)=>j*(j-1)/2+i-1
  const pivots=new Map()
  function row(v){
    v=v.slice()
    for(let i=0;i<N;i++) if(v[i]){
      const p=pivots.get(i)
      if(!p){
        const f=[0,1,3,2,4][v[i]],p=[]
        for(let l=i;l<N;l++)if(v[l])p.push(l,v[l]*f%5)
        pivots.set(i,p)
        return true
      }
      const f=5-v[i]
      for(let j=0;j<p.length;j+=2)v[p[j]]=(v[p[j]]+f*p[j+1])%5
    }
    return false
  }
  function collect(w,initial){
    const e=new Uint8Array(n+1),t=new Uint8Array(N)
    function use(i,j,d=1){t[idx(i,j)]=(t[idx(i,j)]+d)%5}
    if(initial)use(...initial)
    function letter(i){
      let start=n+1
      for(let j=n;j>i;j--)if(e[j]){
        use(i,j,e[j])
        if(table[i][j].length)start=j
      }
      if(++e[i]===5){e[i]=0;use(i,i)}
      if(start>n)return
      const old=e.slice(start)
      e.fill(0,start)
      for(let j=start;j<=n;j++)for(let r=0;r<old[j-start];r++){
        letter(j)
        for(const h of table[i][j])letter(h)
      }
    }
    for(const i of w)letter(i)
    return [e,t]
  }
  let count=0
  function compare([e,t],[f,p]){
    assert.deepEqual(e,f)
    for(let i=0;i<N;i++)t[i]=(t[i]+5-p[i])%5
    row(t)
    count++
  }
  for(let i=1;i<=n;i++)for(let j=i+1;j<=n;j++){
    const swap=[i,j,...table[i][j]]
    compare(collect([j],[i,i]),collect([...swap,i,i,i,i],[i,j]))
    compare(collect([i],[j,j]),collect([j,j,j,j,...swap],[i,j]))
    for(let l=j+1;l<=n;l++){
      compare(collect([j,l,...table[j][l],i],[j,l]),collect([l,...swap],[i,j]))
    }
  }
  assert.equal(count,n*(n-1)+n*(n-1)*(n-2)/6)
  function central(v){
    v=v.slice()
    for(let i=0;i<N;i++)if(v[i]&&pivots.has(i)){
      const p=pivots.get(i),n=5-v[i]
      for(let j=0;j<p.length;j+=2)v[p[j]]=(v[p[j]]+n*p[j+1])%5
    }
    return [...v].filter((_,i)=>!pivots.has(i))
  }
  const dim=N-pivots.size
  const line=g=>g.flatMap((e,i)=>Array(e).fill(i))
  const one=[zero(n+1),zero(dim)]
  const mul=([x,a],[y,b])=>{
    const [g,t]=collect(line(x).concat(line(y)))
    return [[...g],add(add(a,b),central(t))]
  }
  const prod=xs=>xs.reduce(mul,one)
  const power=(a,n)=>prod(Array(n).fill(a))
  const inv=a=>{
    const [g,z]=power(a,5)
    assert.deepEqual(g,one[0])
    const [u,w]=power(a,4)
    return [u,add(w,z,-1)]
  }
  const bracket=(x,y)=>mul(inv(mul(y,x)),mul(x,y))
  return {dim,collect,central,one,mul,prod,power,inv,bracket}
}
const lead=x=>x.findIndex(Boolean)
const inds=[3,4,6],trailing=seq(30,i=>5+i).filter(i=>i!==6).map(unit)

function* projective(d){
  for(let i=0;i<d;i++)for(let n=0;n<5**(d-i-1);n++){
   yield seq(d,j=>j<i?0:j===i?1:Math.floor(n/5**(j-i-1))%5)
  }
}
function normalize(p){
 p=p.slice().sort((x,y)=>lead(x)-lead(y))
 for(let i=p.length-1;i>=0;i--){
  let x=p[i],k=lead(x)
  assert(k>0)
  x=power(x,[0,1,3,2,4][x[k]])
  for(let j=i+1;j<p.length;j++){
    const a=lead(p[j])
    assert(a>k)
    if(x[a])x=mul(x,power(p[j],-x[a]))
  }
  p[i]=x
 }
 return p
}
function sub(b,u){
 const p=u.findIndex(Boolean)
 return b.map((x,i)=>p===i?null:u[i]?mul(x,power(b[p],-u[i])):x).filter(Boolean)
}
function prepare(u){
 const m=normalize(closure(v.concat(sub(inds.map(unit),u),trailing)))
 const base=v.concat(m.flatMap((x,i)=>m.slice(0,i).map(z=>bracket(x,z))))
 const h=normalize(closure(base))
 const mains=m.filter(x=>!h.some(y=>lead(x)===lead(y)))
 assert.deepEqual(normalize(h.concat(mains)),m)
 return {m,h,mains}
}

function analysis(b,full=false){
 const pcCover=lift(pc(b))
 const {dim,collect,central,one,mul,prod,power,inv,bracket}=pcCover
 const m=v.slice(0,4).map(g=>[[...collect(coords(b,g))[0]],zero(dim)])
 m.push(inv(prod(m)))
 const moves=m.concat(m.map(inv))
 const val=(w,i=0)=>prod([...w].map(c=>moves[(c<'a'?5:0)+mod(c.toLowerCase().charCodeAt()-97+i)]))
 const vec=(w,i=0)=>{let [g,z]=val(w,i);assert(!g.some(Boolean));return z}
 const orbit=L.map(w=>seq(5,i=>vec(w,i)))
 const diffs=orbit.flatMap(r=>r.map(u=>add(u,r[0],-1)))
 const rev=orbit[8][0],D=diffs.concat([rev])
 const A=orbit.slice(0,8).map(r=>r[0])
 const powerRows=m.map(x=>power(x,5)[1])
 const pairs=[]
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let n=1;n<5;n++)pairs.push(power(mul(m[i],power(m[j],n)),5)[1])
 const pure=D.concat(powerRows,pairs)
 const possible=basis(pure)
 const E=seq(8,i=>seq(8,j=>+(i===j)))
 const system=basis(pure.map(r=>r.concat(zero(8))).concat(A.map((r,i)=>r.concat(E[i]))))
 const lost=system.piv.slice(dim).filter(Boolean).map(x=>x.slice(dim))
 if(!full)return lost
 let y=m.slice(0,4)
 for(let i=2;i<=4;i++)y=y.flatMap(x=>m.slice(0,4).map(z=>bracket(x,z))).filter(([u])=>u.some(Boolean))
 assert(y.length>0)
 const c=y[0]
 const fifthRows=m.slice(0,4).map(z=>{let [g,t]=bracket(c,z);assert(!g.some(Boolean));return t})
 const rel=D.concat(powerRows,fifthRows)
 let base=[]
 const U=basis()
 function reduce(x){
   for(let i=1;i<x[0].length;i++)if(x[0][i]){
     if(!base[i]){base[i]=x;return}
     while(x[0][i])x=mul(x,base[i])
   }
   U.addrow(x[1])
 }
 m.forEach(reduce)
 for(;;){
   const b=base.filter(Boolean)
   for(let x of b){
     reduce(power(x,5))
     for(let z of b)reduce(bracket(x,z))
   }
   if(b.length==base.filter(Boolean).length)break
 }
 assert.equal(base.filter(Boolean).length,12)
 for(let r of rel.concat(A,pure))assert(!U.reduce(r).some(Boolean))
 const stars=[vec('acebd'),vec('adbec')]
 assert.equal(basis(pure.concat(fifthRows)).rank(),possible.rank())
 assert.equal(U.rank(),system.rank()-lost.length)
 const expected={12:[25,17,9,8],34:[65,9,4,5],33:[63,9,4,5],
                   32:[73,11,5,6],31:[80,13,6,7],30:[80,14,6,8]}
 assert.deepEqual([dim,U.rank(),possible.rank(),8-lost.length],expected[b.length])
 console.log('log order',b.length,'central dimension',dim,'relation rank',U.rank(),'discarded',possible.rank(),'visible',8-lost.length)
 return {pcCover,dim,possible,A,system,lost,stars,val,m}
}

// Rows in the eight bridge words. K[j] consists of the directions which
// cannot be seen in any central extension at index at most 5^j.
const digits=s=>[...s].map(Number)
const K=[
  ['12322200','01213040','00143302'],
  ['12322200','01213040','00143302'],
  ['10401220','01444144'],
  ['10401220'],
  []
].map(list=>list.map(digits))
function contained(small,big){
  const B=basis(big)
  return small.every(x=>!B.reduce(x).some(Boolean))
}
const from=lo=>seq(35-lo,i=>unit(lo+i))
const big=normalize(closure(v.concat([unit(6)],from(8))))
const chain=[from(1),from(2),normalize(closure(v.concat(from(4)))),
  normalize(closure(v.concat(from(6)))),big]
for(let i=0;i<5;i++)assert.equal(chain[i].length,34-i)

// For each maximal M in Y containing G, every relevant subgroup of index
// 125 contained in M contains H0=G M'. A failed detection passes upwards.
function sharp(){
  const cache=new Map()
  function lost(b){
    const key=b.map(x=>x.join('')).join(',')
    if(!cache.has(key))cache.set(key,analysis(b))
    return cache.get(key)
  }
  let n=0,pruned=0,count=0
  for(const u of projective(3)){
    const {m,h,mains}=prepare(u)
    assert.equal(m.length,32)
    assert(contained(K[2],lost(m)))
    n++
    if(contained(K[3],lost(h))){pruned++;continue}
    assert.equal(mains.length,3)
    for(const a of projective(mains.length)){
      const b=normalize(closure(h.concat(sub(mains,a))))
      assert.equal(b.length,31)
      assert(contained(K[3],lost(b)))
      count++
    }
    console.log('Verified maximal-subgroup branch',u.join(''),count)
  }
  assert.equal(n,31)
  assert.deepEqual([pruned,count,cache.size],[21,310,319])
  console.log('Index 25 subgroups, pruned branches, index 125 incidences and cached analyses:',n,pruned,count,cache.size)
}

const direct=process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href
if(direct && process.argv.includes('--full'))sharp()
function main(){
  for(let i=0;i<5;i++){
    const c=analysis(chain[i],true),{lost}=c
    if(i===4)verifyEvaluator(c,process.argv.includes('--word')?process.argv.slice(process.argv.indexOf('--word')+1):['ABaB','ABab','ABabb'])
    assert(contained(K[i],lost)&&contained(lost,K[i]))
  }
}

// Left reduction in the central rows followed by the eight marked rows.
const E=seq(8,i=>seq(8,j=>+(i===j)))
const code=x=>x.join('')
function sweep(r,B,limit) {
  for(let i=0;i<limit;i++)if(r[i]&&B.piv[i])r=add(r,B.piv[i],-r[i])
  return r
}
function convert(c){
  assert.equal(c.lost.length,0)
  return z=>sweep(z.concat(zero(8)),c.system,c.dim).slice(c.dim).map(x=>mod(-x))
}
const names7=['yxxz','yxyy','yxzx','yxt','zxz']
const basis8=['20124124','31314101','01100000','40142402','02440341',
              '21203132','42413032','22123300'].map(digits)
const transform=basis(basis8.map((x,i)=>x.concat(E[i])))
const natural=r=>{
  const z=sweep(r.concat(zero(8)),transform,8)
  assert(!z.slice(0,8).some(Boolean))
  return z.slice(8).map(x=>mod(-x))
}
// codex-8e3d, #207. Expose the checked marked coordinates for rank/Diagonal.mjs.
export function verifyUniversal(){
  const Y=from(2)
  assert.deepEqual(normalize(closure(Y.flatMap((x,i)=>Y.slice(i+1).map(y=>bracket(x,y))),Y)),trailing)
  for(const z of v)assert.deepEqual([z[2],z[3],z[4],z[6]],[1,0,1,4])
  const G=normalize(closure(v))
  assert.equal(G.length,12)
  let layer=G
  const dims=[]
  for(let i=0;i<4;i++){
    layer=closure(layer.flatMap(x=>G.map(y=>bracket(x,y))),G)
    dims.push(layer.length)
  }
  assert.deepEqual(dims,[8,5,1,0])
  const c=analysis(G,true),decode=convert(c)
  const {val,m,pcCover}=c
  const xy=p=>{assert(!p[0].some(Boolean));return decode(p[1])}
  const tripleWords=['babaBaBABAbA','bAcBaCbCaBcA','cacaCaCACAcA',
    'aabCBCABCbACC','aacBabcabaBCC','abbcabACbACbc','baababbaBAABABBA']
  const tripleRow=(word,d)=>{
    const text=[...word].map(a=>(a<'a'?'ABCDE':'abcde')[d*'abc'.indexOf(a.toLowerCase())%5]).join('')
    const row=natural(xy(val(text)))
    assert.equal(row[2],0)
    return row
  }
  const steps=[1,2,3,4]
  for(const d of steps)assert.equal(basis(tripleWords.map(w=>tripleRow(w,d))).rank(),7)
  const mixed=steps.map(d=>tripleRow(tripleWords[4],d)).concat([0,1,5].map(i=>tripleRow(tripleWords[i],1)))
  assert.equal(basis(mixed).rank(),7)
  const short=['acebd','adbec','bAbAcAdBeA','bAbAeBdAcA','AABBCCDDEE','AACCEEBBDD','ABAbAbabaBaB']
    .map(word=>natural(xy(val(word))))
  assert(short.every(row=>!row[2]))
  assert.equal(basis(short).rank(),7)
  const flip=w=>[...w].map(t=>t<'a'?'aedcb'[t.charCodeAt(0)-65]:'AEDCB'[t.charCodeAt(0)-97]).join('')
  assert.deepEqual(natural(xy(val('BAbaCBcbABaCbc'))),digits('00040100'))
  assert.deepEqual(natural(xy(val('aBBCBBdccadAeD'))),digits('00332222'))
  const scanned=[
    ['acabeada','bdecdbce','03023412'],['acabcbcdb','bcdabcdabceabc','10043024'],
    ['abeacada','bcdcdebe','01030104'],['acdaeaba','bdebcecd','00031040'],
    ['acaceaca','bdebeade','01020304'],['abebebea','bcdcdcde','00010203'],
    ['acdcdcda','cdacdacd','00030103']
  ]
  const vectors=scanned.map(([a,b,r])=>{
    const v=natural(xy(val(a+[...b.toUpperCase()].reverse().join(''))))
    assert.equal(code(v),r)
    return v
  })
  assert.equal(basis(vectors).rank(),7)
  const tau=w8.map(w=>xy(val(flip(w))))
  const action=r=>tau.reduce((s,v,i)=>add(s,v,r[i]),zero(8))
  const next=p=>seq(5,i=>pcCover.mul(p[(i+1)%5],pcCover.inv(p[i])))
  const letters={x:m[0],y:next(m)[0],z:next(next(m))[0],t:next(next(next(m)))[0]}
  const left=w=>[...w].map(t=>letters[t]).reduce(pcCover.bracket)
  const rows=[...c.stars.map(decode),add(E[1],E[2]),...names7.map(w=>xy(left(w)))]
  assert.deepEqual(rows,basis8)
  for(const [i,r] of rows.entries()){
    assert.deepEqual(natural(r),E[i])
    assert.deepEqual(natural(action(r)),E[i].map(x=>mod((i===2?1:-1)*x)))
  }
  for(const j of [0,1,2,3,4]){
    console.log('index',5**j,'kernel rows in star, positive, weight-seven basis',K[j].map(r=>code(natural(r))))
  }
  return {pcCover,m,row:g=>natural(xy(g)),indexKernels:K.map(rows=>rows.map(natural))}
}
function verifyEvaluator(c,words){
  const decode=convert(c)
  const base=zero(35), letters={a:R.a,b:R.b,A:inv(R.a),B:inv(R.b)}
  function rep(x){
    for(const p of big)if(x[lead(p)])x=mul(power(p,-x[lead(p)]),x)
    return x
  }
  const points=new Map([[code(base),base]]),edges=new Map()
  for(const x of points.values())for(const s of [R.a,R.b]){
    const y=rep(mul(x,s))
    if(!points.has(code(y)))points.set(code(y),y)
  }
  assert.equal(points.size,625)
  function edge(x,s){
    const key=code(x)+s
    if(!edges.has(key)){
      const y=rep(mul(x,letters[s]))
      if(s<'a')edge(y,s.toLowerCase())
      else{
        const h=mul(mul(x,letters[s]),inv(y))
        const l=[[...c.pcCover.collect(coords(big,h))[0]],zero(c.dim)]
        edges.set(key,[y,l])
        edges.set(code(y)+s.toUpperCase(),[x,c.pcCover.inv(l)])
      }
    }
    assert(edges.has(key))
    return edges.get(key)
  }
  function evaluate(w){
    let x=base,g=c.pcCover.one
    for(const s of w){
      assert('abAB'.includes(s))
      const [y,l]=edge(x,s)
      x=y
      g=c.pcCover.mul(g,l)
    }
    assert.deepEqual(x,base)
    assert(!g[0].some(Boolean))
    return natural(decode(g[1]))
  }
  const reverse=w=>[...w].reverse().map(t=>t<'a'?t.toLowerCase():t.toUpperCase()).join('')
  const pow=(w,i)=>i<0?reverse(w).repeat(-i):w.repeat(i)
  const m=seq(4,i=>pow('Aba',-i)+pow('b',-i)+'abA'+pow('b',i-1)+pow('Aba',i+1))
  m.push(reverse(m.join('')))
  const sub=w=>[...w].map(t=>pow(m[t.toLowerCase().charCodeAt()-97],t<'a'?-1:1)).join('')
  w8.forEach((w,i)=>assert.deepEqual(evaluate(sub(w)),natural(E[i])))
  for(const [i,w] of ['acebd','adbec','aedcb'].entries())assert.deepEqual(evaluate(sub(w)),i===2?zero(8):E[i])
  for(const w of words)console.log('nu(('+w+')^5) =',code(evaluate(w.repeat(5))))
}

// Check in the universal nine-dimensional module of Character27, section 2.
function moduleCheck(){
const mod=x=>(x%5+5)%5
const zero=()=>Array(16).fill(0)
const e=i=>{const x=zero();x[i]=1;return x}
const plus=(a,b,k=1)=>a.map((x,i)=>mod(x+k*b[i]))
const times=(a,b)=>{
  const x=zero()
  for(let i=0;i<16;i++)for(let j=0;j<16-i;j++)if(i%4+j%4<4)x[i+j]=mod(x[i+j]+a[i]*b[j])
  return x
}
const power=(a,n)=>Array(n).fill(a).reduce(times,e(0))
const S=plus(e(0),e(4)),T=plus(e(0),e(1))
const r=i=>Array.from({length:i},(_,j)=>power(T,j)).reduce((x,y)=>plus(x,y),zero())
const F=k=>Array.from({length:5},(_,i)=>times(power(S,i),r(i*k%5))).reduce((x,y)=>plus(x,y),zero())
const rows=[]
function reduce(a){
  for(let i=0;i<16;i++)if(a[i]&&rows[i])a=plus(a,rows[i],-a[i])
  return a
}
function insert(a){
  const x=reduce(a),i=x.findIndex(Boolean)
  if(i>=0)rows[i]=x.map(j=>j*[0,1,3,2,4][x[i]]%5)
}
const dim=()=>16-rows.filter(Boolean).length
for(const k of [1,4])for(let i=0;i<16;i++)insert(times(e(i),F(k)))
assert.equal(dim(),9)
assert(reduce(e(13)).some(Boolean))
// Exact identities before discarding degree four.
for(const [a,i,j,k] of [[e(6),-1,0,-1],[e(3),0,-1,1],[F(2),1,3,-1],[F(3),4,3,0]]){
  assert.deepEqual(reduce(plus(plus(plus(a,e(12),-i),e(9),-j),e(13),-k)),zero())
}
const Y=times(e(8),plus(times(S,T),e(0),-1))
function ev(w){
 let a=zero(),p=0
 for(const c of w){
  const n=c<'a'?-1:1
  if(n<0)p=mod(p-1)
  a=plus(a,times(power(S,p),r(c.toLowerCase().charCodeAt()-97)),n)
  if(n>0)p=mod(p+1)
 }
 assert.equal(p,0)
 const i=reduce(a)
 for(let k=0;k<5;k++)if(!reduce(plus(a,e(13),-k)).some(Boolean))return k
 return i
}
assert.equal(ev('aBBCBBdccadAeD'),0)
assert.equal(ev('BAbaCBcbABaCbc'),0)
}
if(direct && !process.argv.includes('--only-sharp')){moduleCheck(); verifyUniversal(); main()}
