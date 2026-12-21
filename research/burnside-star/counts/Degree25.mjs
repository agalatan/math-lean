// research/burnside-star/counts/Degree25.mjs
// codex-2127 · task #208 · exact character counts on the nine candidate modules
import assert from 'node:assert/strict'
const k=x=>(x%5+5)%5
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const zero=()=>seq(9,()=>0)
const unit=i=>seq(9,j=>+(i===j))
const add=(a,b,c=1)=>a.map((x,i)=>k(x+c*b[i]))
const dot=(x,y)=>k(x.reduce((s,v,i)=>s+v*y[i],0))
const encode=a=>a.reduceRight((n,c)=>n*5+c,0)
const decode=n=>seq(9,()=>{let c=n%5;n=(n-c)/5;return c})
const inv=[0,1,3,2,4]
function basis(rows=[]){
  let piv=[]
  function insert(y){
    for(let i=0;i<9;i++)if(y[i]){
      if(piv[i])y=add(y,piv[i],-y[i])
      else {
        for(let j=i+1;j<9;j++)if(piv[j]&&y[j])y=add(y,piv[j],-y[j])
        const c=inv[y[i]]
        piv[i]=y.map(x=>k(c*x))
        for(let j=0;j<9;j++)if(piv[j]?.[i]&&j!==i)piv[j]=add(piv[j],piv[i],-piv[j][i])
        return
      }
    }
  }
  rows.forEach(insert)
  return {insert,rows:()=>piv.filter(Boolean),key:()=>piv.filter(Boolean).map(encode).join(',')}
}
// Ordered basis 1, s, t, s², st, t², u=s³, w=s²t, e=s³t.
// These are the dual S=1+s, T=1+t maps from Character27 §2.
function S(x){
  const [,b,,d,f,,u,w,e]=x
  return add(x,[b,d,f,u,w,k(-u-e),0,e,0])
}
function T(x){
  const [,,c,,f,g,u,w,e]=x
  return add(x,[c,f,g,w,k(-u-e),k(-w+e),e,0,0])
}
const cols=seq(9,unit)
const [,,,,,,u,w,e]=cols
const star=[add(add(u,w,3),e,-1),add(u.map(x=>k(-x)),w,3)]
for(const x of cols){
  assert.deepEqual(S(T(x)),T(S(x)))
  for(const a of [S,T])assert.deepEqual(a(a(a(a(a(x))))),x)
}
const lines=[[0,1],...seq(5,i=>[1,i])]
const slope=([a,b])=>a!==0?1+k(inv[a]*b):0
const models=[
  {m:6,I:[e,...star],r:0},
  ...lines.map(([a,b],l)=>({m:7,I:[e,add(star[0].map(t=>k(t*b)),star[1],-a)],l,r:+!(a*b)})),
  {m:8,I:[e],r:2},{m:9,I:[],r:2}
]
for(const z of models){
  z.c=[0,0,0]
  z.stars=new Uint32Array(26)  // index 25 for a uniform spectrum
  z.kernels=seq(7,()=>seq(9,()=>new Set()))
  z.dual=basis()
  z.small=basis()
}
const seen=new Uint8Array(5**9)
for(let n=0;n<seen.length;n++)if(!seen[n]){
  const x=decode(n), pairs=new Uint8Array(25), V=basis()
  let y=x, size=0
  for(let i=0;i<5;i++){
    let z=y
    for(let j=0;j<5;j++){
      const tag=encode(z)
      if(!seen[tag]){
        V.insert(z)
        seen[tag]=1
        size++
        pairs[dot(star[0],z)+5*dot(star[1],z)]++
      }
      z=S(z)
    }
    y=T(y)
  }
  const a=dot(star[0],x),b=dot(star[1],x)
  const pair=x[8]?25:a+5*b
  if(x[8]){
    assert.equal(size,25)
    assert(pairs.every(v=>v===1))
  }else assert.equal(pairs[pair],size)
  const d=V.rows().length
  const p=size===1?0:size===5?1:2
  assert.equal(5**p,size)
  const key=V.key()
  for(const q of models){
    if(q.I.some(row=>dot(row,x)))continue
    q.c[p]++
    const record=Z=>{
      const projected=V.rows().flatMap(v=>[add(S(v),v,-1),add(T(v),v,-1)])
      projected.forEach(Z.insert)
    }
    if(q.dual.rows().length<q.m)record(q.dual)
    if(p<2&&q.small.rows().length<q.m)V.rows().forEach(q.small.insert)
    if(p===2)q.stars[pair]++
    if(pair)q.kernels[pair===25?6:slope([a,b])][d].add(key)
  }
}
for(const {m,c,stars,r,kernels,l,dual,small} of models){
  const active=i=>m>=8||m===7&&l===i
  const nsoc=m-dual.rows().length
  const block=+(m===9||m===7&&!r)
  assert.equal(nsoc,3-block)
  assert.equal(m-small.rows().length,block)
  assert.deepEqual(c,[5,144+100*r,5**(m-2)-29-20*r])
  assert.equal(stars[0],596)
  assert.equal(stars[25],m===9?62500:0)
  for(let j=1;j<25;j++){
    const a=j%5,b=Math.floor(j/5)
    assert.equal(stars[j],active(slope([a,b]))?(a*b?625:620):0)
  }
  for(let i=0;i<7;i++){
    const a=i===6?m===9:active(i)
    const expected=seq(9,d=>a?(i===6?5*(d===8):i<2?25*(d===4)+20*(d===5):5*(d===6)):0)
    assert.deepEqual(kernels[i].map(u=>u.size),expected)
  }
  console.log({m,r,degree5:4+5*c[1],degree25:c[2],detect:c[2]-stars[0],faithful:5*nsoc+20*block})
}
