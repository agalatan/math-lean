// research/burnside-star/lifts/Lift7.mjs
// codex-2127. Research only, external to Lean.
// External computation using the Havas–Wall–Wamsley presentation.
import assert from 'node:assert/strict'
import { rows as hww } from '../../burnside-5/tools/hww.mjs'
assert.equal(hww.length,151)
const rows=hww
const mod = x => (x % 5 + 5) % 5
const times = (n,f) => Array.from({length:n},(_,i)=>f(i))
const zero = n => new Uint8Array(n)
const plus = (x,y,f=1) => x.map((a,i)=>mod(a+f*y[i]))
const rep = (w,n=5) => Array(n).fill(w).flat()
const weight=[0,1,1,2,3,3,4,4,4,5,5,6,6,6,6]
function kernel(eqs,n){
 const piv=[]
 for(let a of eqs){
  for(let i=0;i<n;i++)if(a[i]){
   if(piv[i])a=plus(a,piv[i],-a[i])
   else {const f=[0,1,3,2,4][a[i]];piv[i]=a.map(x=>x*f%5);break}
  }
 }
 const out=[]
 for(let j=0;j<n;j++)if(!piv[j]){
  const v=zero(n);v[j]=1
  for(let i=j-1;i>=0;i--)if(piv[i]){
   for(let k=i+1;k<n;k++)v[i]=mod(v[i]-piv[i][k]*v[k])
  }
  out.push(v)
 }
 return out
}
const profile=[0,1,4,0,2,3,1,0,0,1,2,2,4,4]
// We use sparse lists [basis index, coefficient] for Lie vectors.
// In the reduced case g14 = 2 g11 - g12 + g13 in the sixth factor.
function graded(j,reduced){
 const wt=weight.slice(0,reduced?14:15)
 const P=new Map()
 const gen=i=>[[i,1]]
 function store(i,k,v){
  P.set(1000*i+k,v)
  P.set(1000*k+i,v.map(([l,f])=>[l,-f]))
 }
 for(const [[i,k],list] of rows) if(i<wt.length){
  const v=list.filter(l=>weight[l]===wt[i]+wt[k])
    .flatMap(l=>reduced && l===14?[[11,2],[12,-1],[13,1]]:gen(l))
  store(i,k,v)
 }
 function bracket(a,b){
  const v=[]
  for(const [i,x] of a)for(const [k,y] of b)
   for(const [l,f] of P.get(1000*i+k)??[])v.push([l,mod(x*y*f)])
  return v
 }
 const z=[[1,1],[2,j]]
 const inC=[[[4,j],[5,1]],[[6,j],[7,1]],[[6,1],[8,1]]]
 for(let i=9;i<wt.length;i++)inC.push(gen(i))
 const dims=[]
 for(let h=7;h<=13;h++){
  const pairs=[]
  for(let k=1;k<wt.length;k++)for(let i=k+1;i<wt.length;i++)if(wt[i]+wt[k]===h){
   store(i,k,gen(-1-pairs.length))
   pairs.push([i,k])
  }
  function dense(...vs){
   const v=zero(pairs.length)
   for(const row of vs)for(const [l,f] of row){
    assert(l<0)
    v[-1-l]=mod(v[-1-l]+f)
   }
   return v
  }
  const eqs=[]
  for(let i=1;i<wt.length;i++)for(let k=i+1;k<wt.length;k++)
   for(let l=k+1;l<wt.length;l++)if(wt[i]+wt[k]+wt[l]===h){
    const t=(a,b,c)=>bracket(bracket(gen(a),gen(b)),gen(c))
    eqs.push(dense(t(i,k,l),t(k,l,i),t(l,i,k)))
   }
  for(const a of inC)for(const b of inC)if(wt[a[0][0]]+wt[b[0][0]]===h)
   eqs.push(dense(bracket(a,b)))
  for(let i=1;i<wt.length;i++)if(wt[i]===h-4){
   let a=gen(i)
   for(let k=0;k<4;k++)a=bracket(a,gen(1))
   eqs.push(dense(a))
  }
  const free=kernel(eqs,pairs.length)
  for(let i=1;i<wt.length;i++)if(wt[i]===h-1)
   eqs.push(dense(bracket(gen(i),z)))
  const coin=kernel(eqs,pairs.length)
  dims.push([free.length,coin.length])
  if(reduced && j===2 && h===7){
   assert.equal(coin.length,1)
   const q=pairs.findIndex(([i,k])=>i===9 && k===3)
   const f=[0,1,3,2,4][coin[0][q]]
   assert(f)
   assert.deepEqual(Array.from(coin[0],x=>x*f%5),profile)
  }
  if(!free.length)break
  const offset=wt.length
  for(let k=0;k<free.length;k++){wt.push(h);inC.push(gen(offset+k))}
  pairs.forEach(([i,k],p)=>store(i,k,free.flatMap((v,l)=>v[p]?[[offset+l,v[p]]]:[])))
 }
 return dims
}
for(const j of [2,3]){
 const reduced=graded(j,true),full=graded(j,false)
 assert.deepEqual(reduced,j===2?[[3,1],[2,0],[0,0]]:[[3,0],[1,0],[0,0]])
 assert.deepEqual(full,[[5,1],[5,1],[5,1],[5,0],[2,0],[1,0],[0,0]])
 console.log('Graded bounds, j =',j,'L_R',reduced,'R_6',full)
}

// Linear central corrections to L_R. Every noncentral generator has fifth power one.
const N=78
const corrections = (i,j) => (j-1)*(j-2)/2+i-1 // swap j i (j>i)
const tail = times(14,()=>times(14,()=>[]))
for(const [[j,i],w] of rows) if(j<=13) {
  const count=zero(14)
  for(const k of w){
    if(k<14)count[k]++
    if(k===14){count[11]+=2;count[12]+=4;count[13]++}
  }
  tail[j][i]=Array.from(count).flatMap((a,k)=>rep([k],a%5))
}
const basis=times(N,i=>{const x=zero(N);x[i]=1;return x})
function collect(w,initial){
 const exp=zero(14), v=zero(N)
 function add(i,j,r=1){const k=corrections(i,j);v[k]=(v[k]+r)%5}
 function push(i){
   let p=14
   for(let j=13;j>i;j--)if(exp[j]){
     add(i,j,exp[j])
     if(tail[j][i].length)p=j
   }
   exp[i]=(exp[i]+1)%5
   if(p===14)return
   const rest=exp.slice();exp.fill(0,p)
   for(let j=p;j<=13;j++)for(let r=0;r<rest[j];r++){
     push(j)
     for(const k of tail[j][i])push(k)
   }
 }
 if(initial)add(...initial)
 for(const i of w)push(i)
 return [exp,v]
}
const rel=[]
const check=([g,v],[g1,u])=>{assert.deepEqual(g,g1);rel.push(plus(v,u,-1))}
const kill=w=>check(collect(w),collect([]))
const pivots=[]
function reduce(x){
 for(let i=0;i<N;i++)if(x[i]&&pivots[i])x=plus(x,pivots[i],-x[i])
 return x
}
const update=()=>{
 for(const r of rel){
  const v=reduce(r),i=v.findIndex(Boolean)
  if(i>=0)pivots[i]=v.map(x=>x*[0,1,3,2,4][v[i]]%5)
 }
 rel.length=0
 return N-pivots.filter(Boolean).length
}
const def=[null,null,null,[2,1],[3,1],[3,2],[4,1],[5,1],[5,2],[7,1],[8,1],[9,1],[9,2],[10,1]]
for(let k=3;k<=13;k++){
 const [j,i]=def[k]
 assert.deepEqual(tail[j][i],[k]);rel.push(basis[corrections(i,j)])
}
for(let j=2;j<=13;j++)for(let i=1;i<j;i++){
 const h=tail[j][i],d=corrections(i,j)
 if(weight[i]+weight[j]>7)rel.push(basis[d])
 check(collect([j]),collect([i,j,...h,i,i,i,i],[i,j]))
 check(collect([i]),collect([j,j,j,j,i,j,...h],[i,j]))
 for(let k=j+1;k<=13;k++){
   check(collect([j,k,...tail[k][j],i],[j,k]),collect([k,i,j,...h],[i,j]))
 }
}
assert.equal(update(),11)
const v=[1],delta=[2]
const marks=times(5,i=>[...rep(delta,i),1,...rep(delta,mod(-i))])
const star=j=>times(5,i=>marks[i*j%5]).flat()
kill(star(1));kill(star(4))
for(let n=0;n<625;n++){
 let k=n,w=[]
 for(const i of [1,3,4,5]){w=w.concat(rep([i],k%5));k=Math.floor(k/5)}
 kill(rep(w))
}
assert.equal(update(),8)
function comm(a,b){return [...rep(a,4),...rep(b,4),...a,...b]}
function fword(t){
 const g=[null,rep(v,t),rep(delta,t)]
 for(let k=3;k<=14;k++){
  const [i,j]=k===14?[10,2]:def[k]
  g[k]=comm(g[i],g[j])
 }
 return [...rep(g[11],3),...g[12],...rep(g[13],4),...g[14]]
}
kill([...fword(1),...fword(4)])
assert.equal(update(),7)
const z=basis[corrections(3,9)]
const list=[]
for(let i=1;i<=13;i++)for(let j=i+1;j<=13;j++)if(weight[j]+weight[i]===7)list.push(corrections(i,j))

assert.equal(list.length,profile.length)
for(const [i,d] of list.entries())rel.push(plus(basis[d],z,-profile[i]))
assert.equal(update(),3)
const [g2,a]=collect(star(2)),[g3,b]=collect(star(3))
assert.deepEqual(g2,zero(14))
assert.deepEqual(g3,zero(14))
const out=times(3,k=>{
 const coef=zero(N)
 function enumerate(i){
  if(i<0){
   const dot=v=>v.reduce((sum,c,h)=>mod(sum+c*coef[h]),0)
   return [z,a,b].every((v,h)=>dot(v)===Number(k===h))
  }
  if(pivots[i]){
   coef[i]=0
   for(let h=i+1;h<N;h++)coef[i]=mod(coef[i]-pivots[i][h]*coef[h])
   return enumerate(i-1)
  }
  for(let f=0;f<5;f++){coef[i]=f;if(enumerate(i-1))return true}
  return false
 }
 assert(enumerate(N-1))
 return coef
})
for(let i=1;i<=13;i++)for(let j=i+1;j<=13;j++){
 const m=out.map(x=>x[corrections(i,j)])
 if(m.some(Boolean)) console.log('swap',j,i,m.join(''))
}
rel.push(z,a,b)
assert.equal(update(),0)
// Change to the eight coordinates of StarLift.
const cw=word=>[...word].flatMap(c=>rep(marks[c.toLowerCase().charCodeAt()-97],c<'a'?4:1))
const next=ws=>ws.map((w,i)=>[...ws[(i+1)%5],...rep(w,4)])
const yy=next(marks),zz=next(yy),tt=next(zz)
const letters={x:v,y:yy[0],z:zz[0],t:tt[0]}
const vals=[star(2),star(3),cw('aBBCBBdcEBAeDaBcAeedeeCDbe'),
 ...['yxxz','yxyy','yxzx','yxt','zxz'].map(w=>[...w].map(c=>letters[c]).reduce(comm))]
const image=vals.map(w=>{
  const [g,r]=collect(w)
  assert.deepEqual(g,zero(14))
  return out.map(f=>r.reduce((s,x,i)=>mod(s+x*f[i]),0)).join('')
})
console.log('Eight coordinates',image)
assert.deepEqual(image,['010','001','000','300','300','400','300','400'])
const invisible=[1,0,1,3,4]
assert.equal(invisible.reduce((n,x,i)=>mod(n+x*Number(image[i+3][0])),0),2)
for(const [w,expected] of [['BAbaCBcbABaCbc','100'],['aBBCBBdccadAeD','200']]){
 const [g,r]=collect(cw(w))
 assert.deepEqual(g,zero(14))
 assert.equal(out.map(f=>r.reduce((s,x,i)=>mod(s+x*f[i]),0)).join(''),expected)
}
