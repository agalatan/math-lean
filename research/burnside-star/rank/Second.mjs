// research/burnside-star/rank/Second.mjs
// codex-2127 · task #195 · external to Lean. See Second.md.
import assert from 'node:assert/strict'
const zero=n=>Array(n).fill(0)
const mod=x=>(x%25+25)%25
const add=(x,y,n=1)=>x.map((a,i)=>mod(a+n*y[i]))
const scale=(x,n)=>x.map(a=>mod(n*a))
const dot=(x,y)=>x.reduce((s,a,i)=>s+a*y[i],0)
const tensor=(x,y)=>x.flatMap(a=>y.map(b=>a*b))
const bracket=(x,y)=>add(tensor(x,y),tensor(y,x),-1)
const pairs=(X,Y)=>X.flatMap(x=>Y.map(y=>bracket(x,y)))
const V=Array.from({length:4},(_,i)=>zero(4).map((_,j)=>Number(i===j)))
const images=[...V.slice(1),[24,24,24,24]]
function shift(x){
  if(x.length===4)return x.reduce((s,a,i)=>add(s,images[i],a),zero(4))
  const n=x.length/4
  let z=zero(x.length)
  for(let i=0;i<4;i++)z=add(z,tensor(images[i],shift(x.slice(i*n,(i+1)*n))))
  return z
}
const delta=x=>add(shift(x),x,-1)
function reduce(B,x){
  x=x.map(a=>a%5)
  for(let j=0;j<x.length;j++)if(x[j]&&B[j]){
    const f=5-x[j]
    for(let k=j;k<x.length;k++)x[k]=(x[k]+f*B[j][k])%5
  }
  return x
}
function span(rows){
  const B=[]
  for(const row of rows){
    const x=reduce(B,row),j=x.findIndex(Boolean)
    if(j>=0)B[j]=x.map(a=>a*[0,1,3,2,4][x[j]]%5)
  }
  return B
}
const basis=rows=>span(rows).filter(Boolean)
const [a0,a1,a2,a3]=V
const C=[add(add(bracket(a0,a1),bracket(a0,a3)),bracket(a2,a3)),
         add(add(bracket(a0,a2),bracket(a1,a2)),bracket(a1,a3))]
const L2=basis(pairs(V,V)), L3=basis(pairs(V,L2))
const f=y=>dot([1,2,3,1,22,21],[1,2,3,6,7,11].map(i=>y[i]))%25
assert.equal(basis(L2.map(delta)).length,4)
for(const c of C){assert(!delta(c).some(Boolean));assert.equal(f(c),0)}
const D=span(pairs(V,C))
const J=basis(L3.map(z=>reduce(D,delta(z)).concat(z))).filter(r=>!r.slice(0,64).some(Boolean)).map(r=>r.slice(64))
assert.equal(J.length,12)
const row=zero(320)
for(const [i,t] of [[2,1],[5,4],[13,1],[66,3],[67,1],[70,1],[73,1],[74,4],
  [75,3],[77,3],[78,4],[79,3],[83,4],[85,1],[86,1],[89,4],[93,2],[94,4],
  [101,2],[102,4],[103,3],[105,4],[109,3],[118,4],[121,1],[125,3],[126,1],
  [150,3],[155,3],[158,4]])row[i]=t
for(const x of pairs(V,C))assert.equal(dot(row.slice(0,64),x)%5,0)
for(const x of pairs(V,J).concat(pairs(L2,C)))assert.equal(dot(row.slice(64),x)%5,0)
const phi=[64,256].map((n,k)=>{
  const r=row.slice(k*64,k*64+n)
  return zero(n).map((_,i)=>dot(r,delta(zero(n).map((_,j)=>Number(i===j))))%5)
})
// Lie elements are arrays of homogeneous tensors of degrees 1 through 4.
const nil=[4,16,64,256].map(zero)
const linear=x=>[x,...nil.slice(1)]
const sum=(u,v,n=1)=>u.map((x,i)=>add(x,v[i],n))
function lie(u,v){
  const z=nil.map(x=>zero(x.length))
  for(let i=0;i<3;i++)if(u[i].some(Boolean))
    for(let j=0;i+j<3;j++)if(v[j].some(Boolean))
      z[i+j+1]=add(z[i+j+1],bracket(u[i],v[j]))
  return z
}
function chi([,y,z,t]){
  assert.equal(f(y)%5,0)
  return (f(y)/5+dot(phi[0],z)+dot(phi[1],t))%5
}
function bch(x,y){
  const c=lie(x,y),p=lie(x,c)
  // 1/2 = 13, 1/12 = 23, -1/24 = 1 modulo 25.
  return sum(sum(sum(sum(x,y),c,13),sum(p,lie(y,c),-1),23),lie(y,p))
}
function action(x,r){
  for(let j=0;j<mod(r)%5;j++)x=x.map(shift)
  return x
}
const one=[nil,0]
const mul=([x,r],[y,s])=>[bch(x,action(y,r)),mod(r+s)%5]
const product=(...args)=>args.reduce(mul,one)
const inv=([x,r])=>[action(sum(nil,x,-1),-r),mod(-r)%5]
const pow=(g,n)=>Array(Math.abs(n)).fill(n<0?inv(g):g).reduce(mul,one)
const ad=(g,h)=>product(g,h,inv(g))
const com=(g,h)=>product(inv(g),inv(h),g,h)
const log=([x,r])=>{assert.equal(r,0);return x}
const two=x=>x*(x-1)/2,three=x=>two(x)*(x-2)/3
const lower=[[2,0,2,1,2,1],[1,4,2,1,0,4],[0,1,2,1,3,2],[3,1,2,1,1,0],[4,4,2,1,4,3]]
for(let d=0;d<5;d++){
  const a=[linear(a0),mod(-d)%5],b=[nil,1]
  const g=com(b,a)
  assert.deepEqual([g,com(g,a),com(g,b)].map(h=>f(log(h)[1])%5),[2,4,0])
  const c=ad(inv(a),b),l=ad(a,b)
  const v=zero(5).map((_,i)=>product(pow(c,-i),pow(b,-i),l,pow(b,i-1),pow(c,i+1)))
  const marks=[]
  for(let j=0;j<5;j++)for(let i=1;i<=3;i++){
    const m=log(ad(pow(v[0],j),mul(v[i],inv(v[0]))))
    marks.push(m)
    for(const k of [[1,1,1,1],[0,1,2,3]])assert.equal(dot(k,m[0])%5,0)
    const low=dot(lower[d],[i,i*j,i*two(j),two(i),two(i)*j,three(i)])
    assert.equal(chi(m),mod(low-i*three(j)+j*three(i)-two(i)*two(j))%5)
  }
  const doubles=marks.flatMap((m,i)=>marks.slice(i+1).map(n=>lie(m,n)))
  for(const h of doubles){
    assert.equal(chi(h),0)
    for(const m of marks)assert.equal(chi(lie(m,h)),0)
  }
  // Brackets of length four only see the first components modulo five.
  const R=[[1,23,1,0],[1,22,3,24]].map(linear)
  for(const m of R)for(const n of R)assert.equal(chi(lie(m,lie(n,lie(...R)))),0)
  const star=(j,h=0)=>product(...v.map((_,i)=>v[(h+i*j)%5]))
  const y=com(inv(v[0]),com(inv(v[0]),product(v[0],v[2],pow(v[1],-2))))
  const omega=product(star(2,1),inv(star(3,2)),star(2,2))
  const data=[star(1),star(4),star(2),star(3),y,omega].map(g=>chi(log(g)))
  assert.deepEqual(data,[0,0,1,3,3,4])
  console.log('slope',d,'chi on S1 S4 S2 S3 Y Omega',data)
}
