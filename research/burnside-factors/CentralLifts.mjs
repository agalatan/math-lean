// codex-8e3d, #417. Linear algebra for the first central lifts.
import assert from 'node:assert/strict'
import {mul,inv,pow,bracket as comm,one} from '../burnside-pentagon/collect.mjs'
import {v,W,D} from './FifthCharacter.mjs'
const k=[0,1,2,3,4],mod=n=>(n%5+5)%5
const tags=k.flatMap(i=>k.map(j=>10*i+j)),deg=t=>Math.floor(t/10)+t%10
const b=[0,1,10,2,11,20,12,21]
const pairs=b.flatMap((x,i)=>b.slice(i+1).map(y=>[x,y]))
const small=pairs.filter(([x,y])=>deg(x)+deg(y)<3)
const large=pairs.filter(([x,y])=>deg(x)+deg(y)>=3)
const inv5=[0,1,3,2,4]
const zero=Array(53).fill(0)
const e=i=>zero.map((_,j)=>+(i===j))
const add=(x,y,n=1)=>x.map((a,i)=>mod(a+n*y[i]))
const scale=(a,x)=>x.map(v=>mod(a*v))
function reduce(x,piv){
  for(let i=0;i<53;i++)if(x[i]&&piv[i])x=add(x,piv[i],-x[i])
  return x
}
function span(rows){
  const piv=[]
  for(const x of rows){
    const y=reduce(x,piv),i=y.findIndex(Boolean)
    if(i>=0)piv[i]=scale(inv5[y[i]],y)
  }
  return piv.filter(Boolean)
}
const choose=(n,i)=>i===0?1:n===0?0:choose(n-1,i-1)+choose(n-1,i)
const coord=tags.map(t=>{
  const c=s=>choose(Math.floor(t/10),Math.floor(s/10))*choose(t%10,s%10)
  return b.map(s=>mod(c(s)+(s===12?1:s===21?2:0)*c(30)))
})
function project(x){
  const v=Array(8).fill(0)
  for(let i=0;i<25;i++)if(x[i])for(let j=0;j<8;j++)v[j]=mod(v[j]+x[i]*coord[i][j])
  return v
}
function wedge(x,y){
  const u=project(x),v=project(y),z=zero.slice()
  pairs.forEach(([s,t],h)=>{
    const i=b.indexOf(s),j=b.indexOf(t)
    z[25+h]=mod(u[i]*v[j]-u[j]*v[i])
  })
  return z
}
const times=(x,y)=>add(add(x,y),wedge(x,y),3)
const neg=x=>scale(-1,x)
const prod=xs=>xs.reduce(times,zero)
const conjugate=(x,y)=>add(y,wedge(x,y))
const G=(i,j)=>e(mod(i)*5+mod(j))
const grid=f=>Object.fromEntries(tags.map(t=>[t,f(Math.floor(t/10),t%10)]))
const expand=(n,f,times,inv)=>n?times(expand(n-1,j=>f(j+1),times,inv),inv(expand(n-1,f,times,inv))):f(0)
function marks(g,times,inv){
  return grid((i,j)=>expand(i,x=>expand(j,y=>g(x,y),times,inv),times,inv))
}
const m=marks(G,times,neg)
for(let i=0;i<8;i++)assert.deepEqual(project(m[b[i]]),e(i).slice(0,8))
const R=marks((i,j)=>{
  const d=mul(pow(v,j),D[0],pow(v,mod(-j)))
  return mul(pow(W[0],i),d,pow(W[0],mod(-i)))
},mul,inv)
const low=small.map(([s,t])=>comm(R[s],R[t]))
for(const [s,t] of large)assert.deepEqual(comm(R[s],R[t]),one)
const bank=new Map()
for(let n=0;n<5**6;n++){
  const powers=low.map((_,i)=>Math.floor(n/5**i)%5)
  bank.set(mul(one,...low.map((x,i)=>pow(x,powers[i]))).join(),powers)
}
assert.equal(bank.size,5**6)
const tail=tags.filter(t=>!b.includes(t))
const correction=Object.fromEntries(tail.map(t=>{
  const z=t===30?mul(R[t],inv(R[12]),pow(R[21],3)):R[t]
  const a=bank.get(z.join())
  assert(a)
  return [t,a]
}))
function kernel(g){
  const a=marks(g,times,neg)
  const bracket=([i,j])=>wedge(a[i],a[j])
  const lifts=tail.map(t=>{
    let x=t===30?prod([a[t],neg(a[12]),scale(3,a[21])]):a[t]
    return small.reduce((y,p,i)=>add(y,bracket(p),-correction[t][i]),x)
  })
  return lifts.concat(large.map(bracket))
}
const K=kernel(G)
assert.equal(span(K).length,39)
for(const v of K)assert(!project(v).some(Boolean))
const P=(i,j)=>G(i+1,j)
const T=(i,j)=>conjugate(prod(k.slice(0,i).map(a=>G(a,0))),G(i,j+1))
const rho=(i,j)=>{
  const d=prod(k.slice(0,mod(-j-1)).reverse().map(l=>G(-i-1,l)))
  return conjugate(neg(d),G(-i-1,-j-1))
}
const norms=k.flatMap(i=>[prod(k.map(j=>G(j,i))),prod(k.map(j=>G(j,i)).reverse()),
  prod(k.map(j=>G(i,j))),prod(k.map(j=>G(i,j)).reverse())])
const brackets=K.slice(tail.length)
const S=prod(k.flatMap(i=>k.slice(0,2*i%5).reverse().map(j=>G(i,j))))
assert.equal(span([...K,S]).length,39)

// P,T,rho act on the 25 marks, then on their 28 independent brackets.
const maps=[P,T,rho].map(g=>{
  const a=marks(g,times,neg),images=tags.map(t=>g(Math.floor(t/10),t%10)).concat(pairs.map(([i,j])=>wedge(a[i],a[j])))
  return v=>v.reduce((z,n,i)=>n?add(z,images[i],n):z,zero)
})
const rank=xs=>span(xs).length
for(const f of maps){
  for(const i of tags.keys())for(let j=0;j<i;j++)
    assert.deepEqual(f(wedge(e(i),e(j))),wedge(f(e(i)),f(e(j))))
  assert.equal(rank(K.concat(K.map(f))),39)
}
const action=xs=>span(xs.flatMap(x=>maps.slice(0,2).map(f=>add(f(x),x,-1))))
const even=x=>add(x,maps[2](x)),odd=x=>add(x,maps[2](x),-1)
const dK=action(K),ddK=action(dK),dB=action(brackets)
const N=norms.concat(action(ddK))
assert.equal(rank(K.concat(norms)),39)
assert.equal(rank(N),22)
assert.equal(rank(N.concat(action(dB),dB.map(odd))),22)
const barrier=norms.concat(ddK,dK.map(odd))
assert.equal(rank(barrier.concat(dB))-rank(barrier),1)
const Q=norms.concat(dK)
assert.equal(rank(Q),32)
assert.equal(rank(Q.concat(brackets)),36)
assert.equal(rank(Q.concat(brackets.map(even))),32)
const relations=Q.concat(K.map(even))
const basic=[0,1,3,8].map(i=>brackets[i]).concat([S,K[0]])
assert.deepEqual([0,1,3,8].map(i=>large[i]),[[0,12],[0,21],[1,11],[10,11]])
assert.equal(tail[0],3)
assert.equal(rank(relations),33)
assert.equal(rank(relations.concat(basic)),39)
console.log('Second differences and odd first differences vanish. Four possible bracket directions.')

// Coefficients in order x,y,z,d,h,e. Check the entire six-coordinate table.
const table=[
  [1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],
  [0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]
const check=(v,c=Array(6).fill(0))=>{
  const diff=basic.reduce((x,g,i)=>add(x,g,-c[i]),v)
  assert.equal(rank(relations.concat([diff])),33)
}
check(S,table[4])
const entries={
  '0,12':table[0], '0,21':table[1], '1,11':table[2], '10,11':table[3],
  '1,20':[1,1,4,0,0,0], '10,2':[0,2,1,0,0,0], '10,20':[1,2,0,0,0,0]
}
large.forEach((p,i)=>check(brackets[i],entries[p.join()]))
const lifts={3:table[5],13:[1,2,1,0,0,0],22:[1,1,3,3,0,0],
  30:[2,3,0,2,2,3],31:[1,3,1,2,0,0],32:[1,4,1,2,0,0]}
tail.forEach((t,i)=>check(K[i],lifts[t]))
// Replace the kernel rows by raw marks, after discarding the low
// brackets and specifying central coordinate zero on the eight basis marks.
const basis=relations.concat(small.map(([i,j])=>wedge(m[i],m[j])),b.map(t=>m[t]))
assert.equal(rank(basis),47)
assert.equal(rank(basis.concat(basic)),53)
for(const t of tail){
  const c=lifts[t]??Array(6).fill(0)
  assert.equal(rank(basis.concat([basic.reduce((x,g,i)=>add(x,g,-c[i]),m[t])])),47)
}
console.log('All 25 central coordinates and 28 alternating entries checked.')
