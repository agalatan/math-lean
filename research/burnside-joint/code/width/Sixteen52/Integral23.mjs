// Integral23.mjs
// Check a list of free-group roots over Z, or compute its last root.
// Node.js only. No finite group table or mod-five linear algebra is used.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'

const build=process.argv[2]==='--build'
const data=JSON.parse(readFileSync(process.argv[build?3:2],'utf8'))
const {degree,pairs,roots}=data
assert([10,11].includes(degree))
const cap=2<<degree
// Index binary 1w encodes a word. We store the augmentation part.
const empty=()=>Array(cap).fill(0n)
const width=Array.from({length:cap},(_,i)=>1<<(31-Math.clz32(i)))
function mul(a,b){
  const c=a.map((t,i)=>t+b[i])
  for(let i=2;i<cap/2;i++)if(a[i])
    for(let j=2;i*width[j]<cap;j++)if(b[j])
      c[(i-1)*width[j]+j]+=a[i]*b[j]
  return c
}
function inverse(a){
  const b=a.map(t=>-t)
  for(let i=2;i<cap/2;i++)if(b[i])
    for(let j=2;i*width[j]<cap;j++)if(a[j])
      b[(i-1)*width[j]+j]-=b[i]*a[j]
  return b
}
function power(a,e){
  if(e<0n)return power(inverse(a),-e)
  let r=empty()
  while(e>0n){
    if(e&1n)r=mul(r,a)
    e>>=1n
    if(e)a=mul(a,a)
  }
  return r
}
function mag(w){
  assert(/^[xXyY]+$/.test(w))
  const a=empty()
  a[1]=1n
  for(const c of w){
    const t=Number(c.toLowerCase()==='y')
    if(c==='x'||c==='y'){
      for(let j=cap/2-1;j>=1;j--)a[2*j+t]+=a[j]
    }else{
      for(let j=1;j<cap/2;j++)a[2*j+t]-=a[j]
    }
  }
  a[1]=0n
  return a
}
const comm=(a,b)=>mul(mul(inverse(a),inverse(b)),mul(a,b))
const x=mag('x'), y=mag('y'), v=mul(mul(inverse(y),x),y)
const d=mul(mul(x,v),mul(inverse(x),inverse(v)))
const target=comm(comm(comm(x,d),d),d)
const p=mag('YxyxYXyXYxyxYXyXYxy')
const cyclic=mag('XYXyxxYxyXYXyXYxyxxYXyXYxyXYXyxYxyxYXyXXYxyxYXyxYxyX')
assert.deepEqual(mul(mul(inverse(p),target),p),cyclic)

const lyn=w=>[...w].every((_,j)=>!j||w<w.slice(j))
const table=new Map([['x',x],['y',y]])
function basis(w){
  if(table.has(w))return table.get(w)
  assert(lyn(w)&&/^[xy]+$/.test(w)&&w.length>1)
  let j=1
  while(!lyn(w.slice(j)))j++
  const z=comm(basis(w.slice(0,j)),basis(w.slice(j)))
  table.set(w,z)
  return z
}
function append(a,terms){
  for(const [w,e] of Object.entries(terms)){
    const b=w==='xxxxx'||w==='yyyyy'?mag(w):basis(w)
    a=mul(a,power(b,BigInt(e)))
  }
  return a
}
let prefix=empty()
if(pairs){
  for(const [s,left,right,k=1] of pairs){
    const A=append(mag(s),left), B=append(mag(s),right)
    prefix=mul(prefix,mul(power(A,5n*BigInt(k)),power(B,-5n*BigInt(k))))
  }
}else{
  for(const w of roots)prefix=mul(prefix,power(mag(w),5n))
}
const remainder=mul(inverse(prefix),target)
assert(remainder.every(t=>t%5n===0n))
let last=data.last
if(build){
  // At degree j multiplying a partial root by a j-fold commutator
  // changes its fifth power at that degree by five times the initial form.
  last={}
  let partial=empty()
  for(let j=1;j<=degree;j++){
    const cur=power(partial,5n),error=remainder.map((t,i)=>t-cur[i])
    const stop=2<<j
    for(let i=1<<j;i<stop;i++){
      if(error[i]===0n)continue
      const w=i.toString(2).slice(1).replaceAll('0','x').replaceAll('1','y')
      assert(lyn(w),w)
      const z=basis(w)
      assert.equal(z[i],1n)
      assert.equal(error[i]%5n,0n)
      const k=error[i]/5n
      last[w]=String(k)
      partial=mul(partial,power(z,k))
      for(let r=i;r<stop;r++)error[r]-=5n*k*z[r]
    }
    assert(error.slice(0,stop).every(t=>!t))
  }
}
const finalRoot=append(empty(),last)
if(degree===10){
  const first=finalRoot.slice(2,16).map(n=>Number((n%5n+5n)%5n))
  assert.deepEqual(first,[0,0, 0,0,0,0, 0,1,3,0,1,0,0,0])
}
assert.deepEqual(power(finalRoot,5n),remainder)
const product=mul(prefix,power(finalRoot,5n))
assert.deepEqual(product,target)
assert.deepEqual(mul(mul(inverse(p),product),p),cyclic)
const count=(pairs?2*pairs.length:roots.length)+1
assert.equal(count,degree===10?15:23)
if(build)writeFileSync(process.argv[4],JSON.stringify({...data,last},null,2)+'\n')
console.log('PASS over Z. Degree',degree,'fifth powers',count,'coefficients including unit',cap-1,'last-root terms',Object.keys(last).length)
