import assert from 'node:assert/strict'
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
const {mul,one,inv,a,h}=await import(pathToFileURL(resolve(process.argv[2],"research/burnside-pentagon/collect.mjs")))

// A binary vector in two copies of the left regular module.
// Coordinates are tagged by the copy and the HWW group element.
function plus(...ms) {
  const out=new Map()
  for (const m of ms) for(const [key,val] of m) {
    if(out.has(key))out.delete(key)
    else out.set(key,val)
  }
  return out
}
function coordinate(tag,g=one) {
  return [tag+g.join(''),[tag,g]]
}
function left(g,m) {
  return new Map(Array.from(m.values(),([t,k])=>coordinate(t,mul(g,k))))
}
const id=[one,new Map()]
const generator=(tag,g)=>[g,new Map([coordinate(tag),coordinate(tag,g)])]
const A=generator('a',a),B=generator('b',h)
const product=(...fs)=>fs.reduce(([g,m],[k,n])=>[mul(g,k),plus(m,left(g,n))],id)
const inverse=([g,m])=>[inv(g),left(inv(g),m)]
function power(f,k) {
  return k<0?power(inverse(f),-k):product(...Array(k).fill(f))
}
const act=(f,m)=>left(f[0],m)
function t(f) {
  const [g,m]=power(f,5)
  assert.deepEqual(g,one)
  return m
}
function H(p,y) {
  return product(power(y,3),inverse(p),power(y,2),inverse(p))
}
function eq(m,n) {
  assert.deepEqual([...m.keys()].sort(),[...n.keys()].sort())
}
const x=power(A,-2), v=power(B,-2), u=product(x,v)
eq(t(A),id[1])
eq(t(B),id[1])
const z=i=>product(power(u,i),x)
const e=i=>product(power(z(i),2),power(u,2))
const f=i=>product(power(z(i),2),power(product(z(i),u),2))
const q=i=>product(power(z(i),2),u)
function row(i) {
  const r=z(i),p=power(r,2), c=product(u,p,inverse(u),inverse(p)), w=H(p,u)
  eq(t(p),id[1])
  let L=id, outs=new Map(), ins=new Map()
  for (let j=0;j<5;j++) {
    const y=product(power(p,j),u), yy=product(p,y)
    const Q=product(p,y,p), l=product(Q,inverse(y),inverse(p))
    L=product(l,L)
    const out=t(product(power(y,2),p))
    const input=plus(t(y),act(product(power(y,3),inverse(p)),t(y)))
    const delta=plus(act(product(Q,inverse(y)),out),act(l,input))
    assert.deepEqual(H(p,yy),product([one,delta],l,H(p,y),inverse(l)))
    outs=plus(outs,act(product(power(c,-j),power(p,1-j)),out))
    ins=plus(ins,act(product(power(c,-j),power(p,-j)),input))
  }
  assert.deepEqual(L,power(c,5))
  const boundary=plus(t(c),act(w,t(c)))
  eq(plus(ins,outs),boundary)
  const Y=k=>product(power(r,2),power(product(power(r,k),u),2))
  const conj=(g,k)=>product(g,k,inverse(g))
  assert.deepEqual(Y(-3),conj(power(z(i-1),-2),inverse(f(i-1))))
  assert.deepEqual(Y(-2),conj(product(u,inverse(z(i-2))),inverse(e(i-2))))
  assert.deepEqual(Y(-1),conj(power(u,i),product(A,B)))
  assert.deepEqual(Y(0),e(i))
  assert.deepEqual(Y(1),f(i))
  assert.deepEqual(product(power(r,-2),u),conj(inverse(z(i-1)),inverse(q(i-1))))
  console.log(i,outs.size,ins.size,boundary.size)
}
for (let i=-2;i<=2;i++)row(i)
