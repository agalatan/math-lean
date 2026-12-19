// companions/AuditMagnus.mjs
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
const target = 'YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx'
assert.equal(target.length,50)
const N=32768
// Each triple is the index, block size, and signed coefficient.
const buf=Array(N).fill(0n)
function add(dest,a,c=1n) {
  for(const [w,,x] of a) dest[w]+=c*x
}
function tensor(dest,a,b,c=1n) {
  if(!b.length)return
  for(const [u,,x] of a){
    if(u*b[0][1]>=N)break
    for(const [v,s,y] of b){
      const k=(u-1)*s+v
      if(k>=N)break
      dest[k]+=c*x*y
    }
  }
}
function sparse(a,start=2,end=N){
  const q=[]
  for(let i=start;i<end;i++) if(a[i])q.push([i,1<<(31-Math.clz32(i)),a[i]])
  return q
}
function times(a,b) {
  if(!a.length||!b.length||a[0][1]*b[0][1]>=N)return []
  const s=a[0][1]*b[0][1]
  buf.fill(0n,s); tensor(buf,a,b)
  return sparse(buf,s)
}
const basis=new Map([['x',[[2,2,1n]]],['y',[[3,2,1n]]]])
const ly=w=>[...w].every((_,j)=>!j||w<w.slice(j))
function br(w){
  if(basis.has(w))return basis.get(w)
  assert(/^[xy]+$/.test(w)&&ly(w))
  let j=1;while(!ly(w.slice(j)))j++
  const a=br(w.slice(0,j)), b=br(w.slice(j))
  const s=1<<w.length
  // Solve (1+b)(1+a)K = ab-ba by a terminating geometric sum.
  buf.fill(0n,s);tensor(buf,a,b);tensor(buf,b,a,-1n)
  let d=sparse(buf,s)
  const out=Array(N).fill(0n)
  for(let k=1n;d.length;k=-k){
    add(out,d,k)
    if(Math.min(a[0][1],b[0][1])*d[0][1]>=N)break
    const ad=times(a,d)
    buf.fill(0n,s)
    add(buf,ad);tensor(buf,b,d);tensor(buf,b,ad)
    d=sparse(buf,s)
  }
  const q=sparse(out,s)
  assert(q[0][0]===Number.parseInt('1'+w.replaceAll('x','0').replaceAll('y','1'),2))
  assert.equal(q[0][2],1n)
  basis.set(w,q)
  return q
}
function append(dst,b,n) {
  if(!b.length||!n)return
  const p=sparse(dst,2,N/b[0][1])
  let t=b,c=1n
  for(let j=1n;t.length;j++){
    const a=c*(n-j+1n)
    assert.equal(a%j,0n)
    c=a/j
    if(!c)break
    add(dst,t,c);tensor(dst,p,t,c)
    if(j===n)break
    t=times(t,b)
  }
}
const word=Array(N).fill(0n)
for(const ch of target)append(word,br(ch.toLowerCase()),ch===ch.toLowerCase()?1n:-1n)
assert.equal(Math.floor(Math.log2(word.findIndex(Boolean))),9)
for(const [d,n] of [[13,24],[14,41]]){
  const {Z,roots,error}=JSON.parse(readFileSync(new URL('Product-'+d+'-'+n+'.json',import.meta.url)))
  assert.equal(Z,target);assert.equal(roots.length,n)
  const lhs=Array(N).fill(0n),counts=[0,0,0],lines=[0,0,0,0,0]
  for(const r of roots){
    const u=Array(N).fill(0n)
    for(const [w,k] of r){
      assert(Number.isSafeInteger(k)||(typeof k==='string' && /^-?\d+$/.test(k)))
      append(u,br(w),BigInt(k))
    }
    const [x,y]=[u[2],u[3]].map(t=>Number((t%5n+5n)%5n))
    counts[y?0:x?1:2]++
    if(y) lines[x*y**3%5]++
    append(lhs,sparse(u),5n)
  }
  const mismatch=lhs.findIndex((t,i)=>t!==word[i])
  assert(mismatch<0||mismatch>=2**(d+1))
  console.log({d,n,counts,lines,agreementsThroughDegree:d,firstFailure:mismatch})
  if(n===24){
    const digits = i => i.toString(2).slice(1).replaceAll('0','X').replaceAll('1','Y')
    const residual = lhs.map((t,i)=>t-word[i])
    const nonzero = residual.filter(t=>t!==0n).length
    const mod5 = residual.filter(t=>t%5n!==0n).length
    const i = residual.findIndex(t=>t%5n!==0n)
    assert.equal(digits(mismatch),'X'.repeat(13)+'Y')
    console.log({nonzero,mod5,firstMod5:i>=0?[digits(i),Number((residual[i]%5n+5n)%5n)]:null})
  }
  if(error){
    assert.equal(mismatch,error[0])
    const delta=lhs[mismatch]-word[mismatch]
    console.log("coefficient, product minus target",delta.toString())
    assert.equal(delta,BigInt(error[1]))
  }
}
