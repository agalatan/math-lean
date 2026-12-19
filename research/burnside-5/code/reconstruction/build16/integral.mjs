// build16/integral.mjs
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
const N=2<<16
// The empty word has index 1. Appending X or Y appends a bit 0 or 1.
// Dense accumulators contain the constant. Sparse factors store only the
// augmentation, in increasing degree. Coefficients are unbounded BigInts.
const zero=()=>Array(N).fill(0n)
function unit(){const a=zero();a[1]=1n;return a}
function sparse(u){
  const parts=[]
  for(let size=2;size<N;size*=2){
    let idx=[],val=[]
    for(let i=0;i<size;i++)if(u[size+i]){idx.push(i);val.push(u[size+i])}
    if(idx.length)parts.push({size,idx,val})
  }
  return parts
}
const X=[{size:2,idx:[0],val:[1n]}], Y=[{size:2,idx:[1],val:[1n]}]
function add(a,h,c){
  if(c)for(const {size,idx,val} of h)
    for(let j=0;j<idx.length;j++)a[size+idx[j]]+=c*val[j]
}
// a <- a(1+h), or a <- a(1+h)^(-1) by triangular substitution.
// In the inverse case the already updated a is the unknown in a + ah.
function append(a,h,inverse=false){
  if(!h.length)return
  const stop=N/h[0].size
  for(let i=inverse?1:stop-1; i>0&&i<stop; i+=inverse?1:-1)if(a[i]){
    const c=inverse?-a[i]:a[i]
    for(const {size,idx,val} of h){
      const offset=i*size
      if(offset>=N)break
      for(let j=0;j<idx.length;j++)a[offset+idx[j]]+=c*val[j]
    }
  }
}
// a <- (1+h)^(-1) a, by substitution in increasing word length.
function leftInverse(a,h){
  if(!h.length)return
  for(let n=1;n*h[0].size<N;n*=2)for(let i=0;i<n;i++)if(a[n+i]){
    const c=a[n+i]
    for(const {size,idx,val} of h){
      if(n*size>=N)break
      for(let j=0;j<idx.length;j++)a[(size+idx[j])*n+i]-=c*val[j]
    }
  }
}
// Accumulate a product of two augmentations.
function cross(a,u,v,k=1n){
  for(const b of u)for(const c of v){
    if(b.size*c.size>=N)break
    for(let i=0;i<b.idx.length;i++){
      const offset=(b.size+b.idx[i])*c.size,w=k*b.val[i]
      for(let j=0;j<c.idx.length;j++)a[offset+c.idx[j]]+=w*c.val[j]
    }
  }
}
function commutator(u,v){
  if(!u.length||!v.length||u[0].size*v[0].size>=N)return []
  // [(1+u),(1+v)] - 1 = (1+u)^-1 (1+v)^-1 (uv-vu).
  const a=zero()
  cross(a,u,v)
  cross(a,v,u,-1n)
  leftInverse(a,v)
  leftInverse(a,u)
  return sparse(a)
}
function appendPower(a,h,k){
  if(!k||!h.length)return
  if(k===1n||k===-1n)return append(a,h,k===-1n)
  if(h[0].size*h[0].size>=N){
    // h^2 vanishes, but products of h with the previous prefix can remain.
    const stop=N/h[0].size
    for(let i=1;i<stop;i++)if(a[i]){
      const w=a[i]*k
      for(const {size,idx,val} of h){
        const offset=i*size
        if(offset>=N)break
        for(let j=0;j<idx.length;j++)a[offset+idx[j]]+=w*val[j]
      }
    }
    return
  }
  const b=zero()
  for(let m=1n,t=h,c=k;t.length&&c;m++){
    add(b,t,c)
    if(t[0].size*h[0].size>=N)break
    c=c*(k-m)/(m+1n)
    if(!c)break
    const e=zero()
    cross(e,t,h)
    t=sparse(e)
  }
  append(a,sparse(b))
}
const ly=w=>[...w].every((_,i)=>!i||w<w.slice(i))
const memo=new Map([['x',X],['y',Y]])
function B(w){
 if(memo.has(w))return memo.get(w)
 assert(/^[xy]+$/.test(w)&&ly(w))
 let i=1
 while(!ly(w.slice(i)))i++
 const a=commutator(B(w.slice(0,i)),B(w.slice(i)));if(w.length<15)memo.set(w,a);return a
}
function factor(r){
 const a=unit()
 for(const [w,k] of r)appendPower(a,B(w),BigInt(k))
 return sparse(a)
}
const args=process.argv.slice(2).filter(s=>!s.startsWith('--'))
const toy=process.argv.includes('--toy')
const tag=args[0]??'seed.json'
const data=JSON.parse(readFileSync(tag,'utf8'))
const {Z}=data
assert.equal(Z,toy?'':'YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx')
const roots=data.first??data.roots
const p=unit(),target=unit()
for(const ch of Z)append(target,ch.toLowerCase()==='x'?X:Y,ch==='X'||ch==='Y')
const seen=new Set()
function remember(){
 const key=p.slice(2,8192).join(',')
 if(seen.has(key))console.warn('some nonempty block is removable')
 seen.add(key)
}
remember()
for(const r of roots){appendPower(p,factor(r),5n);remember()}
if(data.first){
 const rest=target.slice()
 leftInverse(rest,sparse(p))
 for(let i=2;i<N;i++)assert.equal(rest[i]%5n,0n,`mod five mismatch at ${i}`)
 const q=unit(),last=[]
 for(let d=1;d<=16;d++){
  const err=rest.slice(),t=sparse(q)
  for(let j=0;j<5;j++)leftInverse(err,t)
  for(let i=1<<d;i<2<<d;i++){
   const k=err[i];if(!k)continue
   const w=i.toString(2).slice(1).replaceAll('0','x').replaceAll('1','y')
   if(!ly(w))continue
   assert.equal(k%5n,0n)
   if(d<=3)assert.equal(k%25n,0n,'Q must vanish modulo five through weight three, failed at '+w)
   last.push([w,String(k/5n)])
   const v=B(w)
   appendPower(q,v,k/5n)
   const {size,idx,val}=v[0]
   assert.equal(size,1<<d)
   for(let j=0;j<idx.length;j++)err[size+idx[j]]-=k*val[j]
  }
  assert(err.slice(2,2<<d).every(t=>!t))
  console.log('lifted through',d,'terms',last.length)
 }
 roots.push(last)
 appendPower(p,factor(last),5n);remember()
}

assert.deepEqual(p,target)
console.log(seen.size,'distinct prefixes already through degree 12')
console.log(roots.length,'fifth powers match all 131070 integral coefficients through degree 16')
if(data.first)writeFileSync(args[1]??('Product-16-'+roots.length+'.json'),JSON.stringify({Z,roots})+'\n')
