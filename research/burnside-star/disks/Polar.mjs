// research/burnside-star/disks/Polar.mjs
// codex-2127, author computation outside Lean. See Polar.md.
import assert from 'node:assert/strict'
import { lines, coords, amb, basis } from '../lifts/FullCubicLabels.mjs'
const mod=n=>(n%5+5)%5, inv=[0,1,3,2,4]
const F=[0,1,2,3,4], V=F.flatMap(u=>F.map(v=>[u,v]))
const P=[...F.map(t=>[1,t]),[0,1]]
const z=n=>Array(n).fill(0)
const high=([x,y,h,u,v])=>{
 const D=x*v-y*u+3*h*h, a=(!x&&!y)?h:0
 return [
  D*h*h*x,D*h*h*y,
  ...[x*x,x*y,y*y].flatMap(b=>[b*D*u,b*D*v]),
  D*h*h*h-3*a,
  D*h*x*u,D*h*x*v-a,D*h*y*u+a,D*h*y*v,
  D*D*u-(!x&&y?2*h*h:0),D*D*v+(!y&&x?2*h*h:0)
 ].map(mod)
}
export function column([x,y,h,u,v]){
 const zero=!x&&!y, c=zero?0:1, t=x?y:5
 const a=P.flatMap((_,i)=>[i===t?c:0,zero||i===t?h:0,...(zero||i===t?[u,v]:[0,0])])
 const b=[x**3,x*x*y,x*y*y,y**3].flatMap(m=>[m*h*h,m*h*u,m*h*v])
 return [...a,...b,...[x*x,x*y,y*y].map(m=>m*h**3),...high([x,y,h,u,v])].map(mod)
}
const span=[],columns=lines.map(column)
for(const v of columns){
 let r=v.slice()
 for(let i=0;i<54;i++)if(r[i]){
  if(!span[i]){span[i]=r.map(c=>mod(c*inv[r[i]]));break}
  const a=r[i]
  for(let j=i;j<54;j++)r[j]=mod(r[j]-a*span[i][j])
 }
}
assert.equal(span.filter(Boolean).length,54)
function check(row,ix){
 const acc=z(54)
 row.forEach((s,i)=>{if(s)columns[ix?ix[i]:i].forEach((a,j)=>acc[j]+=s*a)})
 assert(!acc.map(mod).some(Boolean))
}
assert.equal(basis.length+amb.length,727)
basis.forEach(r=>check(r))
amb.forEach(r=>check(r,coords))
console.log('54 independent moments vanish on every spanning row of the 727-space.')

// Multiplicity shapes up to four terms in one direction. Repeating (h,s) is allowed.
function heights(q,n,min=0,r=[]){
 if(r.length===n){
  if([0,4,0,q].every((v,i)=>mod(r.reduce((a,[h,s])=>a+s*h**i,0))===v))return [r]
  return []
 }
 let out=[]
 for(let a=min;a<20;a++)out.push(...heights(q,n,a,[...r,[a>>2,a%4+1]]))
 return out
}
const shapes=F.map(q=>[[],[],...([2,3,4].map(n=>heights(q,n)))])
assert.deepEqual(shapes.map(a=>a.map(b=>b.length).slice(2)),[[0,0,5],[1,4,20],[0,2,13],[0,2,13],[1,4,20]])
// The first two heights are chosen distinct. Solve the two vector equations for their cubic labels.
function parts(p,q,n,[r,s]){
 const choices=[]
 for(const sh of shapes[q][n]){
  let a=sh[0],j=sh.findIndex(([h])=>h!==a[0])
  assert(j>0)
  const b=sh[j], tail=sh.filter((_,i)=>i!==0&&i!==j)
  const w=[a,b,...tail]
  const f=(t,u)=>mod(inv[a[1]]*inv[mod(b[0]-a[0])]*(b[0]*t-u))
  for(let k=0;k<25**tail.length;k++){
   let x=-r,y=-s,X=0,Y=0
   const other=[]
   for(const [i,[h,t]] of tail.entries()){
    const [u,v]=V[Math.floor(k/25**i)%25]
    other.push([u,v])
    x-=t*u;y-=t*v;X-=t*h*u;Y-=t*h*v
   }
   const A=[f(x,X),f(y,Y)]
   const B=[mod((x-a[1]*A[0])*inv[b[1]]),mod((y-a[1]*A[1])*inv[b[1]])]
   const cubic=[A,B,...other], m=z(15)
   w.forEach(([h,t],i)=>high([...p,h,...cubic[i]]).forEach((a,j)=>m[j]+=t*a))
   choices.push(m.map(mod))
  }
 }
 return choices
}
const plus=(a,b)=>a.map((v,i)=>mod(v+b[i]))
function sums(lists){
 let a=[z(15)]
 for(const list of lists)a=a.flatMap(a=>list.map(b=>plus(a,b)))
 return a
}
const pack=(a,k)=>a.slice(0,k).reduce((x,y)=>5*x+y,0)
function checkSizes(form,ns){
 let flex=false,fixed=false
 for(const R of V){
  const lists=P.map((p,i)=>parts(p,form(...p),ns[i],R)).sort((a,b)=>b.length-a.length)
  const halves=[[],[]],sizes=[1,1]
  for(const list of lists){
   const i=+(sizes[0]>sizes[1])
   halves[i].push(list); sizes[i]*=list.length
  }
  const left=sums(halves[0])
  const first=new Set(left.map(a=>pack(a,13))),all=new Set(left.map(a=>pack(a,15)))
  const C=high([0,0,1,...R])
  for(const b of sums(halves[1])){
   const target=b.map((x,i)=>mod(-x-C[i]))
   if(first.has(pack(target,13)))flex=true
   if(all.has(pack(target,15)))fixed=true
  }
 }
 console.log(ns.join(' '),'allowing pure cubic labels',flex,'without them',fixed)
 return [flex,fixed]
}
const square=x=>mod(x*x), aniso=(x,y)=>mod(x*x+2*y*y)
assert.deepEqual(checkSizes(square,[4,2,2,2,2,4]),[false,false])
assert.deepEqual(checkSizes(aniso,[2,3,2,2,3,3]),[false,false])
assert.deepEqual(checkSizes(aniso,[3,3,2,2,3,3]),[false,false])
assert.deepEqual(checkSizes(aniso,[2,4,2,2,3,3]),[true,false])

// A vector attaining both minima. Each string records coefficient, x, y, z, u, v.
const min='110220 410330 311133 211234 311344 211413 212110 312440 213110 313440 214024 414201 414402 101014 201312 201431 100103 100012'
const target=z(781)
for(const t of min.split(' ')){
 const i=lines.findIndex(p=>p.join('')===t.slice(1))
 assert(i>=0&&!target[i])
 target[i]=+t[0]
}
check(target)
assert.equal(target.filter(Boolean).length,18)
assert.equal(target.slice(31).filter(Boolean).length,16)
assert.equal(mod(target.slice(6,31).reduce((a,b)=>a+b)),1)
console.log('18 labels, 16 with nonzero vector, Z0 = 1.')

// Types.md. Test every choice of the two finite directions.
for (let i=0;i<5;i++) for (let j=i+1;j<5;j++) {
  const row=z(781), types=new Set()
  function push(s,x,y,h,u,v){
    const w=[x,y,h,u,v].map(mod), id=lines.findIndex(p=>p.join('')===w.join(''))
    assert(id>=0 && !row[id])
    row[id]=mod(s)
    if(x||y)types.add([x,y,mod(x*v-y*u+3*h*h)].join(','))
  }
  for(const t of F)for(const h of [2,3]){
    const s=h===2?1:4
    if(t===i||t===j){
      const other=t===i?j:i, r=inv[mod(other-t)]
      for(const sign of [-1,1])push(3*s,1,t,h,sign*2*r,sign*2*r*other)
    }else push(s,1,t,h,0,0)
  }
  for(const h of F.slice(1))push(h**3,0,1,h,3*h*h,0)
  push(1,0,0,1,0,0)
  assert.equal(types.size,8)
  assert.equal(row.filter(Boolean).length,19)
  check(row)
}
console.log('Eight types, 19-label construction checked on all ten pairs.')
