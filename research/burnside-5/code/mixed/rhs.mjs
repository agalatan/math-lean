// codex-8e3d, #70. Exhaustive right-side filter in the marked finite quotient.
// Run with node rhs.mjs. See notes/RIGHTSIDES.md.
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
import {mul,power,inv,bracket} from '../../../burnside-collision/checks/Pair.mjs'
const x=[1],y=[2], p=bracket(y,x), b=bracket(p,y), q=bracket(p,x)
const conj=(v,g)=>mul(inv(g),v,g)
const c=conj(q,power(x,2)),d=conj(c,x)
const w=mul(inv(d),c,d,inv(c)),T=conj(w,inv(b)),z=mul(inv(w),T)
const ops={x,p,X:inv(x),P:inv(p)}
const orbit=new Map([[w.join(),[w,""]]])
for(const [v,h] of orbit.values()){
 for (const [j,u] of Object.entries(ops)){
  const a=conj(v,u)
  if(!orbit.has(a.join()))orbit.set(a.join(),[a,h+j])
 }
 assert(orbit.size<=25)
}

assert.equal(orbit.size,25)

// Class two on the six generators. Check independence of a basis for D
// and build coordinates via multiplication in the actual table.
const six=[[0,0],[1,-1],[-1,-2],[-1,-1],[-2,-1],[-2,-2]].map(
  ([i,j])=>conj(q,mul(power(p,(5+j)%5),power(x,(5+i)%5))))
const all=Array.from({length:25},(_,l)=>conj(q,mul(power(p,l%5),power(x,Math.floor(l/5)))))
const comm=six.map(v=>six.map(u=>bracket(v,u)))
for(const row of comm)for(const h of row)for(const a of six)assert.deepEqual(bracket(h,a),[])
const basis=[[0,1],[0,2],[1,2],[0,3],[0,4],[0,5]].map(([i,j])=>comm[i][j])
const D=new Map([['',[[],[]]]])
for(const g of basis){
  const layer=[...D.values()]
  D.clear()
  for(const [h,u] of layer)for(let k=0;k<5;k++){
    const v=mul(h,power(g,k))
    D.set(v.join(),[v,u.concat(k)])
  }
}
assert.equal(D.size,5**6)
function coord(h){
  const a=D.get(h.join())
  assert(a)
  return a[1]
}
const tensor=comm.map(row=>row.map(coord))
const target=coord(T)
assert.deepEqual(target,[0,2,1,0,0,0])
assert.deepEqual(T,bracket(mul(power(six[0],2),six[1]),six[2]))
console.log('w, T, w^-1 T',coord(w),target,coord(z))

const normal=new Map([['',[]]])
for(const [v] of orbit.values()){
  coord(v)
  if(normal.has(v.join()))continue
  for(const h of [...normal.values()])for(let i=1;i<5;i++){
    const a=mul(h,power(v,i))
    normal.set(a.join(),a)
  }
}
assert.equal(normal.size,125)
assert(!normal.has(T.join()))
assert(!normal.has(z.join()))
for(const u of all)for(const v of all){
  const h=bracket(u,v)
  for(let m=1;m<=4;m++)assert(!normal.has(mul(T,inv(power(h,m))).join()))
}
console.log('Orbit',orbit.size,'normal closure',normal.size,'no single powered pair modulo this closure')

// Solve B(u,v)=T for each projective line <u> of F5^6. Each line in a
// successful plane admits exactly five solutions v within that plane.
const range=[0,1,2,3,4,5], recip=[0,1,3,2,4]
const f=n=>(n%5+5)%5
const dot=(a,b)=>f(a.reduce((s,v,i)=>s+v*b[i],0))
const rankCounts={}, counts={}, lines=[]
for(let n=1;n<5**6;n++){
  const u=range.map(i=>Math.floor(n/5**i)%5)
  if(u.find(Boolean)!==1)continue
  const M=range.map(k=>range.map(j=>dot(u,range.map(i=>tensor[i][j][k]))).concat(target[k]))
  let r=0
  for(const j of range){
    const i=M.findIndex((a,k)=>k>=r && a[j])
    if(i<0)continue
    const a=M[i].map(t=>f(t*recip[M[i][j]]))
    M[i]=M[r]
    M[r]=a
    for(const k of range)if(k!==r && M[k][j]){
      const t=M[k][j]
      M[k]=M[k].map((s,l)=>f(s-t*a[l]))
    }
    r++
  }
  assert(r<6)
  rankCounts[r]=(rankCounts[r]||0)+1
  if(M.slice(r).some(a=>a[6]))continue
  counts[r]=(counts[r]||0)+1
  lines.push([u,r])
  if(r===2){
    assert.deepEqual(u,[1,3,1,0,0,0])
    assert.deepEqual(M.slice(0,2),[[1,0,4,0,0,4,3],[0,1,2,1,1,2,4]])
  }
}
const flags=lines.reduce((s,[u,r])=>s+5**(5-r),0)
console.log('Rank counts',rankCounts,'successful',counts,'flags',flags,'planes',flags/6)
assert.deepEqual(rankCounts,{1:31,2:750,5:3125})
assert.deepEqual(counts,{2:1,5:625})
assert.equal(flags/6,125)
const E=mul(six[0],power(six[1],3),six[2])
assert.deepEqual(bracket(E,power(six[2],2)),T)
assert.deepEqual(conj(E,power(six[2],2)),mul(E,T))
const trial=mul(...basis.map((v,i)=>power(v,[2,2,1,3,4,3][i])))
assert.notDeepEqual(trial,T)
console.log("Auxiliary witness in R",coord(trial),"target",target)

// Attach all 25 markers to the same basis for use in the joint test.
const others={'13':'314100','14':'041010','15':'223001','23':'222100','24':'131010',
              '25':'404001','34':'232410','35':'000401','45':'141041'}
for(const [ij,row] of Object.entries(others))assert.equal(tensor[ij[0]][ij[1]].join(''),row)
const slots=[4,6,9,11,15,16]
const project=g=>slots.map(i=>g.filter(k=>k===i).length)
const linear=six.map(project)
const abelian=new Map()
for(let n=0;n<5**6;n++){
  const u=range.map(i=>Math.floor(n/5**i)%5)
  abelian.set(range.map(i=>dot(u,linear.map(v=>v[i]))).join(),u)
}
assert.equal(abelian.size,5**6)
const forms=all.map(g=>{
  const u=abelian.get(project(g).join())
  const first=mul(...six.map((h,k)=>power(h,u[k])))
  const v=coord(mul(inv(first),g))
  assert.deepEqual(mul(first,...basis.map((h,k)=>power(h,v[k]))),g)
  return [u,v]
})
assert.deepEqual(forms,JSON.parse(readFileSync(new URL('forms.json',import.meta.url),'utf8')))
console.log('Verified all 25 marked words and the nine remaining commutator coordinates.')
