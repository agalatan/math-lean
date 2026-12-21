// research/burnside-star/moments/Leading.mjs
// codex-2127 · #223. Centered lists and vertical data in Fifteen.md.
import assert from 'node:assert/strict'
const k=[0,1,2,3,4], mod=x=>(x%5+5)%5, inv=[0,1,3,2,4]
const counts=[k.map(()=>0),k.map(()=>0)]
function centered(rows=[],start=0){
 if(rows.length>=2){
  const [a,b,c,q]=[0,1,2,3].map(j=>mod(rows.reduce((z,[h,s])=>z+s*h**j,0)))
  if(!a&&b===1&&!c){
   counts[rows.length-2][q]++
   if(q===1||q===4)assert.equal(new Set(rows.map(r=>r[0])).size,2)
  }
 }
 if(rows.length<3)for(let i=start;i<20;i++)centered([...rows,[i>>2,i%4+1]],i)
}
centered()
assert.deepEqual(counts,[[0,1,0,0,1],[0,4,2,2,4]])
const targets=new Map()
for(const m of k.slice(1))for(const A of k)for(const C of k)for(const e of k){
 const D=-1-A+6*m*C, E=2-e+9*m*C*C
 const K=2*C*E-C*C*D, T=2*C*K-C*C*E
 const jx=(D*(e-2*C*A)+E*A)*inv[m], jy=(D*(2+2*C)-E)*inv[m]
 const mx=(E*(e-2*C*A)+K*A)*inv[m], my=(E*(2+2*C)-K)*inv[m]
 if(mod(jy+3)||mod(my+1-m))continue
 const key=[3+m,4+2*m*C,1+3*m*C*C,A-2,e,4+K,4+T,2+jx,m+mx].map(mod).join('')
 if(!targets.has(key))targets.set(key,[])
 targets.get(key).push([m,A,C,e])
}
assert.equal(targets.size,21)
const point=[], matches=[]
for(const h of k)for(const u of k)for(const s of k.slice(1)){
 const d=mod(-u+3*h*h)
 point.push([1,h,h*h,h**3,u,h*u,h*h*d,h**3*d,d*u,h*d*u].map(x=>mod(x*s)))
}
let total=0
function visit(a=Array(10).fill(0),j=0,r=[]){
 if(!a[0]){
  total++
  for(const param of targets.get(a.slice(1).join(''))??[])matches.push([param,r])
 }
 if(r.length<3)for(let i=j;i<100;i++)
   visit(a.map((x,j)=>mod(x+point[i][j])),i,[...r,[Math.floor(i/20),Math.floor(i/4)%5,i%4+1]])
}
visit()
assert.equal(total,33751)
assert.deepEqual(matches,[
 [[1,4,1,4],[[0,4,4],[4,0,4],[4,3,2]]],
 [[1,4,1,4],[[0,4,4],[4,2,4],[4,4,2]]]
])
console.log('Leading terms, 21 targets, 33751 vertical lists, two matches.')
