// research/burnside-star/moments/Third.mjs
// codex-2127 · #223. Exact checks for Third.md, external to Lean.
import assert from 'node:assert/strict'
const w='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
assert.equal(w.length,42)
const mod=x=>(x%5+5)%5
// Homogeneous tensors, indexed by binary strings with 0=X, 1=Y.
const mul=(a,b)=>a.flatMap(x=>b.map(y=>x*y%5))
const add=(a,b,s=1)=>a.map((x,i)=>mod(x+s*b[i]))
const bracket=(a,b)=>add(mul(a,b),mul(b,a),-1)
const X=[1,0],Y=[0,1],C=bracket(Y,X),D=bracket(C,X),E=bracket(C,Y)
const G=[bracket(D,X),bracket(D,Y),bracket(E,Y)]
assert.deepEqual(G[1],bracket(E,X))
const directions=[X,[1,1],[1,2],[1,3],[1,4],Y]

// Coefficients of P(Z) = exp(Z) through degree four and its actual inverse.
const P=[1,1,3,1,4,0,0,0,0]
const Q=[1]
for(let i=1;i<=8;i++){
 let a=0
 for(let j=1;j<=i;j++)a+=P[j]*Q[i-j]
 Q.push(mod(-a))
}
function expansion(word){
 const grades=Array.from({length:9},(_,i)=>Array(2**i).fill(0))
 grades[0][0]=1
 for(const c of word){
  const u=c.toLowerCase(),f=c===u?P:Q
  for(let n=8;n>0;n--)for(let j=1;j<=n;j++)if(f[j]){
   const k=2**j,end=u==='a'?0:k-1
   grades[n-j].forEach((a,i)=>{
    const l=i*k+end
    grades[n][l]=mod(grades[n][l]+a*f[j])
   })
  }
 }
 return grades
}
const target=expansion(w)
assert(target.slice(1,6).flat().every(x=>x===0))

// Here repeated factors share their array reference. Sum the distinct orders.
function sym(...factors){
 if(!factors.length)return [1]
 let v
 for(const a of new Set(factors)){
  const rest=factors.slice()
  rest.splice(rest.indexOf(a),1)
  const term=mul(a,sym(...rest))
  v=v?add(v,term):term
 }
 return v
}
const pairs=[['00001110','00010110'],['00110101','00101101'],['10001111','10010111']]
const read=v=>pairs.map(pair=>pair.map(i=>v[parseInt(i,2)]))
const tensor=v=>read(v).map(([a,b])=>mod(3*(a-b)))
assert.deepEqual(read(target[8]),[[0,0],[0,0],[1,2]])
assert.deepEqual(tensor(target[8]),[0,0,2])
for(const T of directions){
 const [x,y]=T
 const types=[...G.map(g=>sym(T,T,T,T,g)),sym(T,T,C,C,C),sym(T,T,T,C,D),sym(T,T,T,C,E)]
 const scalar=[y*y,-x*y,x*x,2,-y,x]
 types.forEach((v,i)=>assert.deepEqual(tensor(v),[x*x,x*y,y*y].map(t=>mod(t*scalar[i]))))
}
console.log('Degree eight: 108 tensor entries verified. J2 gives (0,0,2).')

function rank(rows){
 const pivots=[]
 for(let row of rows){
  for(let i=0;i<row.length;i++)if(row[i]){
   if(!pivots[i]){
    const f=[0,1,3,2,4][row[i]]
    pivots[i]=row.map(x=>x*f%5)
    break
   }
   row=add(row,pivots[i],-row[i])
  }
 }
 return pivots.filter(Boolean).length
}
const five=directions.map(T=>mul(mul(T,T),mul(T,mul(T,T))))
const six=directions.map(T=>sym(T,T,T,T,C))
assert.equal(rank(five),6)
assert.equal(rank(six),5)
assert(six.reduce((u,v)=>add(u,v)).every(x=>x===0))
assert.deepEqual(target[6],six.at(-1).map(x=>mod(-2*x)))
let x=0,y=0,yx=0
for(const c of w){
 if(c==='a'||c==='A'){
  const dx=c==='a'?1:-1
  yx+=y*dx
  x+=dx
 }else y+=c==='b'?1:-1
}
assert.deepEqual([x,y,yx],[0,0,-10])
console.log('Ranks in degrees five and six: 6, 5. Integral YX coefficient:',yx)

// Minimal lengths in the eight class-four orbits, allowing nonzero powers.
const {density}=await import('../disks/Walk.mjs')
function index(q){
 const [,t,d,m]=density(q)
 if(t===undefined)return
 const e=mod(d-1-t*t) // t=5 codes infinity, where x^2+y^2=1 as well.
 return m?3+mod(e*m*m):e===0?2:[1,4].includes(e)?0:1
}
const witnesses=['a','abaB','abbAAbb','abAbb','ababAbaaB','abaaBB','ababAbAB','abAABB']
const lengths=witnesses.map((q,i)=>{
 assert.equal(index(q),i)
 return q.length
})
function enumerate(w,n){
 if(w&&n%2===0){
  const i=index(w)
  if(i!==undefined)assert(w.length>=lengths[i])
 }
 for(const q of n%2?['b','B','bb','BB']:['a','A','aa','AA']){
  if(w.length+q.length<=9)enumerate(w+q,n+1)
 }
}
enumerate('',0)
console.log('Class-four orbit minima:',lengths.join(','))

const {relationMatrix}=await import('../disks/Radius.mjs')
assert.deepEqual(relationMatrix('BAba'.repeat(5)),[0,1,4,0])
assert.deepEqual(relationMatrix(w),[0,4,1,0])
console.log('J2 lies in the HWW kernel and its matrix is minus Omega.')
