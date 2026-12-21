// research/burnside-star/lifts/LiftDepth.mjs
// codex-2127. Research only, external to Lean.
// codex-2127. Research only. Node.js >=20. No external files.
import assert from 'node:assert/strict'
const mod=x=>(x%5+5)%5,e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j))
const sums=(x,y,n=1)=>{assert.equal(x.length,y.length);return x.map((a,i)=>mod(a+n*y[i]))}
class Subspace{
 constructor(other){this.rows=other?other.rows.slice():[]}
 reduce(x){
 for(let i=0;i<x.length;i++) if(x[i]&&this.rows[i]) x=sums(x,this.rows[i],-x[i]); return x
 }
 add(x){x=this.reduce(x);let i=x.findIndex(Boolean);if(i===-1)return false;this.rows[i]=x.map(v=>mod(v*[0,1,3,2,4][x[i]]));return true}
 size(){return this.rows.filter(Boolean).length}
}
function compute(j,mode){
const L=[[],[]], B={}, C=[[],[],[]], dims=[], cok=[]
function elm(n,v,key=''){return{n,v,key}}
const plus=(a,b,k=1)=>{assert(a.n===b.n);return elm(a.n,sums(a.v,b.v,k))}
const sum=vs=>vs.reduce((a,b)=>plus(a,b))
const basis=(n,i,size,key)=>elm(n,e(size,i),key)
const x=basis(1,0,2,'x'),y=basis(1,1,2,'y')
L[1]=[x,y]
const stamp=(a,b)=>a.key+'|'+b.key
const scan=(a,f)=>{for(let i=0;i<a.v.length;i++)if(a.v[i])f(L[a.n][i],a.v[i])}
let degree=1, olddim
// Each homogeneous basis word of degree >1 includes its right-normed presentation.
function bracket(a,b){
 if(a.key&&b.key&&B[stamp(a,b)])return B[stamp(a,b)]
 let n=a.n+b.n
 if(!a.key||!b.key){
  let ans=e(n===degree?olddim:L[n].length)
  scan(a,(al,c)=>scan(b,(bl,d)=>{ans=sums(ans,bracket(al,bl).v,c*d)}))
  return elm(n,ans)
 }
 assert(n===degree)
 let ans
 if(a.n===1){
  ans=elm(n,(a.key==='x'?[...b.v,...e(b.v.length)]:[...e(b.v.length),...b.v]))
 }else{
  const [ch,g]=a.rep
  ans=plus(bracket(ch,bracket(g,b)),bracket(g,bracket(ch,b)),-1)
 }
 B[stamp(a,b)]=ans
 return ans
}
const nest=(...v)=>v.reduceRight((b,a)=>bracket(a,b))
let r,control
const X=plus(x,y,j),Y=plus(y,x,j)
for(let n=2;n<=13;n++){
 degree=n;olddim=2*L[n-1].length
 const I=new Subspace()
 const rel=u=>{assert.equal(n,u.n);I.add(u.v)}
 // Candidate L_n = x times L_(n-1) plus y times L_(n-1). Impose skew and Jacobi.
 const pairs=[]
 for(let a=1;a<n;a++)for(let u of L[a])for(let v of L[n-a]){
  pairs.push([u,v])
  rel(plus(bracket(u,v),bracket(v,u)))
 }
 for(let a=1;a<=n/3;a++)for(let b=a;2*b<=n-a;b++){
  let c=n-a-b
  for(let u of L[a])for(let v of L[b])for(let w of L[c])rel(sum([nest(u,v,w),nest(v,w,u),nest(w,u,v)]))
 }

 // Mode 0 is unconditional. Mode 1 assumes S_j belongs to A\'. Mode 2 adds d=3.
 if(n>=6)for(let k of mode?[0,1,4,5,j]:[0,1,4,5]){
  let z=k===5?y:plus(x,y,k)
  for(let w of L[n-5])rel(nest(z,z,z,z,z,w))
 }
 if(n===6&&mode===2){
  const A=nest(x,r),z=nest(y,r)
  const l=plus(nest(r,y,y,r),nest(r,x,y,r),2)
  rel(plus(plus(l,nest(r,x,x,r),-1),bracket(z,A),-1))
 }

 for(let a=3;2*a<=n;a++)for(let u of C[a])for(let v of C[n-a])rel(nest(u,v))
 // Exponent law in H gives (ad x)^4 on grades >= 2.
 if(n>=6)for(let w of L[n-4])rel(nest(x,x,x,x,w))
 // Nonpivot words supply the next basis. Reduce all bracket tables to that basis.
 const chosen=[]
 for(let i=0;i<olddim;i++)if(!I.rows[i])chosen.push(i)
 const dim=chosen.length
 const prev=L[n-1]
 L[n]=chosen.map((d,i)=>{
   let first=d>=prev.length?y:x, second=prev[d%prev.length]
   let u=basis(n,i,dim,first.key+second.key)
   u.rep=[first,second]
   return u
 })
 const restrict=z=>{let v=I.reduce(z.v);return elm(n,chosen.map(i=>v[i]))}
 for(let [a,b] of pairs)B[stamp(a,b)]=restrict(bracket(a,b))
 olddim=dim
 if(n===2)r=bracket(y,x)
 if(n===3)C[n]=[bracket(Y,r)]
 if(n===4)C[n]=[nest(x,Y,r),nest(y,Y,r)]
 if(n>=5)C[n]=L[n]
 let J=new Subspace()
 for(let g of C[n-1])J.add(bracket(X,g).v)
 if(n>=7 && n<=(mode===0?10:mode===1?9:7) && (mode!==2||j===2)){
    if(n===7){
      const w=bracket(x,r)
      control=bracket(w,bracket(y,w))
    }else control=bracket(y,control)
    const span=new Subspace(J)
    assert(span.add(control.v))
    if(mode===0&&n===7)assert(span.add(nest(r,x,x,x,r).v))
    assert.equal(span.size(),dim)
    console.log("j",j,"degree",n,"control residue",J.reduce(control.v).join(""))
 }
 dims.push(dim)
 cok.push(dim-J.size())
 if(!dim)break
}
console.log('direction',j,'mode',mode,'grades 2 to',dims.length+1)
console.log(' dimensions',dims.join(' '),'cokernels',cok.join(' '))
assert.deepEqual(dims,[
 [1,2,3,6,5,7,7,7,7,3,1,0],
 [1,2,3,6,4,5,5,5,5,2,1,0],
 [1,2,3,6,3,3,j===2?2:1,0]
][mode])
assert.deepEqual(cok,[
 [1,2,2,4,2,2,1,1,1,0,0,0],
 [1,2,2,4,2,1,1,1,0,0,0,0],
 [1,2,2,4,1,j===2?1:0,0,0]
][mode])
}
for(const j of [2,3])for(const mode of [0,1,2])compute(j,mode)
