// research/burnside-star/counts/Three.mjs
// codex-2127 · task #208 · formal central coordinates in the universal example
import assert from 'node:assert/strict'
const k=x=>(x%5+5)%5, seq=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const zero=n=>new Int32Array(n)
const e=(i,n=9)=>{const a=zero(n);if(i>=0)a[i]=1;return a}
const plus=(a,b,c=1)=>a.map((x,i)=>k(x+c*b[i]))
const add=(a,b,c=1)=>{for(let i=0;i<a.length;i++)a[i]=k(a[i]+c*b[i]);return a}
const r=e(0),nil=e(-1),E=seq(9,i=>e(i))
// Basis 1,s,t,s^2,st,t^2,u,w,e. Columns for multiplication by s,t.
const s=[e(1),e(3),e(4),e(6),e(7),plus(nil,plus(e(6),e(8)),-1),nil,e(8),nil]
const t=[e(2),e(4),e(5),e(7),s[5],plus(e(8),e(7),-1),e(8),nil,nil]
// Coordinates 0..35 for bracket values, 36..44 and 45..53 for S,T corrections.
const B=(a,b)=>{let out=zero(54);for(let j=1;j<9;j++)for(let i=0;i<j;i++)out[(j-1)*j/2+i]=k(a[i]*b[j]-b[i]*a[j]);return out}
function lin(a,X){let w=a.slice();for(let i=0;i<9;i++)if(a[i])add(w,X[i],a[i]);return w}
function lift([a,b],X){let w=b.slice();for(let i=0;i<9;i++)w[(X===s?36:45)+i]=k(w[(X===s?36:45)+i]+a[i]);return [lin(a,X),w]}
const S=x=>lift(x,s),T=x=>lift(x,t),z=v=>[v,zero(54)]
function op(x,y){return [plus(x[0],y[0]),add(plus(x[1],y[1]),B(x[0],y[0]),3)]}
const rel=[]
function check(x,y=z(nil)){assert.deepEqual(x[0],y[0]);rel.push(plus(x[1],y[1],-1))}
const it=(op,x,n)=>seq(n,()=>0).reduce(y=>op(y),x)
// Invariance of the bracket, TS = Ad(r) ST, T^5 and the four S norms.
for(let X of [s,t])for(let a of E)for(let b of E)rel.push(plus(B(lin(a,X),lin(b,X)),B(a,b),-1))
for(let a of E){
  const u=T(S(z(a))),w=S(T(z(a)));check(u,[w[0],plus(w[1],B(r,w[0]))])
  check(it(T,z(a),5),z(a))
  for(let b of [nil,...E])for(let j=1;j<5;j++)check(seq(5,i=>it(S,z(plus(a,b)),i*j)).reduce(op,z(nil)))
}
// v_i = a_i v, a_0 = 0, a_{i+1} = T(a_i) r. Check the wrap and pentagons.
const v=[z(nil)]
for(let i=1;i<=5;i++)v.push(op(T(v.at(-1)),z(r)))
check(v[5])
for(let j of [1,4])check(seq(5,i=>it(S,v[i*j%5],i)).reduce(op,z(nil)))
let piv=[]
function reduce(a){for(let i=0;i<a.length;i++)if(a[i]&&piv[i])a=plus(a,piv[i],-a[i]);return a}
function insert(a){let x=reduce(a),i=x.findIndex(Boolean);if(i>=0)piv[i]=x.map(j=>k(j*[0,1,3,2,4][x[i]]));return i}
rel.forEach(insert)
const controls=[B(r,lin(r,s)),B(r,lin(r,t)),B(r,lin(lin(lin(r,t),s),s))]
const rank=()=>piv.filter(Boolean).length
const before=rank()
assert.equal(before,43)
assert.equal(controls.filter(row=>insert(row)>=0).length,3)
for(let i=0;i<36;i++)assert.equal(insert(e(i,54)),-1)
console.log('Relation rank',before,'independent controls',rank()-before)

// Explicit bound for the tracial rank defects, in units of h = alpha+beta+gamma.
const linear=(a,b,n=1)=>a.map((x,i)=>x+n*b[i])
const bound=a=>Math.max(...a), A=[1,0,0], B0=[0,1,0], B2=[0,0,1]
const B3=linear(linear(B2,B0,2),A,6)
const G=linear(linear(B0,B2),B3)
const F=linear(linear(A,A,9),linear(B2,B3),2)
const B1=linear(G,F).map(x=>5*x)
const B4=linear(B1,F)
const max=Math.max(...[B0,B1,B2,B3,B4].map(bound))
assert(max<=170)
const adjacent=max+8, any=5*(adjacent+8)
assert(any<1000)
const price=4*1000*seq(8,i=>(i+1)*5**(i+1)).reduce((x,y)=>x+y)
console.log('Neighbor estimates', {B3,G,F,B1,B4,max,any,price})
assert(price<16000000000)
