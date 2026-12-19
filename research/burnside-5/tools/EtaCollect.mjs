// burnside-5/tools/EtaCollect.mjs
import assert from "node:assert/strict"
import { rows } from './hww.mjs'
const table=Array.from({length:35},()=>Array(35).fill([]))
for(const [[j,i],w] of rows)table[j][i]=w
function append(v,i){
  v[i]=(v[i]+1)%5
  let j=i+1
  while(j<=34&&(!v[j]||!table[j][i].length))j++
  if(j>34)return
  const t=v.slice()
  v.fill(0,j)
  for(;j<=34;j++)for(let r=0;r<t[j];r++){
    append(v,j)
    for(const z of table[j][i])append(v,z)
  }
}
function mul(...vs){
  const u=new Uint8Array(35),w=[]
  for(const v of vs)for(const i of v)append(u,i)
  for(let j=1;j<=34;j++)for(let i=0;i<u[j];i++)w.push(j)
  return w
}
const pow=(u,n)=>mul(...Array(n).fill(u)),inv=u=>pow(u,4)
const comm=(u,v)=>mul(inv(u),inv(v),u,v)
const brackets=(A,B)=>A.flatMap(u=>B.map(v=>comm(u,v)))
// Triangular row reduction with closure under commutators.
function basis(vs){
  const E=Array(35).fill(null)
  function add(w){
    while(w.length&&E[w[0]])w=mul(inv(E[w[0]]),w)
    if(!w.length)return
    E[w[0]]=w
    for(const r of E)if(r&&r!==w)add(comm(r,w))
  }
  vs.forEach(add)
  return E.filter(Boolean)
}
function sub(x,y){
  const arr=[[],x,y]
  for(let j=3;j<=34;j++){
    const [[p,q]]=rows.find(([,w])=>w.length===1&&w[0]===j)
    assert(p<j&&q<j)
    arr.push(comm(arr[p],arr[q]))
  }
  return w=>mul(...w.map(i=>arr[i]))
}
const x=[1],y=[2],X=inv(x),Y=inv(y)
const conj=(u,v)=>mul(inv(v),u,v), rt=w=>pow(w,3)
const eq=assert.deepEqual
const coord=(w,j)=>w.filter(k=>j===k).length
const pivots=V=>V.map(w=>w[0])
function fixedBasis(rows,f){
  let E=rows.slice()
  for(let n=1;n<=34;n++){
    const defect=w=>(coord(f(w),n)-coord(w,n)+5)%5
    const k=E.findLastIndex(w=>defect(w)!==0)
    if(k<0)continue
    for(let i=0;i<k;i++){
      const pivot=E[i][0]
      for(let j=0;defect(E[i]);j++){
        assert(j<4)
        E[i]=mul(E[i],E[k])
      }
      assert.equal(E[i][0],pivot)
    }
    E.splice(k,1)
  }
  for(const w of E)assert.deepEqual(f(w),w)
  return E
}
const beta=Array.from({length:5},(_,k)=>sub(mul(x,pow(y,k)),y))
const prod=(...args)=>args.reduce(([v,i],[w,j])=>[mul(v,beta[(5-i)%5](w)),(i+j)%5],[[],0])
const inverse=([v,j])=>[beta[j](inv(v)),(5-j)%5]
const power=(a,n)=>prod(...Array(n).fill(a))
const by=(v,t)=>prod(inverse(t),v,t)
const s=[[],1],u=Array.from({length:5},(_,i)=>by(s,[pow(x,i),0]))
const g=prod(u[3],u[2],inverse(u[0]),u[2],inverse(u[4]))
const h=prod(u[1],u[2],inverse(u[3]),inverse(u[4]))
const c=prod(g,h,h),C=c[0]
const ra=pow(mul(inv(h[0]),x,inv(h[0])),2),rh=pow(h[0],2)
const recover=b=>mul(pow(mul(b,pow(ra,3)),3),ra)
const rb=recover(recover(conj(rh,inv(ra))))
const R=sub(ra,rb)
eq(R(h[0]),rh)
eq(R(ra),inv(by([x,0],inverse(c))[0]))
function iterate(w,f,n){for(let j=0;j<n;j++)w=f(w);return w}
const eta=sub(iterate(x,R,25),iterate(y,R,25))
const rho=sub(X,Y)
const E=Array.from({length:34},(_,n)=>[n+1])
const G=fixedBasis(E,eta)
const rho2=sub(inv(x),mul(x,inv(y),inv(x)))
const Rp=(F,z)=>prod([F(z[0]),0],power(prod([inv(F(C)),0],c),z[1]))
const RR=z=>Rp(R,z),PP=z=>Rp(rho2,z)
const p=prod([pow(x,2),0],u[4],inverse(u[1]),inverse(u[2])),q0=prod([pow(x,4),0],inverse(u[2]))
const delta=prod(RR(p),inverse(q0))
const rc=by(RR(s),delta)
eq(prod(s,rc),prod(rc,s))
const rem=prod(PP(p),inverse(c),RR(prod(inverse(q0),p)),inverse(q0))
eq(prod(PP(rem),rem),inverse(prod(s,rc)))
const e0=prod(inverse(u[4]),u[1],inverse(u[4]))
eq(rem,e0)
eq(prod(inverse(q0),p),prod(h,[pow(x,3),0]))
eq(RR(prod(inverse(q0),p)),prod(h,[x,0],inverse(h)))
const Z=prod(s,rc),m=prod(rem,power(Z,3)),u0=power(m,3),v0=prod(u0,power(s,2))
const d1=prod(RR(u0),delta,inverse(v0))
eq(prod(RR(d1),d1),c)
const r=prod(power(c,12),d1)
eq(Rp(eta,r),inverse(r))
const x1=power(r,2),s1=by(s,x1),s2=Rp(eta,s1)
eq(prod(s1,s2),prod(s2,s1))
const M=power(prod(s1,s2),3)
eq(Rp(eta,M),M)
const tJ=prod(inverse(u[3]),inverse(u[4]),h,h)
const iot=sub(x,inv(y))
const J=([g,i])=>by([iot(g),(5-i)%5],tJ)
eq(J(c),inverse(c))
function test(F,f,z){
 const V=F.map(v=>[v,f(v)])
 let sol=z
 const combine=([a,b],[d,e])=>[mul(a,d),mul(b,e)]
 for(let n=1;n<=34;n++){
    const bad=([a,b])=>coord(a,n)!==coord(b,n)
    const k=V.findLastIndex(bad)
    if(k<0){if(bad(sol))return [n];continue}
    const clear=r=>{for(let j=0;bad(r);j++){assert(j<4);r=combine(V[k],r)}return r}
    for(let i=0;i<k;i++)V[i]=clear(V[i])
    sol=clear(sol)
    V.splice(k,1)
  }
  return [0,sol[0],V.map(([a,b])=>a[0])]
}
const act=r=>w=>by([w,0],r)[0]
const I=([g,i])=>[iot(g),(5-i)%5]
eq(prod(RR(tJ),c,inverse(tJ),I(delta)),prod(PP(delta),s))
eq(prod(PP(inverse(p)),I(p),tJ),prod([X,0],by(h,[x,0]),power(h,3)))
eq(prod(inverse(PP(q0)),s,I(q0),tJ,inverse(c)),prod(inverse(h),[pow(x,2),0],power(h,3),[x,0]))
const A0=prod(inverse(tJ),inverse(I(x1)),x1),yy=power(A0,13)
eq(J(A0),inverse(A0))
eq(Rp(eta,A0),A0)
const x2=prod(s,x1,inverse(yy)),sq=by(s,x2)
eq(J(sq),inverse(sq))
eq(PP(sq),sq)
eq(prod(sq,Rp(eta,sq)),prod(Rp(eta,sq),sq))
const z=power(prod(sq,Rp(eta,sq)),3),U=prod(c,inverse(z))
const ai=Array.from({length:5},(_,k)=>by(U,power(z,k))[0])
const Y0=basis(ai),Y1=basis(brackets(Y0,Y0)),Y2=basis(brackets(Y0,Y1)),Y3=basis(brackets(Y0,Y2))
eq(prod(RR(tJ),c,inverse(tJ),I(d1)),d1)
eq(power(z,5),[[],0])
eq(Rp(eta,z),z)
eq(J(z),inverse(z))
eq(mul(ai[0],...ai.slice(1).reverse()),power(c,5)[0])
for(let i=0;i<5;i++)eq(J([ai[i],0]),inverse([ai[(6-i)%5],0]))
eq(pivots(Y0),[6,7,8,19,20,21,22])
eq(pivots(Y1),[19,20,22])
eq(Y2,[])
eq(pivots(G),[6,7,8,19,20,21,22,34])
const G1=basis(brackets(G,G)),G2=basis(brackets(G1,G))
eq(pivots(G1),pivots(Y1))
eq(G2,[])
for(const row of Y0)eq(eta(row),row)
for(const j of [1,2]){
 const e1=comm(ai[0],ai[j])
 eq(pivots(basis(Array.from({length:5},(_,k)=>by([e1,0],power(z,k))[0]))),pivots(Y1))
}
console.log("Pivots for N, N', C_R(eta)",pivots(Y0),pivots(Y1),pivots(G))
const range=[0,1,2,3,4]
const powers=range.map(i=>power(prod(power(U,i),z),5))
eq(powers[0],[[],0])
eq(powers[1],[[],0])
eq(coord(powers[2][0],22),1)
eq(power(powers[2],3),powers[3])
eq(powers[2],powers[4])
console.log("Coordinate 22 of the five powers",powers.map(w=>coord(w[0],22)))
const q=Rp(eta,s),F=fixedBasis(E,beta[1])
eq(test(F,act(q),[[],prod(by(s,q),inverse(s))[0]]),[21])
console.log("The simultaneous centralizer test for s and eta(s) fails at coordinate 21.")
