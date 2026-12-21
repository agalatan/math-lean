// research/burnside-star/disks/Flags.mjs
// codex-2127 · task #215 · exact small matrix tests. Run with Node.js 20+.
import assert from 'node:assert/strict'
import { a, b, bracket, power, product, zero } from '../code/Hww.mjs'

const mod=x=>(x%5+5)%5
const vals=[0,1,2,3,4], lines=[[1,0],...vals.map(c=>[c,1])]
const X=[1,0], Y=[0,1], add=[1,1], sub=[1,-1]
const times=(n,f)=>Array.from({ length:n },(_,i)=>f(i))
function defect(v,d,c,p,m){
  const r=c(d,v), s=c(v,r), t=c(d,r)
  return m([c(r,c(d,t)),p(c(r,c(v,t)),2),p(c(r,c(v,s)),4),p(c(t,s),4)])
}
const F=defect(a,b,bracket,power,product)
const goal=zero()
goal.splice(11,4,3,1,4,1)
assert.deepEqual(F.slice(0,15),goal.slice(0,15))
function build(kind,first){
  const n=kind
  const mat=f=>times(n,i=>times(n,j=>mod(f(i,j))))
  const I=mat((i,j)=>+(i===j))
  const plus=(A,B)=>mat((i,j)=>A[i][j]+B[i][j])
  const mult=(A,B)=>mat((i,j)=>A[i].reduce((s,a,k)=>s+a*B[k][j],0))
  const prod=xs=>xs.reduce(mult,I)
  const pow=(A,k)=>prod(Array(k).fill(A))
  const inv=A=>pow(A,24)
  const comm=(A,B)=>prod([inv(A),inv(B),A,B])
  function cayley(Z){
    let A=I, P=I
    for(let i=1;i<n;i++){
      P=mult(P,Z)
      A=plus(A,mat((r,c)=>3**(i-1)*P[r][c]))
    }
    return A
  }
  function gen(k){
    const marks=n===6?[X,Y,add,sub,first]:n===7?[first,add,sub,Y,X,X]:[X,Y,X,[0,0],[-1,0],Y,Y]
    const Z=mat((i,j)=>j===i+1 ? marks[i][k] :
      n===8 && j===i+2 && (i===2 || i===3) ? Y[k] : 0)
    return cayley(Z)
  }
  const v=gen(0),d=gen(1),star=j=>pow(mult(v,pow(d,j)),5)
  assert.deepEqual(pow(d,5),I)
  for(const j of [0,1,4]) assert.deepEqual(star(j),I)
  const e=comm(d,star(2)),f=defect(v,d,comm,pow,prod)
  const top=k=>mat((i,j)=>+(i===j)+(i===0&&j===n-1?k:0))
  if(n===6){
    const [u,w]=first
    const row=[2,3].map(j=>mod(j*(1-j*j)*(u+j*w)))
    for(const j of [2,3]) assert.deepEqual(star(j),top(row[j-2]))
    assert.deepEqual(f,I)
    assert.deepEqual(e,I)
    return row
  }
  if(n===7){
    const c=first[0]
    assert.deepEqual(e,top(4))
    assert.deepEqual(f,top(4*c+3))
    return [mod(4*c+3),4]
  }
  for(const j of [2,3]) assert.deepEqual(star(j),I)
  assert.deepEqual(e,I)
  assert.deepEqual(f,top(4))
  return [4,0]
}
const neg=lines.map(l=>build(6,l))
const pos=[...vals.map(c=>build(7,[c,1])),build(8)]
const dot=(u,v)=>mod(u[0]*v[0]+u[1]*v[1])
const subspaces=[[],...lines.map(l=>[l]),[X,Y]]
const reports=new Set()
let count=0
for(const W of subspaces) for(const J of subspaces){
  const contains=(B,l)=>B.length===2||B.length===1&&mod(B[0][0]*l[1]-B[0][1]*l[0])===0
  if(W.length&&!contains(J,Y)) continue
  const result=neg.map(l=>W.every(w=>dot(l,w)===0))
  result.push(...pos.map((l,i)=>(i===5||!W.length)&&J.every(w=>dot(l,w)===0)))
  reports.add(result.map(Number).join(''))
  count++
}
assert.equal(count,22)
assert.equal(reports.size,22)
console.log('Rows on (S2,S3)',neg)
console.log('Rows on (f,e)',pos)
console.log('Distinct signatures',reports.size)

// Order7 §1. Brackets of initial superdiagonals in size six.
{
  const x=[1,1,1,0,1], y=[0,-1,1,1,0]
  function lie(a,b){
    const l=6-a.length, m=6-b.length
    return times(6-l-m,i=>mod(a[i]*b[i+l]-b[i]*a[i+m]))
  }
  const r=lie(y,x), u=lie(r,x), w=lie(r,y)
  assert.deepEqual([u,w,lie(u,x),lie(w,y)],[[3,1,3],[1,2,4],[4,3],[1,4]])
}
