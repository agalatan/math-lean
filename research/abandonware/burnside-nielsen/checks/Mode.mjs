// Burnside-Nielsen/Mode.mjs
// Exact Gram certificates for the finite Nielsen group. Uses only Node.
import assert from 'node:assert/strict'
const md = x => ((x%5)+5)%5
// Row-major SL2(F5) entries and an additional C5 coordinate.
const e=[1,0,0,1,0], a=[1,1,0,1,1], b=[1,0,4,1,1]
function mul([i,j,k,l,m],[r,s,t,u,v]) {
  return [i*r+j*t,i*s+j*u,k*r+l*t,k*s+l*u,m+v].map(md)
}
const inv=([i,j,k,l,m])=>[l,-j,-k,i,-m].map(md)
const pow=(g,n)=>n===0?e:mul(g,pow(g,n-1))
const key=g=>g.join('')
const H=new Map([[key(e),e]])
for(const g of H.values())for(const h of [a,b]) {
  const u=mul(g,h)
  H.set(key(u),u)
}
const U=mul(a,b),R=pow(U,3)
assert.equal(H.size,600)
assert.deepEqual(mul(U,a),mul(b,U))
assert.deepEqual(pow(R,10),e)
assert.deepEqual(pow(a,5),e)
const A=Array.from({length:5},(_,i)=>pow(a,i))
const labels=g=>A.map(t=>key(mul(t,g)))
const cos=g=>labels(g).sort()[0]
const V=[...H.values()].filter(g=>key(g)===cos(g))
const sym=g=>[g,inv(g)].flatMap(x=>A.flatMap(h=>labels(mul(x,h)))).sort()[0]
const classes=[...new Set([...H.values()].map(sym))].sort()
const idx=g=>classes.indexOf(sym(g))
assert.equal(V.length,120)
assert.equal(classes.length,17)
const M=V.map(g=>V.map(h=>idx(mul(g,inv(h)))))
const vals=classes.map((_,k)=>M[0].filter(c=>c===k).length)
assert(vals.every(n=>n>0 && 10%n===0))
for(const row of M) for(let k=0;k<17;k++)
  assert.equal(row.filter(c=>c===k).length,vals[k])
// Fraction-free elimination. Positive unpivoted leading minors are conclusive.
function positive(B) {
  let prev=1n
  for(let i=0;i<B.length;i++) {
    const p=B[i][i]
    assert(p>0n)
    for(let j=i+1;j<B.length;j++)for(let k=j;k<B.length;k++) {
      const t=B[j][k]*p-B[i][j]*B[i][k]
      assert.equal(t%prev,0n)
      B[j][k]=t/prev
    }
    prev=p
  }
}
// The entries of 120 P are r_k + sqrt(5) s_k on symmetric class k.
const r=[0,2,-1,1,-2,0,1,2,-2,-1,4,-1,-1,0,-4,1,1]
const s=[0,0,-1,1,0,0,-1,0,0,1,0,-1,1,0,0,1,-1]
const rot=M.map((_,j)=>V.findIndex(g=>key(g)===cos(mul(V[j],R))))
assert.equal(M.reduce((u,row,i)=>u+r[row[i]],0),480)
assert.equal(M.reduce((u,row,i)=>u+s[row[i]],0),0)
for(let i=0;i<120;i++)for(let j=0;j<120;j++) {
  let m=0,n=0
  for(let k=0;k<120;k++) {
    const a=M[i][k],b=M[k][j]
    m+=r[a]*r[b]+5*s[a]*s[b]
    n+=r[a]*s[b]+s[a]*r[b]
  }
  const h=M[i][j]
  assert.equal(m,120*r[h])
  assert.equal(n,120*s[h])
  // (R+R^-1) P / 2 = (1+sqrt(5)) P / 4.
  const g=M[rot[i]][j],f=M[i][rot[j]]
  assert.equal(2*(r[g]+r[f]),r[h]+5*s[h])
  assert.equal(2*(s[g]+s[f]),r[h]+s[h])
}
assert(223605**2<5*100000**2 && 223607**2>5*100000**2)
assert(2236068**2>5*1000000**2)
const [y0,y1,y2,y3,y4,z3,z5,w]=[-69809,110831,-2031,-132799,10984,40099,0,162494]
const q=vals.map((n,k)=>n*(r[k]*100000+s[k]*223607-120*y2))
q[idx(R)]-=120*w
q[idx(e)]-=120*y0
q[idx(U)]-=120*y1
for(const [j,y] of [[1,y3],[2,y4]]) {
  q[idx(mul(mul(U,pow(a,j)),U))]-=120*y
  q[idx(mul(mul(inv(U),pow(a,j)),inv(U)))]+=120*y
}
q[idx(pow(R,3))]-=120*z3
q[idx(pow(R,5))]-=120*z5
const B=M.map(row=>row.map(k=>BigInt(q[k]*(10/vals[k]))))
for(let i=0;i<120;i++)for(let j=0;j<120;j++)assert.equal(B[i][j],B[j][i])
positive(B)
assert(1000000*y0+500000*y1-309017*(z3+z5)+250000*w-2000000>=13836*1000000)
console.log("Rank 4 projection checked, 120 positive minors, f(1) coefficient >= 0.13836")
