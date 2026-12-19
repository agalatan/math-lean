// Burnside-Nielsen/ExactAngle.mjs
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
// Check the class identities used in the projection formula.
assert.equal(idx(mul(mul(inv(U),a),U)),idx(U))
assert.equal(idx(mul(mul(inv(U),pow(a,2)),U)),idx(mul(mul(inv(U),a),inv(U))))
assert.equal(idx(mul(mul(U,a),U)),idx(R))
function check(which,[y0,y1,y2,y3,y4,z3,z5,w]) {
  const q=vals.map(n=>-y2*n)
  if(which===0)for(let k=0;k<5;k++)q[idx(pow(R,2*k))]-=20000
  else for(const [j,n] of [[2,100000],[3,200000],[4,200000],[5,100000]])q[idx(pow(R,j))]+=which*n
  q[idx(R)]-=w
  assert(w>=0)
  q[idx(e)]-=y0
  q[idx(U)]-=y1
  for(const [j,y] of [[1,y3],[2,y4]]) {
    q[idx(mul(mul(U,pow(a,j)),U))]-=y
    q[idx(mul(mul(inv(U),pow(a,j)),inv(U)))]+=y
  }
  assert(z3>=0 && z5>=0)
  q[idx(pow(R,3))]-=z3
  q[idx(pow(R,5))]-=z5
  const B=M.map(row=>row.map(k=>BigInt(q[k]*(10/vals[k]))))
  for(let i=0;i<120;i++)for(let j=0;j<120;j++)assert.equal(B[i][j],B[j][i])
  positive(B)
  const low=1000000*y0+500000*y1-309017*(z3+z5)+250000*w
  console.log({which,checkedMinors:120,constant:low/1e11,mean:120*y2/1e5,defect:w/2e5})
}
assert((4*309017+1000000)**2>5*1000000**2)
check(0,[-100005,160382,-1919,-69830,-45276,24050,16104,29677])
check(1,[-161283,-4117,5663,-108764,-45661,0,85766,0])
check(-1,[-363445,607461,-11128,-727868,60203,0,10698,480610])
