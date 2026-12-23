// Specialized directions in the third lower-central layer of T.
const comp3=seq[2].rows.map(first).filter(i=>!seq[3].rows.map(first).includes(i))
assert.equal(comp3.length,7)
function third(z) {
  const d=[]
  for(const v0 of seq[2].rows){
    const v=seq[3].rows.find(r=>first(v0)===first(r))??v0
    const j=first(v),a=z[j]
    if(comp3.includes(j))d.push(a)
    if(a)z=mul(z,pow(v,5-a))
  }
  assert(unit(z))
  return d
}
function analyze(A) {
  const R=tri.flatMap(i=>tri.map(j=>comm(comm(A[(i+1)%3],A[(i+2)%3]),A[j])))
  const piv=[],rels=[]
  for(let i=0;i<9;i++) {
    let v=third(R[i]),s=R.map((_,j)=>Number(j==i))
    for(const [k,q,p] of piv) {
      s=plus(s,p,-v[k]);v=plus(v,q,-v[k])
    }
    const j=v.findIndex(n=>n)
    if(j<0)rels.push(s)
    else {const t=[0,1,3,2,4][v[j]];piv.push([j,v.map(n=>mod(n*t)),s.map(n=>mod(n*t))])}
  }
  const I=[1,0,0,0,1,0,0,0,1]
  assert.equal(piv.length,7)
  assert(seq[3].has(lift(I,R)))
  let z=rels[0]
  z=plus(z,I,-2*(z[0]+z[4]+z[8]))
  assert(!zero(z))
  assert(seq[3].has(lift(z,R)))
  assert.equal(subgroup([...seq[3].rows,...R]).n,24)
  const t=[0,1,3,2,4][z.find(n=>n)]
  return z.map(n=>mod(n*t))
}
const cyclic=(p,q)=>tri.map(i=>mul(p[i],q[(i+1)%3]))
let pl=[one,marks[0],marks[1]],qu=marks.slice(2)
for(let k=2;k<=6;k++) {
  const A=cyclic(pl,qu)
  const z=analyze(A)
  const i=(17-k)%3
  const P=A[i],R=A[(i+1)%3],S=A[(i+2)%3]
  const u=mul(P,inv(R)),v=mul(R,inv(S)),w=S
  const p=pl,q=qu
  pl=tri.map(i=>mul(p[i],q[(i+1)%3],p[(i+2)%3]))
  qu=tri.map(i=>mul(q[(i+2)%3],p[(i+1)%3],q[i]))
  assert(seq[3].has(comm(comm(u,v),u)))
  const D=subgroup([u,v,w]);assert.equal(D.n,30)
  const conj=(v,t)=>mul(inv(t),v,t)
  const J=[]
  for(const a of [v,w])for(let n=0;n<5;n++)J.push(conj(a,pow(u,n)))
  const E=subgroup(J)
  const Ep=subgroup(E.rows.flatMap(a=>J.map(b=>comm(a,b))),J)
  assert.equal(E.n,29)
  let bas=Ep.rows.slice(),mask=[]
  for(const [j,g0] of J.entries()){
    if(!subgroup(bas).has(g0)){bas.push(g0);mask.push(j)}
  }
  const z0=comm(comm(v,u),u)
  assert(Ep.has(z0))
  assert.equal(mask.join(''),'01567')
  assert.equal(E.n-Ep.n,5)
  assert.equal(z.join(''),['140140140','014014014','104104104'][i])
  console.log(k,i,z.join(''),E.n-Ep.n,mask.join(''),Ep.has(z0),seq.findIndex(s=>!s.has(z0)),first(z0))
}
