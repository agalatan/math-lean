// codex-8e3d, #72. Structural tests relative to the marked HWW table.
// Use the shared positive collector. The subgroup calculations use
// left sifting and a queue of new pivots. See notes/STRUCTURE.md.
import assert from 'node:assert/strict'
import {mul,inv,power,bracket} from '../../../burnside-collision/checks/Pair.mjs'

const x=[1], y=[2], five=[0,1,2,3,4], reciprocal=[0,1,3,2,4]
const by=(a,b)=>mul(inv(b),a,b)
const u=x,v=by(u,y),s=by(v,y),C=by(u,s),D=by(v,s)
const A=[u,v], L=[C,D], J=[...A,...L]
const cross=(B,G)=>B.flatMap(a=>G.map(b=>bracket(a,b)))
const pairs=B=>B.flatMap((a,i)=>B.slice(0,i).map(b=>bracket(a,b)))
const count=(w,i)=>w.filter(a=>a===i).length
const pivots=B=>B.map(g=>g[0])
const order=B=>B.length

// Ordered pivot products use increasing leading index. Each leading
// exponent is one. Removing it by left multiplication gives coordinates.
function sift(B,w,coordinates=null) {
  for(const g of B){
    const i=g[0], e=count(w,i)
    if(!e)continue
    if(coordinates)coordinates[i]=e
    w=mul(power(g,5-e),w)
  }
  return w
}
function closure(sources,ambient=[]){
  const B=[], todo=[...sources]
  for(let w of todo){
    w=sift(B,w)
    if(!w.length)continue
    const i=w[0]
    const g=power(w,reciprocal[count(w,i)])
    assert.equal(g[0],i)
    assert.equal(count(g,i),1)
    for(const a of [...B,...ambient])todo.push(bracket(g,a))
    B.push(g)
    B.sort((a,b)=>a[0]-b[0])
  }
  for(const w of [...sources,...pairs(B),...cross(B,ambient)])
    assert.deepEqual(sift(B,w),[])
  return B
}
const JR=closure(J), N=closure(A,J), M=closure(cross(A,L),J), NL=closure(L,J)
const derived=B=>closure(pairs(B),B)
const NP=derived(N)
assert.deepEqual([JR,N,NL,M,NP].map(order),[28,26,26,23,20])
assert.deepEqual(sift(M,mul(bracket(u,v),bracket(C,D))),[])
assert(sift(M,bracket(u,v)).length)
const E=mul(C,D,inv(C),inv(D)), V=mul(inv(E),inv(by(E,inv(C))))
const p=mul(inv(v),u),h=mul(inv(D),p)
const T=by(bracket(E,V),h)
assert(sift(N,C).length)
const NRgens=[...A,...A.map(a=>by(a,C)),...A.map(a=>by(a,D))]
assert.equal(closure(NRgens).length,N.length)

const rest=N.filter(a=>!pivots(NP).includes(a[0]))
const complete=[...NP,...rest].sort((a,b)=>a[0]-b[0])
assert.deepEqual(pivots(rest),[1,3,12,13,17,18])
const vec=w=>{
 const q=[]
 assert.deepEqual(sift(complete,w,q),[])
 return rest.map(a=>q[a[0]]||0)
}
const frame=NRgens.map(vec)
function coords(w){
  const v=vec(w)
  const mat=frame.map((_,j)=>frame.map(row=>row[j]).concat(v[j]))
  for(let i=0;i<6;i++) {
    const k=mat.findIndex((a,j)=>j>=i&&a[i])
    assert(k>=0)
    const tmp=mat[i]
    mat[i]=mat[k];mat[k]=tmp
    const a=reciprocal[mat[i][i]]
    mat[i]=mat[i].map(x=>(x*a)%5)
    for(let j=0;j<6;j++)if(i!==j){
      const b=5-mat[j][i]
      mat[j]=mat[j].map((x,k)=>(x+b*mat[i][k])%5)
    }
  }
  return mat.map(row=>row[6])
}
const e=coords(E),f=coords(V)
console.log('Frame and coordinates',frame,e,f)

// The six entries are images of the ordered frame u,v,u^C,v^C,u^D,v^D
// from ConjugateSpan.mjs. They refer to that choice of pivot vectors.
// Our sifting order above is different.
const supplied=['100000','140000','103414','142132','103323','142031']
const carried=v=>v.map((_,k)=>v.reduce((sum,c,j)=>sum+c*Number(supplied[j][k]),0)%5).join('')
assert.deepEqual(e,[4,1,0,4,1,0])
assert.deepEqual(f,[2,3,0,2,3,0])
assert.deepEqual([carried(e),carried(f)],['001241','003123'])
for(const i of five)for(const j of five) {
  const g=mul(power(C,i),power(D,j))
  assert.deepEqual(coords(by(u,g)),[(11-i-j)%5,0,i,0,j,0])
  assert.deepEqual(coords(by(v,g)),[0,(11-i-j)%5,0,i,0,j])
  assert.deepEqual(coords(by(E,g)),e)
  assert.deepEqual(coords(by(V,g)),f)
}

function layers(gens) {
  const result=[closure(gens)]
  while(result.at(-1).length) {
    result.push(closure(cross(result.at(-1),gens),gens))
    assert(result.length<=14)
  }
  return result
}
const G=layers([x,y]), a=layers(A), n=layers(NRgens), j=layers(J)
const H=layers([by(E,h),by(mul(E,V),h)])
assert.deepEqual(G.slice(0,7).map(order),[34,32,31,29,26,24,20])
assert.deepEqual(a.map(order),[14,12,11,9,6,4,0])
assert.deepEqual(n.map(order),[26,20,14,9,6,4,0])
assert.deepEqual(j.map(order),[28,24,19,12,6,4,0])
assert.deepEqual(H.map(order),[3,1,0])
assert.deepEqual([G,a,n,j].map(g=>order(derived(g[1]))),[26,6,6,9])
const b=bracket(p,y),d=mul(u,v,inv(u),inv(v)),c=by(d,inv(u))
const q=bracket(p,x)
assert.deepEqual(c,by(q,power(x,2)))
assert.deepEqual(d,by(q,power(x,3)))
assert.deepEqual(T,mul(b,inv(d),c,d,inv(c),inv(b)))
assert.deepEqual(sift(n[4],T),[])
assert.equal(sift(n[5],T)[0],19)
assert.deepEqual(sift(n[1],mul(E,E,V)),[])
assert.equal(sift(n[2],mul(E,E,V))[0],20)
const intersection=new Set()
for(const i of five)for(const j of five)for(const k of five){
  const g=mul(power(H[0][0],i),power(H[0][1],j),power(H[0][2],k))
  if(!sift(a[0],g).length)intersection.add(g.join())
}
assert.deepEqual(intersection,new Set(five.map(k=>power(T,k).join())))
for(const [name,B] of [['N',n],['J',j],['A',a]])console.log(name,B.map(order))
console.log('Depths in N of E^2 V and T are 2 and 5.')

// A short proof that seven A positions and L' generate N. The
// representatives t=C^i D^j here label the right cosets Ht.
const R='bDDCdAccddBADABadbaCDcACbaBa'
for(const [g,h] of ['ab','cd']){
  let first=0,second=0,area=0
  for(const z of R){
    const r=z.toLowerCase(),sign=r===z?1:-1
    if(r===g)first+=sign
    if(r===h){second+=sign;area+=sign*first}
  }
  assert.deepEqual([first,second,area],[0,0,1])
}
const inverse=w=>[...w].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join('')
const sub=(w,S)=>[...w].map(c=>c<'a'?inverse(S[c.toLowerCase()]):S[c]).join('')
const shear=sub(R,{a:'a',b:'b',c:'BdcDb',d:'BddDb'})
const tauShear=sub(shear,{a:'C',b:'D',c:'A',d:'B'})
function reduce(w) {
  let t=''
  for(const s of w){
    if(t.endsWith(inverse(s)))t=t.slice(0,-1)
    else if(t.endsWith(s+s))t=t.slice(0,-2)+inverse(s).repeat(2)
    else t+=s
  }
  while(t.length && t[0]===inverse(t.at(-1)))t=t.slice(1,-1)
  return t
}
const second=reduce(tauShear)
assert.equal(second,'baDcdBAABcdbDcdCdBDDCdBabAbDcdBabDDCdC')
const rels=[R,second,...['ad','bd','bcd','acdd','bcdd'].map(w=>w.repeat(5))]
const known=new Set([0,1,2,3,5,6,7].flatMap(i=>[i,i+25]))
let old
do{
  old=known.size
  for(const w of rels)for(const r of five)for(const s of five) {
    let i=r,j=s
    const gaps=[]
    for(const z of w){
      const g=z.toLowerCase(), step=z===g?1:4
      if(g==='c')i=(i+step)%5
      else if(g==='d')j=(j+step)%5
      else {
        const col=5*i+j+(g==='b'?25:0)
        if(!known.has(col))gaps.push(col)
      }
    }
    assert.equal(i,r)
    assert.equal(j,s)
    if(gaps.length===1)known.add(gaps[0])
  }
}while(old<known.size)
assert.equal(known.size,50)
console.log('Two mixed equations and five powers force all 50 loops.')
