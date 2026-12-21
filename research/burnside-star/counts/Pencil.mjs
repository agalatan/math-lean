// research/burnside-star/counts/Pencil.mjs
// codex-2127 · task #208 · exact finite checks for the action on the cubic plane.
import assert from 'node:assert/strict'
import {mod,times,mul,inv,power,a,b,v,ad,bracket,zero} from '../code/Hww.mjs'
import {rows} from '../../burnside-5/tools/hww.mjs'

const I = [0,1,2,3], unit = n => times(n,i => times(n,j => +(i===j))), E = unit(4)
const lin = (c,V) => V[0].map((_,j) => mod(V.reduce((s,v,i) => s+c[i]*v[j],0)))
const rank = rows => {
  const piv = new Map()
  for (let row of rows) {
    for (let i=0;i<row.length;i++) if (row[i]) {
      if (!piv.has(i)) {
        piv.set(i,row.map(x => mod(x*row[i]**3)))
        break
      }
      row = row.map((x,j) => mod(x-row[i]*piv.get(i)[j]))
    }
  }
  return piv.size
}
const W = [[],[2,3,4,6],[5,7,9,11],[8,10,12,13,15,16,19,23],
  [14,17,18,20,21,24,25,29],[22,26,27,30,32],[28,31,33,34]]
const wt = n => W.findIndex(row => row.includes(n))
assert.deepEqual(W.flat().sort((x,y) => x-y),times(33,i => i+2))
for (const [[j,i],tail] of rows) if (i>1) for (const n of tail) assert(wt(n)>=wt(j)+wt(i))
const coord = (g,k) => {
  assert(W.slice(1,k).flat().every(n => !g[n]) && !g[1])
  return W[k].map(n => g[n])
}
const p = I.map(i => ad(power(a,-i),b))
const iter = (gs,hs) => gs.flatMap(g => hs.map(h => bracket(g,h)))
const gs = n => W[n].map(i => { const g=zero(); g[i]=1; return g })
for (let n=1;n<=6;n++) {
  const gen = n===1 ? p : iter(gs(n-1),p)
  assert.equal(rank(gen.map(g => coord(g,n))),W[n].length)
}

// Work in the b_i basis of V.
const tensor = (g,n) => n===4 ? coord(g,n)
  : p.map(h => tensor(bracket(g,h),n+1))
const T = p.map(g => tensor(g,1))
const contract = (A,cs) => cs.length===1 ? lin(cs[0],A)
  : lin(cs[0],A.map(B => contract(B,cs.slice(1))))
const four = (...cs) => contract(T,cs)
const B = p.map(g => p.map(h => coord(bracket(g,h),2)))
const C = p.map(g => p.map(h => p.map(l => coord(bracket(bracket(g,h),l),3))))
const two = (...cs) => contract(B,cs)
const three = (...cs) => contract(C,cs)
const basis = [[3,0,4,4],[1,4,0,0],[1,3,1,0],[1,2,3,4]]
const [x0,x1,x2,x3] = basis
assert.equal(rank(basis),4)
for (const g of v) assert.deepEqual(coord(g,1),lin(x0,p.map(q => coord(q,1))))
// T-1 on the module is represented by successive left differences on the marks.
const diff = w => w.slice(1).map((g,j) => mul(g,inv(w[j])))
const [r,tr,ttr] = [diff(v)[0],diff(diff(v))[0],diff(diff(diff(v)))[0]]
const s = g => mul(ad(v[0],g),inv(g))
const R = coord(r,2), sr = coord(s(r),3), Tr = coord(tr,3)
assert.deepEqual(R,[3,2,1,0])
assert.equal(rank([sr,Tr]),2)
assert.equal(rank([s(s(r)),s(tr),ttr].map(g => coord(g,4))),3)
const br = gs(2).map(g => coord(bracket(v[0],g),3))
assert.equal(rank(br),4)
assert.equal(rank([...br,sr,Tr]),5)

const digits = (n,k) => times(k,j => Math.floor(n/5**j)%5)
const rays = times(625,h => digits(h,4)).filter(x => x.find(Boolean)===1)
assert.equal(rays.length,156)
const hist = xs => xs.reduce((o,n) => {o[n]=(o[n]??0)+1; return o},{})
const left = rays.map(x => rank(I.flatMap(j => I.flatMap(k => I.map(l =>
  lin(x,I.map(i => T[i][j][k][l])))))))
assert.deepEqual(hist(left),{6:1,8:155})
assert.deepEqual(rays[left.indexOf(6)],x3)
const planes = []
for (let i=0;i<4;i++) for (let j=i+1;j<4;j++) for (let d=0;d<5**(5-i-j);d++) {
  let h=d
  planes.push([i,j].map(q => I.map(u => {
    if (u===q) return 1
    if (u<q || u===j) return 0
    const a=h%5
    h=(h-a)/5
    return a
  })))
}
assert.equal(planes.length,806)
const planeRanks = planes.map(([x,y]) => {
  const n=rank([four(x,y,x,x),four(x,y,x,y),four(x,y,y,y)])
  assert.equal(n>0,two(x,y).some(Boolean))
  if (!n) assert.equal(rank([x,y,x2,x3]),2)
  return n
})
assert.deepEqual(hist(planeRanks),{0:1,1:30,2:25,3:750})
const hyper = rays.map(normal => {
  const i=normal.findIndex(Boolean)
  const H=I.filter(j => j!==i).map(j => lin([1,-normal[j]],[E[j],E[i]]))
  return rank(H.flatMap(x => H.flatMap(y => H.flatMap(z => H.map(w => four(x,y,z,w))))))
})
assert.deepEqual(hist(hyper),{1:1,6:5,8:150})
assert.deepEqual(rays[hyper.indexOf(1)],[1,1,1,1])
console.log('Fourth-layer ranks for 156 points, 806 planes, 156 hyperplanes:',hist(left),hist(planeRanks),hist(hyper))

const paired = (M,op) => basis.flatMap((x,i) => basis.slice(0,i).flatMap((y,j) =>
  op===two ? [[...two(x,y),...two(M[i],M[j])]] :
    basis.map((z,k) => [...three(x,y,z),...three(M[i],M[j],M[k])])))
let pass2=0,pass3=0
for (const a of [1,2,3,4]) for (const b of [1,2,3,4]) for (const c of [1,2,3,4]) {
  for (let i=0;i<125;i++) {
    const [d,e,f]=digits(i,3)
    const M=[x0,lin([a,d,e],[x1,x2,x3]),lin([b,f],[x2,x3]),lin([c],[x3])]
    const rows=paired(M,two)
    if (rank(rows)!==4 || ![1,2,3,4].some(h =>
        rank([...rows,[...R,...R.map(x => mod(x*h))]])===4)) continue
    pass2++
    if (rank(paired(M,three))!==8) continue
    pass3++
    assert.deepEqual(M,basis)
  }
}
assert.deepEqual([pass2,pass3],[16,1])
console.log('Normalized candidates, then degree two with r, then degree three:',4**3*125,pass2,pass3)

// E = <b_4,b_0,b_1> inside Y. Every bracket tensor of E may be
// evaluated on its image U in V. Rank tests identify the restrictions.
const U=[x0,lin([1,1],[E[0],x0]),lin([1,-1],[E[1],x0])]
assert.equal(rank(U),3)
assert.equal(rank([...U,[4,4,4,4],E[0],E[1]]),3)
const pairs=A => A.flatMap((x,i) => A.slice(0,i).map(y => two(x,y)))
const triples=A => A.flatMap((x,i) => A.slice(0,i).flatMap(y => A.map(z => three(x,y,z))))
const quads=A => A.flatMap((x,i) => A.slice(0,i).flatMap(y =>
  A.flatMap(z => A.map(w => four(x,y,z,w)))))
assert.deepEqual([rank(pairs(U)),rank(triples(U)),rank(quads(U))],[3,8,8])
const Egens = [p[0],p[1],ad(a,b)]
for (const n of [5,6]) assert.equal(rank(iter(gs(n-1),Egens).map(g => coord(g,n))),W[n].length)
const normals=times(125,h => digits(h,3)).filter(x => x.find(Boolean)===1)
assert.equal(normals.length,31)
for (const line of normals) {
  const x = lin(line,U)
  assert.equal(rank(U.flatMap(y => U.flatMap(z => U.map(w => four(x,y,z,w))))),8)
}
const coeff=[0,0,1,0,0,1,0,4,3]
assert.deepEqual(two(U[1],U[2]),R)
assert.deepEqual(lin(coeff,triples(U)),Tr)
const vectors=times(625,h => digits(h,4))
const Rs=new Set(times(5,h => R.map(x => mod(x*h)).join('')))
const stages=[[0,0],[0,0],[0,0]]
const baseRows=quads(U)
for (const x of vectors) for (const y of vectors) {
  const R1=two(x,y)
  if (!Rs.has(R1.join(''))) continue
  const A=[x0,x,y]
  if (rank(A)<3) continue
  const j=Number(R1.some(Boolean))
  stages[0][j]++
  const trImage=lin(coeff,triples(A))
  if (rank([sr,Tr,trImage])>2) continue
  stages[1][j]++
  const images=quads(A)
  if (rank(baseRows.map((row,i) => [...row,...images[i]]))!==8) continue
  stages[2][j]++
  assert.deepEqual(A,U)
}
assert.deepEqual(stages,[[480,1920],[0,8],[0,1]])
console.log('Rank-three substitutions on E with x0 fixed, by zero or nonzero image of r:',stages)
