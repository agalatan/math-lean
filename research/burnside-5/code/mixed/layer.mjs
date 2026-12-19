// codex-8e3d, #70. Independent replay of the Mixed class-five model.
// Run with node layer.mjs. Only the joint test reads a file (forms.json).
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

const five = [0, 1, 2, 3, 4], alpha = 'abcdeABCDE', tree = [10, 14, 4, 22]
const inv = w => w.slice().reverse().map(i => -i)
const comm = (u, v) => [...inv(u), ...inv(v), ...u, ...v]
const markers = s => [...s].map(a => {
  const j = alpha.indexOf(a)
  assert(j >= 0)
  return (j < 5 ? 1 : -1) * (26 + j % 5)
})
function path(w, step, start, repeats = 5) {
  let i = start
  const p = []
  for (let r = 0; r < repeats; ++r) for (const a of w) {
    const j = alpha.indexOf(a), d = (j + r*step) % 5
    assert(j >= 0)
    if (j >= 5) i = (i + 5 - d) % 5
    const e = 5*i + d + 1
    if (!tree.includes(e)) p.push(j < 5 ? e : -e)
    if (j < 5) i = (i + d) % 5
  }
  assert.equal(i, start)
  return p
}
const seed = [['A',4], ['A',3], ['A',2], ['A',1], ['AA',4], ['AA',2],
              ['AB',0], ['Ac',1], ['d',0], ['aD',2], ['ac',1], ['aC',1], ['ad',2]]
const eq = seed.flatMap(([w,k]) => five.map(i => path(w,k,i)))
for (const [j,w] of ['a','BAba','DcDe','EdEa','AeAb'].entries())
  eq.push([...path(w,0,0,1), -26-j])
assert.equal(eq.length, 70)
const edges = Array.from({length:25}, (_,j) => j+1).filter(j => !tree.includes(j))
const reciprocal = [0,1,3,2,4]
function add(x,y,t=1) {
  for (let j = 0; j < x.length; ++j) x[j] = (x[j] + t*y[j]) % 5
  return x
}

// A left inverse of the 70 by 21 exponent sum matrix. Keep the row
// operations so we can take products of relators in the correction step.
const matrix = eq.map((w,j) => {
  const v = new Uint8Array(21 + eq.length)
  v[21+j] = 1
  for (const a of w) if (Math.abs(a) <= 25) {
    const h = edges.indexOf(Math.abs(a))
    assert(h >= 0)
    v[h] = (v[h] + (a > 0 ? 1 : 4)) % 5
  }
  return v
})
for (let j = 0; j < 21; ++j) {
  const r = matrix.findIndex((v,i) => i >= j && v[j])
  assert(r >= j)
  const tmp = matrix[r]
  matrix[r] = matrix[j]
  matrix[j] = tmp.map(a => a * reciprocal[tmp[j]] % 5)
  for (const [i,v] of matrix.entries()) if (i !== j && v[j]) add(v,matrix[j],5-v[j])
}
for (const [i,v] of matrix.entries())
  for (let j = 0; j < 21; ++j) assert.equal(v[j],Number(i === j))

// J^6 = 0. Index the nonempty tensors by appending letters via i -> 5*i+j.
// A vector represents a tensor or the positive-degree part of a unit.
const begin = [0,1,6,31,156,781,3906]
const zeros = () => new Uint8Array(begin[6])
const degree = zeros()
for (let i=1; i<=5; ++i) degree.fill(i,begin[i],begin[i+1])
const X = five.map(i => { const v=zeros(); v[i+1]=1; return v })
function mul(x,y) {
  const z = zeros()
  for (let j=1; j<781; ++j) if (y[j]) {
    const scale=5**degree[j], stop=begin[6-degree[j]]
    for (let i=1; i<stop; ++i) if (x[i]) {
      const k=i*scale+j
      z[k]=(z[k]+x[i]*y[j])%5
    }
  }
  return z
}
const unit = (x,y) => add(add(mul(x,y),x),y)
const val = Array.from({length:31}, zeros)
for (const j of five) {
  let k=0
  for (const a of [1,3,1,4]) {
    k=5*k+j+1
    val[26+j][k]=a
  }
}
function refresh() {
  for (let j=1; j<=30; ++j) {
    const t=val[j]
    let z=zeros()
    for (let i=0; i<5; ++i) z=add(zeros(),add(mul(z,t),t),4)
    val[-j]=z
    assert.deepEqual(unit(z,t),zeros())
  }
}
const evaluate = w => w.reduce((v,j) => unit(v,val[j]), zeros())
// If an edge value is correct through degree m-1, the leading errors
// in the relations are the exponent matrix times the edge errors.
// Correct all edge values with products of marker words, staying inside
// the generated group. Agreement with a solution is proved in the note.
for (let m=1; m<=5; ++m) {
  refresh()
  const errors = eq.map(evaluate)
  const powers = errors.map(e => {
    const e2=unit(e,e)
    return [null,e,e2,unit(e2,e),unit(e2,e2)]
  })
  for (const [i,a] of edges.entries()) for (let j=0; j<eq.length; ++j) {
    const b=matrix[i][21+j]
    if (b) val[a]=unit(val[a],powers[j][5-b])
  }
}
refresh()
const log = w => logarithm(evaluate(w))
function logarithm(u) {
  assert(!u.slice(0,6).some(Boolean))
  return add(u, mul(u,u), 2)
}

// Echelon basis closed under brackets with X_j. Rows retain their initial
// column, so a shallow copy is enough to extend a finished space.
const pivot = x => x.findIndex(Boolean)
function bracket(x,j) {
  const z=zeros()
  for (let i=1; i<781; ++i) if (x[i]) {
    const a=5*i+j,b=j*5**degree[i]+i
    z[a]=(z[a]+x[i])%5
    z[b]=(z[b]+5-x[i])%5
  }
  return z
}
class Space {
  constructor(other) { this.rows=other ? other.rows.slice() : [] }
  reduce(v) {
    const x=v.slice()
    for(let i=1;i<x.length;++i) if (x[i] && this.rows[i]) {
      const {r,at}=this.rows[i], a=5-x[i]
      for (const j of at) x[j]=(x[j]+a*r[j])%5
    }
    return x
  }
  insert(v) {
    const r=this.reduce(v), i=pivot(r)
    if (i<0) return
    const a=reciprocal[r[i]],at=[]
    for(let j=i;j<r.length;++j) if(r[j]) {r[j]=r[j]*a%5;at.push(j)}
    this.rows[i]={r,at}
    return r
  }
  close(v) {
    const r=this.insert(v)
    if(r && pivot(r)<781)for (let j=1;j<=5;++j)this.close(bracket(r,j))
  }
  check() {
    for(const entry of this.rows.slice(1,781)) if(entry)
      for(let j=1;j<=5;++j)assert.equal(pivot(this.reduce(bracket(entry.r,j))),-1)
  }
  ranks(){return five.map(i=>this.rows.slice(begin[i+1],begin[i+2]).filter(Boolean).length)}
}
const symmetric = new Map()
for (let i=781;i<3906;++i) {
  let counts=[0,0,0,0,0]
  for(let k=i;k>0;k=Math.floor((k-1)/5)) ++counts[(k-1)%5]
  const key=counts.join('')
  if(!symmetric.has(key))symmetric.set(key,zeros())
  symmetric.get(key)[i]=1
}
assert.equal(symmetric.size,126)
const free=new Space()
for(const x of X)free.close(x)
assert.deepEqual(free.ranks(),[5,10,40,150,624])
const I=new Space()
for(const x of symmetric.values()) {free.close(x);I.close(x)}
free.check()
assert.deepEqual(free.ranks(),[5,10,40,150,629])
const orderLog=J=>free.rows.filter(Boolean).length-J.rows.filter(Boolean).length
for(const w of eq) I.close(log(w))
I.check()
assert.deepEqual(I.ranks(),[0,5,30,134,617])
console.log('Seed',I.ranks())

// Scan each cyclic word up to inversion. Normal closure makes this valid.
function* roots(n, prefix='') {
  if (!n) {yield prefix; return}
  for(const a of alpha) if (!prefix || (alpha.indexOf(a)+5)%10!==alpha.indexOf(prefix.at(-1)))
    yield* roots(n-1,prefix+a)
}
const seen=new Map()
function row(w,k,i) {
  const edges=path(w,k,i)
  let hit=seen.get(edges.join(','))
  if(!hit) {
    hit={test:null}
    for(const v of [edges,inv(edges)])for(let h=0;h<=v.length;h++)
      seen.set(v.slice(h).concat(v.slice(0,h)).join(','),hit)
    hit.test=log(edges)
  }
  return hit
}
let nshort=0
for(const n of [1,2])for(const w of roots(n))for(const k of five)for(const i of five) {
  I.close(row(w,k,i).test)
  ++nshort
}
assert.equal(nshort,2500)
I.check()
assert.deepEqual(I.ranks(),[0,5,31,138,620])
console.log('All short loops',nshort,I.ranks())
const c=[28],d=[29],r=comm(c,d),z=comm(r,c),zd=comm(r,d),W=path('aab',3,0)
const residue=w=>I.reduce(log(w))
const triple=residue(z)
assert.equal(pivot(triple),1304)
assert.equal(pivot(residue(r)),49)
assert.deepEqual(triple,residue(zd))
assert.deepEqual(W,[1,1,2,9,24,15,7,12,18,5,25,16,18,3])
assert.deepEqual(triple,residue(comm(W,c)))
assert.deepEqual(triple,residue([...comm(W,d),...comm(W,d)]))
for(let j=26;j<=30;++j)assert.equal(pivot(residue(comm(z,[j]))),-1)
const cancel=w=>w.reduce((a,j)=>{if(a.at(-1)===-j)a.pop();else a.push(j);return a},[])
assert.deepEqual(cancel([...markers('DCdC'),...inv(markers('CDCd'))]),cancel(z))
const IW=new Space(I)
IW.close(log(W))
IW.check()
assert.deepEqual(IW.ranks(),[0,5,32,139,621])
assert.equal(pivot(IW.reduce(triple)),-1)
assert.equal(pivot(IW.reduce(log(r))),49)
assert.deepEqual([orderLog(I),orderLog(IW)],[40,37])
console.log('With W',IW.ranks())

// Scan all placements of every freely reduced three-letter row root.
// Only the normal closure, not the value of the element, is invariant
// under cyclic rotation or inversion of its edge path.
const shift=(w,k)=>[...w].map(c=>{const j=alpha.indexOf(c);return alpha[(j+k)%5+(j<5?0:5)]}).join('')
const t=(i,j)=>path(shift('Ba'.repeat((5+j)%5)+'BaBc'+'Ab'.repeat((5+j)%5),(5+i)%5),0,0,1)
const q=t(0,0)
const rhs=comm([...q,...q,...t(1,-1)],t(-1,-2))
const goal=markers('bDcdCB')
const diff=log([...goal,...inv(rhs)])
console.log('Witness discrepancy pivots',pivot(I.reduce(diff)),pivot(IW.reduce(diff)))
assert.equal(pivot(I.reduce(diff)),53)
assert.equal(pivot(IW.reduce(diff)),53)
const all=new Space(I), placed=new Map()
let num=0,kill=0,witness=0
for(const w of roots(3))for(const k of five)for(const i of five) {
  const hit=row(w,k,i)
  if(!hit.result) {
    const J=new Space(I)
    const v=I.reduce(hit.test)
    J.close(v)
    all.close(v)
    const kills=pivot(J.reduce(triple))<0
    const solves=pivot(J.reduce(diff))<0
    const ranks=J.ranks().map((a,j)=>a-I.ranks()[j])
    const key=[...ranks.slice(2),kills?'z':'-',solves?'T':'-'].join(' ')
    if(!placed.has(key))placed.set(key,{count:0,sample:[w,k,i]})
    hit.root=[w,k,i]
    hit.vectors=J.rows.flatMap((e,j)=>e&&!I.rows[j]?[e.r]:[])
    for(const r of hit.vectors)if(pivot(r)<781)
      for(let j=1;j<=5;++j) assert.equal(pivot(J.reduce(bracket(r,j))),-1)
    hit.result={kills,solves,key}
  }
  ++num
  if(hit.result.kills)++kill
  if(hit.result.solves)++witness
  ++placed.get(hit.result.key).count
}
all.check()
assert.deepEqual([num,kill,witness],[20250,9600,0])
assert.deepEqual([...placed].map(([k,v])=>[k,v.count]).sort(),[
  ['0 0 0 - -',8730],['0 1 0 - -',1920],['1 1 1 z -',9600]])
assert.deepEqual(all.ranks(),[0,5,33,142,625])
assert.equal(pivot(all.reduce(diff)),-1)
console.log('Triples',num,kill,witness,placed)
console.log('All triples',all.ranks(), 'witness pivot', pivot(all.reduce(diff)))

// Compress the new normal closures to the 11 dimensions added by the scan.
const cols=all.rows.flatMap((v,i)=>v&&!I.rows[i]?[i]:[])
assert.equal(cols.length,11)
assert.equal(orderLog(all),29)
function compress(v) {
  const x=I.reduce(v)
  return cols.map(j=>x[j])
}
function space(basis){
  const rows=[]
  for(const a of basis) {
    const r=a.slice()
    for(const v of rows) {
      const t=r[pivot(v)]
      if(t)add(r,v,5-t)
    }
    const p=pivot(r)
    if(p<0)continue
    const v=r.map(x=>x*reciprocal[r[p]]%5)
    for(const w of rows)if(w[p])add(w,v,5-w[p])
    rows.push(v)
    rows.sort((a,b)=>pivot(a)-pivot(b))
  }
  return rows
}
const spaces=new Map()
for(const hit of new Set(seen.values())) if(hit.result) {
  const rows=space(hit.vectors.map(compress))
  const key=rows.map(v=>v.join('')).join(',')
  if(!spaces.has(key))spaces.set(key,{rows,root:hit.root,vectors:hit.vectors})
}
console.log('Distinct spaces',spaces.size)
assert.equal(spaces.size,215)
const target=compress(diff)
const subspaces=[...spaces.values()].filter(h=>h.rows.length)
assert.equal(subspaces.length*(subspaces.length-1)/2,22791)
let n2=0
for(const [i,s] of subspaces.entries())for(let j=0;j<i;++j){
  const h=subspaces[j]
  const rows=space([...s.rows,...h.rows])
  if(space([...rows,target]).length===rows.length){
    if(!n2)console.log('Example pair',s.root,h.root)
    n2++
  }
}
assert.equal(n2,20)
console.log('Pairs giving the exact witness',n2)
const example=new Space(I)
example.close(log(path('acB',3,0)))
example.close(log(path('abA',1,4)))
assert.equal(pivot(example.reduce(diff)),-1)


// Subgroup tests for H and H'. The latter is the normal closure in H
// of commutators of generators. The former also needs the kernel of
// the map on linear terms.
function subgroupSpaces(words) {
  const generators=words.map(w=>[evaluate(w),evaluate(inv(w))])
  function normal(v) {
    const r=derived.insert(v)
    if(!r||pivot(r)>=781)return
    for(const [g,h] of generators) {
      // (1+h)r(1+g)-r, where 1+h is inverse to 1+g.
      const z=mul(h,r)
      normal(add(z,mul(add(r.slice(),z),g)))
    }
  }
  const derived=new Space(I)
  for(const [i,[a,b]] of generators.entries())for(let j=0;j<i;++j){
    const [c,d]=generators[j]
    normal(logarithm(unit(unit(unit(b,d),a),c)))
  }
  const kernel=space(generators.map(([g],i)=>[
    ...g.slice(1,6), ...generators.map((_,j)=>Number(j===i))
  ])).filter(v=>pivot(v)>=5)
  const subgroup=new Space(derived)
  for(const row of kernel){
    const w=row.slice(5).flatMap((a,i)=>Array(a).fill(words[i]).flat())
    subgroup.insert(log(w))
  }
  return {derived,subgroup,rank:words.length-kernel.length}
}
const full=subgroupSpaces(five.flatMap(i=>five.map(j=>t(i,j))))
const small=subgroupSpaces([q,t(1,-1),t(-1,-2),t(-1,-1),t(-2,-1),t(-2,-2)])
for(const group of [full,small]){
  assert.equal(group.rank,3)
  assert.deepEqual(group.derived.ranks(),[0,5,34,140,622])
  assert.deepEqual(group.subgroup.ranks(),[0,7,35,140,622])
}
const gain=K=>K.rows.filter(Boolean).length-I.rows.filter(Boolean).length
assert.equal(gain(full.derived),7)
assert.equal(gain(full.subgroup)+full.rank,13)
console.log('Both sets generate H of log order 13, derived log order 7')
const goalLog=log(goal)
for(const [what,K] of [['derived',full.derived],['subgroup',full.subgroup]]){
  // Project the eleven-dimensional increment to logarithms modulo K.
  const plus=new Space(K)
  for(const j of cols)plus.insert(all.rows[j].r)
  assert.equal(pivot(plus.reduce(goalLog)),-1)
  const indices=plus.rows.flatMap((v,i)=>v&&!K.rows[i]?[i]:[])
  const project=v=>{
    const y=K.reduce(v)
    return indices.map(i=>y[i])
  }
  const target=project(goalLog), projected=subspaces.map(h=>h.vectors.map(project))
  const solves=rows=>space([...rows,target]).length===space(rows).length
  let singles=0,pairs=0
  for(const [i,rows] of projected.entries()){
    if(solves(rows))singles++
    for(let j=0;j<i;++j)if(solves([...rows,...projected[j]]))pairs++
  }
  assert.equal(pivot(K.reduce(goalLog)),1305)
  assert.equal(indices.length,9)
  assert.equal(singles,0)
  assert.equal(pairs,832)
  console.log(what,'pivot',pivot(K.reduce(goalLog)),'solving single/pair',singles,pairs)
}

// Recount probes in normal form c^a m^b r^k z^l with m=c^-1 d.
// Right multiplication by c conjugates m to m/r and r to rz.
const pairs=[new Map(),new Map()], binary=new Set()
function visit([a,b,k,l],tensor,side,left) {
  for(const [i,map] of pairs.entries()){
    const key=[a,b,k,l].slice(0,4-i).join('')
    map.set(key,1+(map.get(key)||0))
  }
  binary.add(tensor.join(''))
  if(!left)return
  for(const gen of side===null?[0,1]:[side]) {
    let v=[a,b,k,l],u=tensor.slice()
    for(let n=1;n<=4;++n) {
      const [x,y,j,h]=v
      v=[(x+1)%5,(y+gen)%5,(j+5-y)%5,(h+j)%5]
      for(let t=15;t>=1;--t)u[2*t+gen]=(u[2*t+gen]+u[t])%5
      visit(v,u,1-gen,left-1)
    }
  }
}
const identity=new Uint8Array(32)
identity[1]=1
visit([0,0,0,0],identity,null,4)
function census(g) {
  const values=[...g.values()]
  assert.equal(values.reduce((a,b)=>a+b),681)
  return [g.size,values.reduce((a,b)=>a+b*(b-1)/2,0)]
}
assert.deepEqual(pairs.map(census),[[363,384],[125,1696]])
assert.equal(binary.size,681)
assert.equal(census(pairs[1])[1]-census(pairs[0])[1],1312)
console.log('Probe counts',pairs.map(census),'binary distinct',binary.size)

// Mixed note finite marking, checked independently by rhs.mjs. Attach
// coordinates to commutators in order 01, 02, 12, 03, 04, 05.
const six=[q,t(1,-1),t(-1,-2),t(-1,-1),t(-2,-1),t(-2,-2)]
const alt=new Space(I)
alt.close(log(path('abb',0,0)))
alt.close(log(path('aac',0,0)))
const power=(w,n)=>Array(n).fill(w).flat()
const pair=ij=>comm(six[+ij[0]],six[+ij[1]])
const other=['01','02','03','04','05','12'].flatMap((a,i)=>power(pair(a),[2,2,3,4,3,1][i]))
assert.equal(pivot(alt.reduce(log([...goal,...inv(other)]))),-1)
assert.notEqual(pivot(alt.reduce(diff)),-1)
const labels=['01','02','12','03','04','05']
const matrixR={'13':'314100','14':'041010','15':'223001','23':'222100','24':'131010',
               '25':'404001','34':'232410','35':'000401','45':'141041'}
const kernel=new Space(I)
const gs=six.map(w=>[evaluate(w),evaluate(inv(w))])
function force(v) {
  const b=kernel.insert(v)
  if(!b||pivot(b)>=781)return
  for(const [g,h] of gs){
    const l=mul(h,b)
    force(add(l,mul(add(b.slice(),l),g)))
  }
}
for(const [a,coordinates] of Object.entries(matrixR)){
  const w=labels.flatMap((b,i)=>power(pair(b),+coordinates[i]))
  force(log([...pair(a),...inv(w)]))
}
assert.deepEqual(kernel.ranks(),[0,5,31,138,621])
for(const a of labels)for(const [g,h] of gs){
  const b=log(pair(a)),l=mul(h,b)
  force(add(l,mul(add(b.slice(),l),g)))
}
assert.equal(gain(kernel),1)
assert.equal(pivot(kernel.reduce(triple)),-1)
const forms=JSON.parse(readFileSync(new URL('forms.json',import.meta.url),'utf8'))
assert.equal(forms.length,25)
for(const [index,[u,v]] of forms.entries()) {
  const basisWord=six.flatMap((w,i)=>power(w,u[i]))
  const central=labels.flatMap((a,i)=>power(pair(a),v[i]))
  const discrepancy=log([...t(Math.floor(index/5),index%5),...inv([...basisWord,...central])])
  force(discrepancy)
}
assert.equal(gain(kernel),1)
console.log('All 25 marked words respect the finite normal forms modulo z')
const augment=new Space(kernel)
for(const j of cols)augment.insert(all.rows[j].r)
const lines=augment.rows.flatMap((v,i)=>v&&!kernel.rows[i]?[i]:[])
function proj(v){
  const y=kernel.reduce(v)
  return lines.map(i=>y[i])
}
const adj=proj(diff), projected=subspaces.map(h=>h.vectors.map(proj))
let nJoint=0
for(const [i,tgt] of projected.entries())for(let j=0;j<i;++j){
  const u=[...tgt,...projected[j]]
  if(space([...u,adj]).length===space(u).length){
    const v=[...subspaces[i].rows,...subspaces[j].rows]
    assert.equal(space([...v,target]).length,space(v).length)
    nJoint++
  }
}

assert.equal(lines.length,10)
assert.equal(nJoint,20)
console.log('Pairs with a simultaneous RHS',nJoint,'kernel rank',gain(kernel))

// The fewest individually placed three-letter norms that recover ALL of
// the class-five information. Factor the increment by its action differences.
const relations=cols.map(j=>all.rows[j].r)
const action=space(relations.flatMap(v=>five.map(i=>compress(bracket(v,i+1)))))
const minimal=[]
let spanning=action
for(const h of subspaces){
  assert(space([...action,...h.rows]).length<=action.length+1)
  const next=space([...spanning,...h.rows])
  assert(next.length<=spanning.length+1)
  if(next.length>spanning.length){
    minimal.push(h.root)
    spanning=next
  }
}
console.log("Action",action.length,"minimum",minimal.length,JSON.stringify(minimal))
const test=new Space(I)
for(const [w,k,i] of minimal)test.close(log(path(w,k,i)))
test.check()
assert.deepEqual(test.ranks(),all.ranks())
for(const v of relations)assert.equal(pivot(test.reduce(v)),-1)
assert.equal(action.length,5)
assert.equal(spanning.length,11)
assert.deepEqual(minimal,[['aab',0,0],['aab',3,0],['aab',4,0],
                          ['aac',1,0],['aaB',3,0],['aba',2,0]])
