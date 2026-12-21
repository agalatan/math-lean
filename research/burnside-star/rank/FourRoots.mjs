// codex-8e3d · #207. Replay from research/burnside-star with bash rank/Four.sh.
// See FourRoots.md for the two different preimages and the filtration argument.
import assert from 'node:assert/strict'
import {pathToFileURL} from 'node:url'
const load = name => import(pathToFileURL(process.cwd() + '/' + name).href)
await load('rank/E27.mjs') // includes Check27 and the 13 independent constants for K
const {secondJet: jet} = await load('code/circuits/Jet.mjs')
jet.reset()
const {pivots, shift, word, collect, fifth} = jet
const mod = x => (x%5+5)%5
const zero = n => Array(n).fill(0)
const add = (x,y,c=1) => x.map((a,i) => mod(a+c*y[i]))
const range = [0,1,2,3,4]
class Space {
  constructor(rows=[]) {
    this.b = []
    this.rank = 0
    this.append(rows)
  }
  reduce(v,insert=false) {
    for(let i=0; i<v.length; i++) if(v[i]) {
      const row = this.b[i]
      if(row) v=add(v,row,-v[i])
      else if(insert) {
        const t=[0,1,3,2,4][v[i]]
        this.b[i]=v.map(x => x*t%5)
        this.rank++
        break
      }
    }
    return v
  }
  append(rows) {
    for(const v of rows)this.reduce(v,true)
    return this
  }
  rows() {return this.b.filter(Boolean)}
  has(v) {return !this.reduce(v).some(Boolean)}
  quotient(v) {return this.reduce(v).filter((_,i) => !this.b[i])}
}
const cut = (rows,n) => rows.map(v=>v.slice(0,n))
const rank = rows => new Space(rows).rank

// Project to the free columns of the three blocks (constant, linear, quadratic).
assert.deepEqual(jet.stats(),[31,51,84])
function compress(u) {
  const v=u.map(x=>x%5), out=[]
  for(let i=0;i<v.length;i++){
    const p=pivots[i]
    if(!p)out.push(v[i])
    else if(v[i]) {
      const f=5-v[i]
      for(let j=0;j<p.length;j+=2)v[p[j]]=(v[p[j]]+f*p[j+1])%5
    }
  }
  return out
}
const basis=[]
for(let i=0;i<jet.dim;i++){
  const e=jet.vector()
  if(!pivots[i]){
    e[i]=1
    basis.push([1,2].map(d=>compress(shift(e,d))))
  } else if(i<3*jet.N) {
    // All relations must be stable under both generator differences.
    const p=pivots[i]
    for(let j=0;j<p.length;j+=2)e[p[j]]=p[j+1]
    for(const d of [1,2])assert(!compress(shift(e,d)).some(Boolean))
  }
}
assert.equal(basis.length,84)
const difference = (v,k) => v.reduce((z,x,i)=>x?add(z,basis[i][k],x):z,zero(84))
const X = v=>difference(v,0), Y = v=>difference(v,1)
function cells(v) {
  const x=X(v), y=Y(v)
  return [x,y,X(x),Y(x),X(y),Y(y)]
}
assert.equal(rank(basis.flat()),53)

// Work in the preimage of the finite diagonal subgroup in the extension.
// The first three HWW coordinates vanish, hence the action on the kernel is trivial.
function pair(w) {
  const [g,e]=collect(w)
  assert(!g.slice(1,4).some(Boolean))
  return [[...g],compress(e)]
}
const line=g=>g.flatMap((e,i)=>Array(e).fill(i))
const one=[zero(35),zero(84)]
function mul([x,e],[y,f]) {
  const [g,t]=pair(line(x).concat(line(y)))
  return [g,add(t,add(e,f))]
}
const power=(a,n)=>Array(n).fill(a).reduce(mul,one)
function inverse(g) {
  const [x,e]=power(g,5)
  assert.deepEqual(x,one[0])
  const [y,f]=power(g,4)
  return [y,add(f,e,-1)]
}
const bracket=(x,y)=>mul(inverse(mul(y,x)),mul(x,y))
const inv=s=>[...s].reverse().map(c=>c.toUpperCase()===c?c.toLowerCase():c.toUpperCase()).join('')
const V=range.map(i=>'ABa'.repeat(i)+'B'.repeat(i)+'abA'+(i?'b'.repeat(i-1):'B')+'Aba'.repeat(i+1))
const dd=V.map((_,i)=>V[0].repeat(i)+V[2*i%5]+inv(V[0]).repeat(i+1)).slice(1)
const ds=dd.map(s=>pair(word(s)))
const [g0,j]=pair(word(dd.join('')))
assert.deepEqual(g0,one[0])
assert.deepEqual(ds.reduce(mul,one),[g0,j])

// Powers and commutators and their normal closure inside the preimage.
const b=[], residual=new Space()
function extend(z) {
  for(let i=1;i<=34;i++)if(z[0][i]){
    if(!b[i]){b[i]=z;return}
    for(let k=0;z[0][i];k++){assert(k<5);z=mul(z,b[i])}
  }
  residual.append([z[1]])
}
for(const x of ds) {
  extend(power(x,5))
  for(const y of ds)extend(bracket(x,y))
}
for(;;){
  const old=b.filter(Boolean)
  for(const x of old){
    extend(power(x,5))
    for(const y of [...old,...ds])extend(bracket(x,y))
  }
  if(old.length===b.filter(Boolean).length)break
}
assert.deepEqual(b.flatMap((x,i)=>[i]),[22,31])
const U=residual.rows()
assert.deepEqual([31,51,84].map(k=>rank(cut(U,k))),[2,3,5])
const S='ABaB ABBaB ABBabb ABB Abb ABabb ABaBB AABAb ABBAb AABaB AABB AABab ABABab AAB AABAbb ABABaB AAb AABaBB AAbAbb'.split(' ')
const T=S.slice(0,3), rest=S.slice(3)
const p=S.map(q=>compress(fifth(q)))
const col=S.map((q,i)=>cells(p[i]))
assert.equal(rank(cut(U.concat(p),31)),21)
assert.equal(rank(cut(col.flat(),51)),20)
assert.equal(rank(col.flat()),53)
const coeff=[2,4,3]
const r=coeff.reduce((v,c,i)=>add(v,p[i],-c),j)
assert(new Space(cut(U,31)).has(r.slice(0,31)))
assert(!new Space(cut(p,31)).has(j.slice(0,31)))
const [d1,d2,y]=ds
const z=mul(d1,inverse(power(y,2)))
const w=mul(mul(inverse(d2),d1),power(y,2))
const C=bracket(z,w), V3=bracket(y,bracket(y,z))
for(const a of [C,V3])assert.deepEqual(a[0],one[0])
assert.equal(rank(cut([C[1],V3[1]],31)),2)
const residualWord=add(add(r,C[1],-1),V3[1],-1)
assert(!residualWord.slice(0,31).some(Boolean))
console.log('Verified 19 independent type totals modulo U, 20 linear directions, totals 2 4 3 and 16 zeros.')


// Omitting even one zero-total root is impossible already at first order.
for(let i=T.length;i<S.length;i++) {
  const others=col.filter((_,k)=>k!==i).flat()
  assert(!new Space(cut(U.concat(others),51)).has(r.slice(0,51)),S[i])
}
console.log('All',rest.length,'zero-total roots forced in the linear quotient.')

// Difference from the unshifted column for stem a^u b^v [b,a]^w.
const choose = n => n*(n-1)/2
const comm = i => add(col[i][3],col[i][4],-1)
function delta(i,u,v,w=0){
  const [x,y,xx,,xy,yy]=col[i]
  let z=add(add(zero(84),x,u),y,v)
  z=add(add(add(z,xx,choose(u)),xy,u*v),yy,choose(v))
  return add(z,comm(i),w)
}
const passives=col.slice(3).flat()
const R=new Space(U.concat(passives,T.map((_,i)=>comm(i))))
assert.equal(R.rank,51)
const translates=T.map((_,i)=>range.flatMap(u=>range.map(v=>
  R.quotient(delta(i,u,v)).map(x=>x*coeff[i]%5))))
const target=R.quotient(r)
let count=0
for(const x of translates[0])for(const y of translates[1]){
  const t=add(add(target,x,-1),y,-1)
  for(const z of translates[2]){
    assert(z.some((a,i)=>a!==t[i]))
    count++
  }
}
assert.equal(count,15625)
console.log('No three single active placements in',count,'cases modulo passive and commutator directions.')

// The bound is attained in the quadratic quotient. Each passive contribution
// has three coordinates. A nonzero linear coordinate lets us choose just two
// stems with opposite coefficients, including the required quadratic term.
const directions=rest.map((q,k)=>{
  const i=k+3
  const [x,y,xx,,,yy]=col[i]
  const z=comm(i)
  assert.equal(rank(col[i]),3,q)
  assert.equal(rank(cut(col[i],51)),1,q)
  const triple=[x,xx,z]
  const answer=rank(triple)===3?triple:[y,yy,z]
  assert.equal(rank(answer),3,q)
  return answer
})
const split=add(add(add(delta(0,1,0),delta(0,3,0)),delta(1,2,0),4),delta(2,1,1),3)
assert(new Space(directions.flat().concat(T.map((_,i)=>comm(i)))).has(add(residualWord,split,-1)))
console.log('Quadratic quotient sharp bounds: 36 weighted columns, 37 signed occurrences.')

// The literal 42 letters have a different lift than the product of d_i.
const original='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
assert.equal(original.length,42)
const [gActual,actual]=pair(word('A'+original+'a'))
assert.deepEqual(gActual,one[0])
assert.deepEqual(actual,add(j,compress(fifth(V[0]))))
const {checkShort,shortTypes}=await load('rank/Short.mjs')
const types=shortTypes()
const vs=Object.fromEntries(types.map(q=>[q,compress(fifth(q))]))
checkShort({types,vs,basis,actual})

// Mixed two- and four-syllable roots, plus lifts of unbounded length.
const {checkMixed}=await load('rank/MixedFour.mjs')
checkMixed({Space,cells,fifth:q=>compress(fifth(q)),
  collectDigits:w=>{const [g,v]=collect(w);return [[...g],compress(v)]},
  literal:w=>{const [g,v]=pair(word(w));assert.deepEqual(g,one[0]);return v}
})
