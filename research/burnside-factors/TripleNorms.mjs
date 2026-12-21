// codex-8e3d, #343. Row letters a,b,c,d,e. Uppercase denotes inversion.
import assert from 'node:assert/strict'
import {letters,zero,bracket,plus,piv,close,reduce,first,reset,ranks,five,inv,line,sub,comm,value}
  from './ShiftTensors.mjs'
import {a as shift,h as x,inv as inverse,mul,pow,bracket as cm,first as slot,one}
  from '../burnside-pentagon/collect.mjs'

const certificates = [
  ['abaCBAACabccbABCbaCABAcbaacABCCBabcBAc',
   'abaCBA+a1 A+a3 C-a1 abc+d4 cbA+a4 BCb-ad2 aCABA+aba2 cb-a4 a-a2 acA+a4 BC-e1 CB-a1 abcBA+ab3 c-aba3'],
  ['bcaabbcBAbCBABaCbcbaBabCBAbcBACBCBabcBAA',
   'bc-a1 a-a1 abA-a1 abcBA+abd4 -b2 bCBA+a1 B-aC1 aCbcb-a4 aB+b3 -ab3 abCBA+a1 bcBA+ab4 CB-e1 CB-a1 abcBA+ab3 A-bcE4'],
  ['acAbCBAcaBCABabCBBAbcACacabACabcBCABabAcba',
   'acAbCBA+a1 c-a3 aBCA+ac1 B-a1 abCBBAA+aa1 -a1 abcA+a3 Cac-abd1 abA+a3 C-a1 abcBCA+ac1 B-a1 abA+a2 cb-a4 a-acA1'],
  ['BCABabCBBAbcACacabACabcAcbaBcbABCbaCBAABcbaBCabc',
   'BCA+ac1 B-a1 abCBBAA+aa1 -a1 abcA+a3 Cac-abd1 abA+a3 C-a1 abcA+adc4 cb-a4 aBcbA+a4 BCb-ad2 aCBA+a1 -d4 A+ad2 Bcb-a4 aBC-a1 abc-dcA2'],
  ['aCABCacABCAcabcACabc',
   'aCA+a4 BC-a2 acA+a4 BCAc-a1 abcA+a3 C-a1 abc-aC4'],
  ['aCBAcACabcABcbaBCabcAC',
   'aCBA+a1 cA+a3 C-a1 abcA+ad2 Bcb-a4 aBC-a1 abcA+a3 C-ad4']
]
function red(w) {
  const s=[]
  for(const t of w) if(s.at(-1)===inv(t)) s.pop(); else s.push(t)
  return s.join('')
}
function cyclic(w) {
  w=red(w)
  while(w && w[0]===inv(w.at(-1))) w=w.slice(1,-1)
  return w
}
function norm(r,k) {
  assert.ok(r.length<=3 && k>=1 && k<=4)
  return five.map(i=>[...r].map(t=>{
    const j='abcdeABCDE'.indexOf(t)
    assert.ok(j>=0)
    return 'abcdeABCDE'[(j+i*k)%5+(j<5?0:5)]
  }).join('')).join('')
}
for(const [w,p] of certificates) {
  const expr = /([+-])([abcdeABCDE]+)([1-4])/g
  const bare = p.replace(expr,'').replaceAll(' ','')
  assert.match(bare,/^[abcABC]+$/)
  assert.equal(cyclic(bare),w)
  const full = p.replace(expr,(_,s,r,k)=>s==='+'?norm(r,+k):inv(norm(r,+k)))
  assert.equal(red(full.replaceAll(' ','')),'')
}
const bases=certificates.map(([w])=>w)
const paired=bases.flatMap(w=>[w,sub(w,{a:'c',b:'b',c:'a'})])
const relations=paired.filter((_,i)=>i!==9)
  .concat([0,1,2,4].map(i=>sub(paired[i],{a:'aa',b:'bb',c:'cc'})))
assert.equal(relations.length,15)
console.log('Free norm certificates, lengths',bases.map(w=>w.length))

// Lower bound for the marked triple. Only exhibit distinct pivots.
// The upper bound below needs no assumption that these span the group.
const y=mul(shift,x,inverse(shift)), z=mul(shift,y,inverse(shift))
const bank=new Map(),table=[]
function add(g) {
  let i
  while((i=slot(g))>0 && bank.has(i)) g=mul(bank.get(i)[5-g[i]],g)
  if(i<0) return
  const t=pow(g,[0,1,3,2,4][g[i]])
  assert.equal(t[i],1)
  bank.set(i,five.map(j=>pow(t,j)))
  table.push(t)
}
for(const g of [x,y,z]) add(g)
for(let i=0;i<table.length;i++) for(let j=0;j<i;j++) add(cm(table[i],table[j]))
assert.equal(bank.size,31)
for(const w of relations) {
  assert.deepEqual(mul(one,...[...w].map(c=>{
    const t=[x,y,z]['abc'.indexOf(c.toLowerCase())]
    return c<'a'?inverse(t):t
  })),one)
}
console.log('HWW lower bound',bank.size,'distinct pivots')

// In each degree bound the dimension of the simple brackets modulo leading
// relations. Reset restores the fifth-power span. Never conjugate a test row.
const vectors=relations.map(value)
for(const v of vectors) close(v)
assert.deepEqual(ranks(),[10,46,112,312])
const N=piv.filter(Boolean)
function restore(rows) {
  reset()
  for(const v of rows) close(v,false)
}
let basis=letters
const dims=[3]
for(let k=2;k<=7;k++) {
  const candidates=basis.flatMap(v=>letters.map(t=>bracket(v,t)))
  if(k<4) {
    // At degrees two and three use all brackets and Witt's bounds.
    dims.push(k===2?3:8)
    basis=candidates
    continue
  }
  const end=(3**(k+1)-1)/2
  // Use only terms through this degree. A pivot with a larger slot
  // is irrelevant, including those in the initial fifth-power space.
  reset()
  for(const v of N) {
    const w=v.slice(); w.fill(0,end)
    close(w,false)
  }
  basis=candidates.filter(v=>reduce(v).subarray(0,end).some(Boolean) && close(v,false))
  dims.push(basis.length)
}
assert.deepEqual(dims,[3,3,8,8,5,4,0])
console.log('Triple lower central factors',dims)

// For the central extension first impose all fifth powers, then kill
// the differences of conjugation on the normal relation space.
reset()
for(const x of N) for(const t of letters) close(bracket(x,t),false)
const C=piv.filter(Boolean)
assert.deepEqual(ranks(),[0,44,109,312])
assert.equal(N.length-C.length,15)
assert.ok(five.every(q=>first(value(line(q)))===-1))
console.log('Central kernel dimension',N.length-C.length,'all five lines trivial')

// The entire seventh layer is already in the third commutators.
let stage=N
for(let d=1;d<=3;d++) {
  reset()
  for(const x of stage) for(const t of letters) close(bracket(x,t),false)
  stage=piv.filter(Boolean)
}
assert.deepEqual(ranks(),[0,21,45,312])
assert.equal(stage.length,66+312)
function descend(x,k) {
  if(!x.some(Boolean)) return
  if(k===7) return assert.equal(first(x),-1)
  for(const t of letters) descend(bracket(x,t),k+1)
}
for(const t of letters) descend(t,1)
for(const q of [0,1,2]) close(value(line(q)))
for(const q of [3,4]) assert.equal(first(value(line(q))),-1)
reset()
for(const q of [0,1,2]) close(value(line(q)))
for(const q of [3,4]) assert.equal(first(value(line(q))),1451)
console.log('J2 line depth exactly three modulo the known lines')

// Coefficients in the 15-dimensional central kernel.
restore(C)
const u='abAABabaBAAbaB'
const w=sub('bbybyBYYBBYYbbYbYByyBByy',{b:'a',y:'b'})
let E='a'
for(let i=0;i<4;i++) E=comm(E,'b')
assert.equal(first(value(comm(E,'b'))),-1)
const target=value('C'+u+'c'+inv(w))
const coordinates=[0,3,4,0,4,0,0,0,0,1,1,0,2,1,1]
assert.equal(coordinates.filter(Boolean).length,8)
const sum=vectors.reduce((v,r,i)=>plus(v,coordinates[i],r),zero())
assert.deepEqual(reduce(sum),reduce(target))
assert.notEqual(first(target),-1)
for(const i of five.slice(1)) for(const j of five.slice(1)) for(const k of five.slice(1)) {
  const t=sub(u,{a:'a'.repeat(i),b:'b'.repeat(j)})
  const scalar=(k*i**3*j**2)%5
  const err=comm(t,'c'.repeat(k)+'b'.repeat(k))+inv(E.repeat(2*scalar%5))
  assert.deepEqual(reduce(value(err)),reduce(plus(zero(),scalar,target)))
}
console.log('Witness vector',coordinates.join(''),'and 64 scalar multiples')

export {relations,red,restore,N,C}
