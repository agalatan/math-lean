// research/burnside-star/rank/E27.mjs
// codex-8e3d · #207. See E27.md for conventions and replay.
import assert from 'node:assert/strict'
import {pathToFileURL} from 'node:url'
const load=rel=>import(pathToFileURL(process.cwd()+'/'+rel).href)
const {plus,mod,mul,inverse,bracket,one,five,span,U16,constraints,reversed}=
  await load('rank/Check27.mjs')
const {central,fifth}=await load('code/circuits/Jet.mjs')
const {v}=await load('code/Hww.mjs')

// Check27 reverses its five lifts in place for the reverse pentagon.
const marks=five.slice().reverse()
assert.deepEqual(marks.map(x=>x[0]),v)
const signed=marks.concat(marks.map(inverse))
function correction([g,u]){
  assert.deepEqual(g,one[0])
  return u
}
function evaluate(word,j=0){
  return correction([...word].map(c=>{
    const i='abcdeABCDE'.indexOf(c)
    assert(i>=0)
    return signed[mod(i+j)+(i>=5?5:0)]
  }).reduce(mul,one))
}
const digits=s=>[...s].map(Number)
function combination(rows,coeff){
  assert.equal(rows.length,coeff.length)
  return rows.reduce((z,x,i)=>plus(z,x,coeff[i]),one[1])
}
const belongs=(rows,x)=>span(rows.concat([x]))===span(rows)
const C=constraints.concat([reversed])
assert.equal(span(C),3)
assert.equal(span(U16.concat(C)),9)
const eq=(a,b)=>assert(belongs(C,plus(a,b,-1)))

const bridge=[
  'aBAAcdCEADCaD','aBBCBBdcEBAeD','aBcAeedeeCDbe','aBcaDCaECCDcda',
  'aCBEaaDEDeCdca','aCBaCEaCDcEcae','aBBeeBCAeBceeB','aBCecBEbEAbAea'
]
const R=bridge.map(w=>evaluate(w))
const c=plus(evaluate(bridge[1],1),R[1],-1)
const C1=C.concat([c])
const basis=R.slice(0,5).concat([c])
assert.equal(span(C.concat(basis)),9)
assert.equal(span(U16.concat(C1,R)),9)
const d=digits('31123142')
const hidden=['12322200','01213040','00143302'].map(digits)
for(const r of hidden){
  assert(belongs(C1,combination(R,r)))
  assert.equal(mod(r.reduce((s,n,i)=>s+n*d[i],0)),0)
}
assert.equal(span(hidden.map(r=>r.concat(one[1].slice(8)))),3)
for(const [i,w] of bridge.entries()){
  for(let j=1;j<5;j++)eq(evaluate(w,j),plus(R[i],c,j*d[i]))
}
console.log('E27 verified the eight shift orbits, the one-dimensional difference and the three kernel rows.')

// The StarLift §5 basis, evaluated on exactly the same marked lifts.
const diff=xs=>xs.slice(1).map((u,i)=>mul(u,inverse(xs[i])))
const [x]=marks,[y]=diff(marks),[b]=diff(diff(marks)),[h]=diff(diff(diff(marks)))
const left=(...xs)=>correction(xs.reduce(bracket))
const natural=[evaluate('acebd'),evaluate('adbec'),plus(R[1],R[2]),
  left(y,x,x,b),left(y,x,y,y),left(y,x,b,x),left(y,x,h),left(b,x,b)]
const basis5=natural.slice(0,4).concat([natural[7]])
assert.equal(span(C1.concat(basis5)),9)
assert.equal(span(U16.concat(natural)),9)
const same=(a,b)=>assert(belongs(C1,plus(a,b,-1)))
for(const [i,row] of ['00030','00022','00043'].entries()){
  same(natural[4+i],combination(basis5,digits(row)))
}
const factors=['ABab','ABaBB','ABabb','ABaB'].map(w=>central(fifth(w)))
assert.equal(span(C1.concat(factors,[natural[2]])),9)
for(const [i,row] of ['33003','30020','22000','43004'].entries()){
  same(factors[i],combination(basis5,digits(row)))
}
for(const [i,row] of ['102111','341130','320142','114103'].entries()){
  eq(factors[i],combination(basis,digits(row)))
}
same(combination(factors,digits('1010')),combination(basis5,digits('00003')))
same(combination(factors,digits('4112')),combination(basis5,digits('00020')))
console.log('E27 verified the two bracket directions and the four vertical powers.')

// Read both stars on short vertical roots. The triple for S_2 is exact
// already modulo C. The two-root version additionally factors out kc.
const root=q=>central(fifth(q))
const [u1,u2,u3,u4]=['ABBaB','ABBab','ABabb','ABBaBB'].map(root)
const triple=combination([u1,u2,u3],[1,1,3])
assert.deepEqual(natural[0],plus(triple,combination(C,[2,1,4])))
eq(natural[1],combination([u1,u2],[4,4]))
eq(plus(natural[0],c),combination([u4,factors[0]],[3,4]))
same(root('ABaBABab'),combination(basis5,digits('00004')))
same(root('ABaBAbaB'),combination(basis5,digits('00014')))
const diagonal=['00002113','00020210'].map(s=>combination(natural,digits(s)))
same(diagonal[0],combination(basis5,digits('00023')))
same(diagonal[1],combination(basis5,digits('00002')))
console.log('Verified both star evaluations, the two single-root probes and the diagonal bracket span.')

// codex-8e3d · #213. Retain all six directions before taking shift coinvariants.
export {C,c,natural}
