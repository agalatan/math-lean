// research/burnside-star/lifts/IndexFive.mjs
// codex-2127. Ordinary descent is open. Checks on the proposed finite target.
import assert from 'node:assert/strict'
const mod=x=>(x%5+5)%5, seq=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const sum=a=>a.reduce((x,y)=>x+y,0)
const unit=(n,i)=>seq(n,j=>+(i===j))
const add=(x,y,n=1)=>x.map((a,i)=>mod(a+n*y[i]))
const same=(x,y)=>x.every((a,i)=>a===y[i])
const mat=f=>seq(6,i=>seq(6,j=>f(i,j)))
const multiply=(a,b)=>mat((i,j)=>mod(sum(a[i].map((x,k)=>x*b[k][j]))))
const I=mat((i,j)=>+(i===j)), X=mat((i,j)=>+(j===i||j===i+1))
const pow=(a,n)=>seq(n,()=>a).reduce(multiply,I)
const column=v=>mat((i,j)=>j===5&&i<4?v[3-i]:I[i][j])
const shift=a=>add(a,[0,...a.slice(0,-1)])
const E=seq(625,i=>seq(4,j=>Math.floor(i/5**j)%5))
const H=unit(4,3)
for(const v of E)assert.deepEqual(multiply(X,column(v)),multiply(column(shift(v)),X))
assert.deepEqual(pow(X,5),column(H))
const all=new Set()
for(let i=0;i<5;i++){
  const a=pow(X,i),target=column(add(unit(4,-1),H,i))
  for(const v of E){
    const y=multiply(column(v),a)
    all.add(y.flat().join(''))
    assert.deepEqual(pow(y,5),target)
  }
}
assert.equal(all.size,3125)
const topOrbit=x=>{
  const result=[]
  for(let i=0;i<5;i++){ result.push(x[3]);x=shift(x) }
  return result
}
const columns=seq(5,i=>{
  const matches=E.filter(x=>same(topOrbit(x),add(unit(5,0),unit(5,i),-1)))
  assert.equal(matches.length,1)
  assert.equal(!!matches[0][0],!!i)
  return matches[0]
})
console.log('Matrix orders and Newton columns checked',columns.map(a=>a.join('')))

// Given five rows of letter counts in positions modulo 5, test each column
// of the full linear identity. The cyclic contribution X^(5n) is separate.
// In each position the row sum is n. The diagonal sums have a common value.
for(let i=0;i<5;i++)for(let l=0;l<5;l++){
  let a=columns[i]
  for(let j=0;j<l;j++)a=shift(a)
  assert.deepEqual(topOrbit(a),seq(5,d=>mod(+(mod(l+d)===0)-+(mod(l+d)===i))))
}

// Rebuild the module in k[s,t]/(s^4,t^4), in coordinates 4*i+j for s^i t^j.
const mono=i=>unit(16,i), raw=seq(16,mono), zero=mono(-1)
const times=(a,b)=>{
  const out=zero.slice()
  for(let i=0;i<16;i++)for(let j=0;j+i<16;j++)
    if(i%4+j%4<4)out[i+j]=mod(out[i+j]+a[i]*b[j])
  return out
}
const power=(a,n)=>seq(n,()=>a).reduce(times,mono(0))
const S=add(mono(0),mono(4)),T=add(mono(0),mono(1))
const R=i=>seq(i,l=>power(T,l)).reduce((x,y)=>add(x,y),zero)
const F=j=>seq(5,i=>times(power(S,i),R(i*j%5))).reduce((x,y)=>add(x,y),zero)
function span(rows){
  const piv=[]
  function reduce(a){
    for(let i=0;i<a.length;i++)if(a[i]&&piv[i])a=add(a,piv[i],-a[i])
    return a
  }
  for(const a of rows){
    const x=reduce(a),i=x.findIndex(Boolean)
    if(i>=0)piv[i]=x.map(j=>mod(j*[0,1,3,2,4][x[i]]))
  }
  return {dim:piv.filter(Boolean).length,has:a=>!reduce(a).some(Boolean)}
}
const ideal=gens=>gens.flatMap(x=>raw.map(b=>times(x,b)))
const p=F(2),q=F(3),e=mono(13)
const core=ideal([F(1),F(4)]), space=span(core)
assert.equal(space.dim,7)
const actions=[2,3].map(j=>{
  const h=add(times(S,power(T,j)),mono(0),-1)
  assert(space.has(times(h,F(j))))
  assert(span([...core,e]).has(add(power(h,3),F(5-j),j===2?-1:1)))
  assert(space.has(add(power(h,4),e,-4*j*(1-j*j))))
  return h
})
const cases=[[],[e],[q],...seq(5,c=>[add(p,q,c)]),[p,q]]
for(const extra of cases){
  const kernel=[...core,...ideal(extra)],K=span(kernel)
  const m=16-K.dim
  const flags=actions.map((h,i)=>{
    const a=F(2+i),b=F(3-i)
    const blocked=r=>span([...kernel,...ideal([power(h,r)])]).has(a)
    const cyclic=!blocked(1),maps=!blocked(4)
    assert.equal(maps,!K.has(a))
    const h4=span([...kernel,...ideal([power(h,4)])])
    assert.equal(16-h4.dim,Math.min(m,8))
    const h3=span([...kernel,...ideal([power(h,3)])])
    assert.equal(h3.dim-h4.dim,+!K.has(b))
    const onto=maps&&!K.has(b)
    if(m===7&&onto)assert(blocked(3)&&!cyclic)
    return {cyclic,onto}
  })
  assert.equal(flags[0].onto,flags[1].onto)
  assert.equal(flags[0].cyclic||flags[1].cyclic||flags[0].onto,m>=7)
  const lines=seq(5,c=>[1,c]).concat([[0,1]])
  const valid=lines.filter(([x,y])=>seq(5,a=>seq(5,b=>
    !K.has(add(add(zero,p,a),q,b))||mod(a*x+b*y)===0)).flat().every(Boolean))
  assert.equal(valid.length,m===6?0:m===7?1:6)
  assert.equal(flags[0].cyclic,valid.some(([x,y])=>!y))
  assert.equal(flags[1].cyclic,valid.some(([x,y])=>!x))
  assert.equal(flags[0].onto,valid.some(([x,y])=>!!(x*y)))
}
console.log('Nine possible modules, both index-five domains and all six tests verified.')
