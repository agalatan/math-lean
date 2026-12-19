// research/burnside-joint/code/Multiplicity.mjs
// Called by Support.mjs at degree ten. All coordinate vectors start at degree five.
import assert from 'node:assert/strict'

export function checkMultiplicity({
  dirs, gens, span, mod, log5, rowsByDir, zero, target, reference, multiply
}) {
  const ids = dirs.map((_,i)=>i), digits = ids.slice(0,5)
  const cut = (v,d)=>v.slice(0,(2<<d)-32)
  const subtract = (v,w)=>v.map((x,j)=>mod(x-w[j]))
  const add = (v,w,k=1)=>v.map((x,j)=>mod(x+k*w[j]))
  const size = S=>S.piv.size
  const indices = (n,k)=>Array.from({length:k},(_,i)=>Math.floor(n/5**i)%5)
  assert.deepEqual(gens.slice(0,7).map(g=>g[0]),[1,2,2,3,3,3,4])
  const roots = dirs.map(s=>{
    let a=reference(s)
    return digits.map(()=>{
      const val=a
      a=multiply(a,gens[0][1])
      return val
    })
  })
  const logs = roots.map(row=>row.map(log5))

  // Fixed initial labels cancel within a pair. Evaluate the difference
  // from the prefix alone on the Newton lower set, retaining all other labels.
  function differences(base,start,keep) {
    const S=span()
    function visit(a,prefix,k,budget) {
      if(k>start && gens[k-1][0]>keep)S.push(subtract(log5(a),log5(prefix)))
      for(let j=k;j<gens.length;j++){
        const [cost,b]=gens[j]
        let z=a
        for(let e=1;e<=4 && e*cost<=budget;e++){
          z=multiply(z,b)
          visit(z,cost<=keep?z:prefix,j+1,budget-e*cost)
        }
      }
    }
    visit(base,base,start,5)
    return [...S.piv.values()]
  }
  function linear(base,cost,d) {
    const ref=log5(base)
    return gens.filter(g=>g[0]===cost).map(([,b])=>
      cut(subtract(log5(multiply(base,b)),ref),d))
  }

  // Five lines. Select two paired lines and allow all multiplicities
  // on the other three. Lifting through degrees 6, 7, 8 fixes three layers.
  const high = roots.map(r=>differences(r[0],0,3))
  const profile = new Map()
  for(const absent of ids)for(const e of ids)for(const f of ids){
    if(e>=f || absent===e || absent===f)continue
    const pairs=[e,f]
    const other=ids.filter(i=>i!==absent && i!==e && i!==f)
    const free=[...other.flatMap(i=>rowsByDir[i]),...zero]
    const ranks=[]
    for(const d of [6,7,8]){
      const S=span()
      for(const v of free)S.push(cut(v,d))
      ranks.push(size(S))
      for(const i of pairs)for(const v of linear(roots[i][0],d-5,d))assert(S.push(v))
      ranks.push(size(S))
    }
    const S=span()
    for(const v of free)S.push(v)
    for(const i of pairs)for(const v of high[i])S.push(v)
    ranks.push(size(S))
    assert(S.push(target))
    const key=ranks.join(',')
    profile.set(key,(profile.get(key)??0)+1)
  }
  assert.deepEqual(profile,new Map([['6,8,15,19,33,39,173',60]]))
  console.log('Two paired lines, ranks and counts',profile)

  // Six pairs. Degree six leaves exactly the constant vector.
  const first=roots.map(r=>linear(r[0],1,6)[0])
  const D=span()
  for(const v of first)D.push(v)
  assert.equal(size(D),5)
  assert(first.reduce((x,y)=>add(x,y)).every(x=>x===0))

  const fixed=roots.map(r=>r.map(a=>differences(a,1,1)))
  // Nonzero common moment. Mod out by all higher changes even allowing
  // the quadratic label to vary from one difference to another.
  function tails(d) {
    const S=span()
    for(const v of fixed.flat(2))S.push(cut(v,d))
    return S
  }
  const low=tails(7), next=tails(8)
  assert.deepEqual([size(low),size(next)],[10,33])
  const inverses=[0,1,3] // inverses of 1, 2 modulo five
  function moment(m,mask,d) {
    const sum=cut(target,d)
    assert(sum.every(x=>x===0))
    let out=sum
    for(const i of ids){
      const k=1+((mask>>i)&1), half=3*inverses[k]
      const a=logs[i][mod(m[i]+half)], b=logs[i][mod(m[i]-half)]
      out=add(out,cut(subtract(a,b),d),k)
    }
    return out
  }
  const means=[]
  for(let n=0;n<625;n++){
    const m=[0,0,...indices(n,4)]
    if(!span(low.piv).push(moment(m,0,7)))means.push(m)
  }
  assert.deepEqual(means,[[0,0,0,0,0,3]])
  for(let mask=0;mask<64;mask++)assert(span(next.piv).push(moment(means[0],mask,8)))

  // Zero common moment. Fix two labels by conjugation. Prefixes of
  // label tuples share pivots. A row is never modified after insertion.
  const remain=[], ranks=new Map()
  function search(labels,old){
    const i=labels.length
    if(i===6){
      const S=span(old)
      ranks.set(size(S),(ranks.get(size(S))??0)+1)
      if(!S.push(target))remain.push(labels)
      return
    }
    for(const a of i<2?[0]:digits){
      const S=span(old)
      for(const v of fixed[i][a])S.push(v)
      search([...labels,a],S.piv)
    }
  }
  const Z=span()
  for(const v of zero)Z.push(v)
  search([],Z.piv)
  assert.deepEqual(ranks,new Map([[127,1],[142,24],[150,600]]))
  assert.deepEqual(remain,digits.slice(1).map(t=>[0,0,t,mod(2*t),mod(3*t),mod(t+3)]))
  for(const row of remain){
    const S=span(), restriction=span(Z.piv)
    for(const [i,a] of row.entries()){
      const root=roots[i][a]
      for(const v of linear(root,3,8))S.push(v)
      for(const v of differences(root,1,2))restriction.push(v)
    }
    assert.equal(size(S),15)
    for(const [i,a] of row.entries())for(const v of linear(roots[i][a],2,8))assert(S.push(v))
    assert.equal(size(S),27)
    assert.equal(size(restriction),115)
    assert(restriction.push(target))
  }
  console.log('Six pairs excluded. Nonzero moment: 64 masks. Zero moment: 625 tuples, 4 final checks.')
}
