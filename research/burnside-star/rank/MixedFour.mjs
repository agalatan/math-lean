// codex-8e3d · #292. From research/burnside-star run bash rank/Four.sh.
import assert from 'node:assert/strict'
const words = [
  'aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB',
  'aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB',
  'aabAABaBBabAbbABababABABaBabAbABabbabABBAB',
  'aabABABaBBabAbABababABBABaBabAABabbabAbbAB',
]
const mod = n => (n%5+5)%5
const scaled = (v,c) => v.map(x=>mod(c*x))
const add = (v,w,c=1) => v.map((x,i)=>mod(x+c*w[i]))
const range = [0,1,2,3,4]
const cost = t => Math.min(t,5-t)
const key = v => v.join('')
const zero = v => !v.some(Boolean)
const cut = v => v.slice(0,31)

// Ordinary array rows, with coefficient tags in the last n columns.
// Pivoting the tags too returns exactly a basis of the kernel.
function solver(Space,rows) {
  const d=rows[0].length, n=rows.length
  const S=new Space(rows.map((v,i)=>v.concat(rows.map((_,j)=>+(i===j)))))
  assert.equal(S.rank,n)
  const kernel=S.rows().filter(v=>zero(v.slice(0,d))).map(v=>v.slice(d))
  function solve(t) {
    const v=S.reduce(t.concat(Array(n).fill(0)))
    assert(zero(v.slice(0,d)))
    return scaled(v.slice(d),-1)
  }
  return {kernel,solve}
}

function enumerate() {
  const A=['a','aa','AA','A'], B=['b','bb','BB','B']
  const inv=s=>s[0]<'a'?s.toLowerCase():s.toUpperCase()
  const free=[], paid=[]
  for(const a of A)for(const b of B) {
    if(a+b<inv(a)+inv(b))free.push(a+b)
    for(const c of A)for(const d of B) {
      if(a===c&&b===d)continue
      const w=a+b+c+d
      if(w>c+d+a+b||w>inv(a)+inv(d)+inv(c)+inv(b)||w>inv(c)+inv(b)+inv(a)+inv(d))continue
      if(a===c||b===d)free.push(w)
      else paid.push(w)
    }
  }
  assert.deepEqual([free.length,paid.length],[32,36])
  return {free,paid:paid.sort()}
}

// Fifth powers of roots with zero vector are the only charged ones here.
function charge(w) {
  let a=0,b=0,z=0
  for(const c of w){
    const x=+(c==='a')-(c==='A'), y=+(c==='b')-(c==='B')
    z=mod(z-3*(a*y-b*x))
    a+=x;b+=y
  }
  return mod(a)||mod(b)?0:z
}

function orbit([p,x,y,xx,yx,xy,yy]) {
  const out=new Map()
  for(const u of range)for(const v of range)for(const w of range) {
    let q=add(add(p,x,u),y,v)
    q=add(add(q,xx,u*(u-1)/2),yy,v*(v-1)/2)
    q=add(add(q,yx,w),xy,u*v-w)
    out.set(key(q),q)
  }
  return [...out.values()]
}

export function checkMixed({Space,literal,fifth,cells,collectDigits}) {
  const targets=words.map(literal)
  const {free,paid}=enumerate()
  const rows=w=>{const p=fifth(w);return [p,...cells(p)]}
  const base=new Space(free.flatMap(rows))
  assert.equal(base.rank,51)
  const all=free.concat(paid).map(rows)
  assert.equal(new Space(all.map(r=>cut(r[0]))).rank,29)
  assert.equal(new Space(all.flatMap(r=>r.slice(1).map(v=>v.slice(0,51)))).rank,20)
  const global=new Space(all.flat())
  assert.equal(global.rank,82)
  for(const t of targets)assert(global.has(t))

  const comm=['ABab','AABBaabb','AABaab','ABBabb']
  assert.deepEqual(paid.filter(charge).sort(),[...comm].sort())
  const U=new Space(free.concat(paid.filter(w=>!charge(w))).flatMap(rows))
  assert.equal(U.rank,80)
  const [d,e,f,g]=comm.map(w=>U.quotient(fifth(w)))
  assert.deepEqual(d,e)
  assert.deepEqual(f,scaled(g,-1))
  assert.equal(new Space([d,f]).rank,2)
  for(const w of comm)assert(rows(w).slice(1).every(v=>U.has(v)))
  const sums=solver(Space,[d,f])
  assert.deepEqual(targets.map(t=>sums.solve(U.quotient(t))),[[0,0],[1,0],[4,1],[2,3]])

  // Group by signed line in E0 modulo the free roots. Check equality of
  // the sets of signed translates in E2 before merging two types.
  const groups=[]
  const e0=new Space(free.map(w=>cut(fifth(w))))
  assert.equal(e0.rank,16)
  for(const w of paid){
    const p=e0.quotient(cut(fifth(w)))
    assert(!zero(p))
    const r=rows(w).map(v=>base.quotient(v))
    const choices=orbit(r)
    const old=groups.find(g=>zero(add(p,g.p))||zero(add(p,g.p,-1)))
    if(old){
      const sign=zero(add(p,old.p))?-1:1
      assert.equal(mod(sign*charge(w)),old.z)
      assert.deepEqual(choices.map(v=>key(scaled(v,sign))).sort(),old.choices.map(key).sort())
      old.names.push(w)
    }else{
      groups.push({p,r,choices,z:charge(w),names:[w]})
    }
  }
  assert.equal(groups.length,20)
  for(const {z,names,choices} of groups){
    assert.equal(names.length,z?1:2)
    assert.equal(choices.length,z?1:25)
  }
  const {kernel,solve}=solver(Space,groups.map(g=>g.p))
  assert.equal(kernel.length,7)

  // In the quotient by the free types, the two differences act freely
  // from the first to the second layer. Inversion fixes the top layer.
  const plus=paid.concat(['ABabAb','ABaBabb']).map(w=>{
    const iota=[...w].map(c=>c<'a'?c.toLowerCase():c.toUpperCase()).join('')
    return cut(add(fifth(w),fifth(iota)))
  })
  assert.equal(new Space(e0.rows().concat(plus)).rank,31)
  const ambient=Array.from({length:84},(_,i)=>Array.from({length:84},(_,j)=>+(i===j)))
  const D1=new Space(base.rows()), D2=new Space(base.rows())
  for(const v of ambient){
    const ops=cells(v)
    D1.append(ops.slice(0,2))
    D2.append(ops.slice(2))
  }
  assert.deepEqual([D1.rank,D2.rank],[69,63])
  for(const i of [1,2]){
    const [x,y]=[[34,i],[i,34]].map(collectDigits)
    assert.deepEqual(x[0],y[0])
    assert(base.has(add(x[1],y[1],-1)))
  }
  for(let i=4;i<=34;i++){
    const [r,p]=collectDigits(Array(5).fill(i))
    assert(zero(r)&&base.has(p))
  }

  // For a fixed signed multiset, the last coordinate of each stem
  // is independent. Mod it out, then match the remaining choices exactly.
  function matches(terms,t) {
    const brackets=new Space(terms.map(({g})=>add(g.r[4],g.r[5],-1)))
    const lists=terms.map(({g,s})=>{
      const choices=new Map()
      for(const v of g.choices){
        const x=scaled(brackets.quotient(v),s)
        choices.set(key(x),x)
      }
      return [...choices.values()]
    }).sort((a,b)=>a.length-b.length)
    const target=brackets.quotient(t)
    function visit(i,v,test) {
      if(i>=lists.length)return test(key(v))
      for(const x of lists[i])if(visit(i+2,add(v,x,i%2?1:-1),test))return true
      return false
    }
    const seen=new Set()
    visit(1,scaled(target,0),x=>{seen.add(x);return false})
    return visit(0,target,x=>seen.has(x))
  }

  function search(label,target,limit,charged=false) {
    const t=base.quotient(target)
    const candidates=[]
    function walk(i,x) {
      if(i<kernel.length) {
        for(const c of range)walk(i+1,add(x,kernel[i],c))
        return
      }
      const n=x.reduce((s,v)=>s+cost(v),0)
      if(n>limit)return
      if(charged&&!mod(x.reduce((s,v,j)=>s+v*groups[j].z,0)))return
      candidates.push({x,n})
    }
    walk(0,solve(e0.quotient(cut(target))))
    for(let k=0;k<=limit;k++){
      let total=0,passed=0
      for(const {x,n} of candidates){
        if(n>k)continue
        const terms=[]
        let delta=t
        for(let i=0;i<x.length;i++)delta=add(delta,groups[i].r[0],-x[i])
        function place(i,spare) {
          if(i===groups.length){
            if(spare)return false
            total++
            if(!new Space(terms.flatMap(({g})=>g.r.slice(1))).has(delta))return false
            passed++
            return matches(terms,t)
          }
          const g=groups[i], start=terms.length, m=cost(x[i])
          for(let l=m;l<=m+spare;l++)for(let r=0;r<=l;r++){
            if(mod(l-2*r)!==x[i])continue
            for(let j=0;j<l;j++)terms.push({g,s:j<r?-1:1})
            if(place(i+1,spare+m-l))return true
            terms.length=start
          }
          return false
        }
        if(place(0,k-n)){
          console.log(label,k,'found',terms.map(({g,s})=>(s<0?'-':'')+g.names[0]).join(' '))
          return k
        }
      }
      if(total)console.log(label,k,total,passed,'none')
    }
    return null
  }
  const limits=[4,9,9,11,14]
  const results=targets.concat([scaled(targets[0],0)]).map((v,i)=>
    search(['E+','E-','J1','J2','Z'][i],v,limits[i],i===4))
  assert.deepEqual(results,limits)
  console.log('Mixed two- and four-syllable signed minima',results)
}
