// codex-8e3d · #207. FourRoots.mjs supplies the compressed columns and actions.
// See Short.md for the two enumerations and the distinction between targets.
import assert from 'node:assert/strict'
const range = n => Array.from({length:n},(_,i)=>i)
const zero = n => Array(n).fill(0)
const mod = n => (n%5+5)%5
const add = (a,b,k=1) => a.map((v,i)=>mod(v+k*b[i]))
const scale = (k,a) => a.map(x=>mod(k*x))
const inv = [0,1,3,2,4]
const wt = v => v.filter(Boolean).length
const rotate = (w,i) => w.slice(i)+w.slice(0,i)
const inverse = w => [...w].reverse().map(c=>c===c.toUpperCase()?c.toLowerCase():c.toUpperCase()).join('')

export function shortTypes() {
  const out = []
  function visit(w) {
    for(const a of ['A','AA','a','aa']) for(const b of ['B','BB','b','bb']) {
      const t=w+a+b
      if(t.length>6) continue
      // Only rotations along whole syllables can start in a and end in b.
      const spellings = [t,inverse(t)].flatMap(s=>range(t.length).map(i=>rotate(s,i)))
        .filter(s=>/^[Aa].*[Bb]$/.test(s))
      if(spellings.sort()[0]===t && !(t+t).slice(1,-1).includes(t)) out.push(t)
      visit(t)
    }
  }
  visit('')
  assert.equal(out.length,59)
  return out.sort((a,b)=>a.length-b.length || (a<b?-1:a>b?1:0))
}

class Space {
  constructor(rows=[]) {this.p=[]; for(const r of rows)this.reduce(r,true)}
  rows() {return this.p.filter(Boolean)}
  extend(rows) {
    const s=new Space()
    s.p=this.p.slice()
    for(const r of rows)s.reduce(r,true)
    return s
  }
  reduce(r,insert=false) {
    const a=r.slice()
    for(let i=0;i<a.length;i++) if(a[i]) {
      const b=this.p[i]
      if(b) {
        const c=5-a[i]
        for(let j=i;j<a.length;j++)a[j]=(a[j]+c*b[j])%5
      } else if(insert) {
        this.p[i]=scale(inv[a[i]],a)
        break
      }
    }
    return a
  }
  has(v) {return !this.reduce(v).some(Boolean)}
  quotient(v) {return this.reduce(v).filter((_,i)=>!this.p[i])}
}
const rank = rows => new Space(rows).rows().length

// Reduce in the first 31 entries, carrying the original column indices.
// The nonpivot columns give independent relations in the specified order.
function solve(rows,order=range(rows.length)) {
  const S=new Space(), relations=[], free=[]
  for(const i of order) {
    const z=S.reduce(rows[i].concat(range(rows.length).map(j=>+(i===j))))
    if(z.slice(0,31).some(Boolean))S.reduce(z,true)
    else {relations.push(z.slice(31));free.push(i)}
  }
  const split = t => S.reduce(t.concat(zero(rows.length)))
  const coordinates = t => {
    const z=split(t)
    assert(!z.slice(0,31).some(Boolean))
    return scale(-1,z.slice(31))
  }
  return {relations,free,split,coordinates}
}

function enumerate(columns,target) {
  const types=Object.keys(columns), pairs=[], plus=[], minus=[]
  for(const q of types) {
    const r=[...q].reverse().join('')
    const index=range(q.length).find(i=>columns[rotate(r,i)]||columns[rotate(inverse(r),i)])
    const w=columns[rotate(r,index)]?rotate(r,index):rotate(inverse(r),index)
    const sign=columns[rotate(r,index)]?1:-1
    assert(columns[w])
    if(q===w)(sign===1?plus:minus).push(q)
    else if(q<w)pairs.push([q,w,sign])
  }
  const order=[...pairs.flatMap(([p,q])=>[p,q]),...plus,...minus]
  assert.deepEqual(order.slice().sort(),types.slice().sort())
  assert.deepEqual([pairs.length,plus.length,minus.length],[14,22,3])
  const originals=order.map(q=>columns[q])
  const parts=k=>pairs.map(([p,q,s])=>scale(3,add(columns[p],columns[q],s*k)))
  const even=parts(1),odd=parts(-1),singles=plus.map(q=>columns[q])
  const neg=odd.concat(minus.map(q=>columns[q]))
  const pos=even.concat(singles)
  assert.deepEqual([rank(originals),rank(pos),rank(neg),rank(even),rank(singles)],[30,16,14,14,16])
  const base=solve(originals).coordinates(target)
  const n=pairs.length, I=range(n)
  const pairCoeffs=k=>pairs.map(([, ,s],i)=>mod(base[2*i]+s*k*base[2*i+1]))
  const start=pairCoeffs(-1).concat(base.slice(-minus.length))
  const evenTarget=pairCoeffs(1).concat(base.slice(2*n,2*n+singles.length))
    .reduce((r,c,i)=>add(r,pos[i],c),zero(31))
  const solutions=new Map(), negatives=[]
  const {relations}=solve(neg)
  function negative(i,z) {
    if(i===relations.length) {negatives.push(z);return}
    for(let k=0;k<5;k++)negative(i+1,add(z,relations[i],k))
  }
  negative(0,start)
  assert.equal(negatives.length,125)
  assert.deepEqual(negatives.filter(r=>wt(r)<8).map(r=>r.join('')),['00400000000000202'])

  function record(y,x,u) {
    const c=pairs.flatMap(([, ,s],i)=>[mod(3*(x[i]+y[i])),mod(3*s*(x[i]-y[i]))])
      .concat(u,y.slice(n))
    if(wt(c)>12||solutions.has(c.join('')))return
    assert.deepEqual(c.reduce((r,k,i)=>add(r,originals[i],k),zero(31)),target)
    const entries=order.flatMap((q,i)=>c[i]?[[q,c[i]]]:[])
    assert.equal(rank(entries.map(([q])=>columns[q])),entries.length)
    solutions.set(c.join(''),Object.fromEntries(entries))
  }

  // At most three occupied positive singletons. Independent pair sums then
  // determine the fourteen remaining positive coordinates uniquely.
  const split=solve(even).split, delta=singles.map(split)
  const u=zero(plus.length)
  function sparse(i,k,z) {
    if(!z.slice(0,31).some(Boolean)) {
      const x=scale(-1,z.slice(31))
      for(const y of negatives)if(wt(y)+k<=12)record(y,x,u)
    }
    if(k===3)return
    for(let j=i;j<plus.length;j++) {
      for(let h=1;h<5;h++){u[j]=h;sparse(j+1,k+1,add(z,delta[j],-h))}
      u[j]=0
    }
  }
  sparse(0,0,split(evenTarget))

  // Four or more occupied positive singletons. Each of three disjoint sets
  // of six indices is a free set, so one uses at most a third of the budget.
  const used=new Set()
  for(let pass=0;pass<3;pass++) {
    const order=range(singles.length).sort((a,b)=>+used.has(b)-+used.has(a)||a-b)
    const {free,relations,coordinates}=solve(singles,order)
    assert(free.length===6 && free.every(i=>!used.has(i)))
    free.forEach(i=>used.add(i))
    const columns=even.map(coordinates)
    for(const y of negatives) {
      if(wt(y)>8)continue
      const active=I.filter(i=>y[i]),inactive=I.filter(i=>!y[i]),x=zero(n)
      function complete(i,left,z,budget) {
        if(!left||i===free.length) {
          const k=wt(z)
          if(4<=k && k<=budget)record(y,x,z)
          return
        }
        complete(i+1,left,z,budget)
        for(let h=1;h<5;h++)complete(i+1,left-1,add(z,relations[i],h),budget)
      }
      function extra(i,budget,z) {
        complete(0,Math.floor(budget/3),z,budget)
        if(budget<6)return
        for(let a=i;a<inactive.length;a++) {
          const j=inactive[a]
          for(let h=1;h<5;h++){x[j]=h;extra(a+1,budget-2,add(z,columns[j],-h))}
          x[j]=0
        }
      }
      function assign(i,budget,z) {
        if(i===active.length){extra(0,budget,z);return}
        const j=active[i]
        for(let h=0;h<5;h++) {
          const cost=h===y[j]||h===5-y[j]?0:1
          if(budget-cost<4)continue
          x[j]=h
          assign(i+1,budget-cost,add(z,columns[j],-h))
        }
        x[j]=0
      }
      assign(0,12-wt(y),coordinates(evenTarget))
    }
  }
  return [...solutions.values()]
}

export function checkShort({types,vs,basis,actual}) {
  const list=shortTypes()
  assert(list.every(q=>types.includes(q)))
  assert.equal(actual.length,84)
  const difference=(v,k)=>v.reduce((r,c,i)=>c?add(r,basis[i][k],c):r,zero(84))
  const rows=q=>{
    const v=vs[q],x=difference(v,0),y=difference(v,1)
    return [v,x,y,difference(x,0),difference(x,1),difference(y,0),difference(y,1)]
  }
  const jets={},columns={},seen=new Map(), repeated=new Set()
  for(const q of list) {
    const a=rows(q),v=a[0].slice(0,31)
    assert(v.some(Boolean)&&a.slice(1).every(r=>!r.slice(0,31).some(Boolean)))
    const key=scale(inv[v.find(Boolean)],v).join('')
    const current=new Space(a).rows()
    if(seen.has(key)) {
      const p=seen.get(key)
      repeated.add(p)
      assert.equal(rank([...jets[p],...current]),current.length)
      assert.equal(current.length,jets[p].length)
    } else {
      seen.set(key,q)
      jets[q]=current
      columns[q]=v
    }
  }
  assert.equal(seen.size,53)
  const answers=enumerate(columns,actual.slice(0,31))
  const supports=answers.map(a=>Object.keys(a))
  assert.deepEqual([7,8,11,12].map(i=>supports.filter(s=>s.length===i).length),[1,4,10,30])
  assert.equal(answers.length,45)
  const minimum=answers.find(a=>Object.keys(a).length===7)
  assert.deepEqual(minimum,{ABBaB:2,ABaBB:3,ABaB:3,AABaaB:2,ABBaBB:2,ABab:2,ABBabb:2})
  assert(Object.keys(minimum).every(q=>!repeated.has(q)))

  const roots=Object.keys(columns)
  const vertical=roots.filter(q=>!mod([...q].reduce((x,c)=>x+(c==='a')-(c==='A'),0)))
  const others=roots.filter(q=>!vertical.includes(q))
  assert.deepEqual([vertical.length,others.length],[10,43])
  const all=qs=>qs.flatMap(q=>jets[q])
  assert(!new Space(all(Object.keys(minimum)).map(r=>r.slice(0,51))).has(actual.slice(0,51)))
  for(const s of supports) {
    if(s.length<=8){assert(s.every(q=>vertical.includes(q)));continue}
    const space=new Space(all(s))
    assert(!space.has(actual))
    if(s.length===11)for(const q of roots)assert(!space.extend(jets[q]).has(actual))
  }

  // Give all vertical roots for free. Extend the other roots to exactly
  // five distinct representatives and test the two successive quotients.
  function quotient(k) {
    const s=new Space(all(vertical).map(r=>r.slice(0,k)))
    const cut=v=>s.quotient(v.slice(0,k))
    return {target:cut(actual),cells:others.map(q=>new Space(jets[q].map(cut)).rows())}
  }
  const linear=quotient(51),full=quotient(84)
  let tries=0,passed=0
  function visit(i,chosen,S) {
    if(chosen.length===5) {
      tries++
      if(!S.has(linear.target))return
      passed++
      assert(!new Space(chosen.flatMap(j=>full.cells[j])).has(full.target))
      return
    }
    for(let j=i;j<=others.length-5+chosen.length;j++) {
      chosen.push(j)
      visit(j+1,chosen,S.extend(linear.cells[j]))
      chosen.pop()
    }
  }
  visit(0,[],new Space())
  assert.deepEqual([tries,passed],[962598,68])
  const example=Object.keys(minimum).concat('ABAb AABAAb AABBaB AABBab AAbbaB AAbbab'.split(' '))
  assert.equal(new Set(example).size,13)
  assert(new Space(all(example)).has(actual))
  console.log('Short roots: support counts 1,4,10,30 at 7,8,11,12 in E0. E2 minimum 13.')
  console.log('All vertical types granted: five-set counts',tries,passed,0)
  return answers
}
