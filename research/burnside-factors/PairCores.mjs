// research/burnside-factors/PairCores.mjs
// codex-2127 · #426
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const doc=readFileSync(new URL('./Triangle.md',import.meta.url),'utf8')
const inv=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
const pow=(w,i)=>i<0?inv(w).repeat(-i):w.repeat(i)
const conj=(g,w)=>g+w+inv(g)
function free(w) {
  const out=[]
  for(const c of w) if(out.at(-1)===inv(c)) out.pop()
  else out.push(c)
  return out.join('')
}
// Syllable length after reduction in C5*C5. No Burnside reductions.
function length(w) {
  const s=[]
  for(const c of w) {
    const f=c.toLowerCase()
    let v=c===f?1:4
    if(s.at(-1)?.[0]===f) v=(v+s.pop()[1])%5
    if(v) s.push([f,v])
  }
  return s.length
}
const five=[-2,-1,0,1,2]
for(const [,row,p,q] of doc.matchAll(/^([JF]) +p = ([abAB]+)\n +q = ([abAB]+)$/gm)) {
  const u=q+inv(p)
  const bounds=[]
  for(const i of five) {
    const g=pow(p,i)
    const costs=[length(conj(g,u))]
    for(const t of five) {
      const h=g+pow(u,t)
      costs.push(length(conj(h,p)))
      for(const j of five) for(const a of [p,q]) {
        const v=h+pow(p,j),r=conj(v,a)
        costs.push(length(r))
        assert.equal(free(pow(r,5)),free(conj(v,pow(a,5))))
      }
    }
    bounds.push(Math.max(...costs))
  }
  const steps=[p.repeat(5), ...five.map(i=>conj(pow(p,i),u))]
  let extra=0
  for(const i of five) for(const t of five) {
    const a=conj(pow(p,i),pow(u,t))
    assert.equal(free(a),free(pow(conj(pow(p,i),u),t)))
    for(const z of steps) {
      // A new zero-fiber point followed by its p-row.
      for(const j of five) for(const l of [p,q])
        extra=Math.max(extra,length(conj(a+z+pow(p,j),l)))
      // Exponent test for z times any power of the selected five-cycle.
      for(const j of five)
        extra=Math.max(extra,length(conj(a,z+conj(pow(p,i),pow(u,j)))))
    }
  }
  assert.deepEqual([bounds,extra],row==='F'?[[237,221,205,217,233],365]:[[335,291,247,279,323],563])
  assert.equal(steps.map(length).every(x=>x<=(row==='F'?73:125)),true)
  console.log({row,bounds,extra})
}

const k=[0,1,2,3,4],tables=new Set()
for(let n=1;n<625;n++) {
  const f=k.slice(0,4).map(j=>Math.floor(n/5**j)%5)
  f.push((20-f.reduce((a,b)=>a+b))%5)
  const scale=[0,1,3,2,4][f.find(Boolean)]
  tables.add(f.map(x=>scale*x%5).join(''))
  let a=f
  for(let i=0;i<5;i++) {
    const b=a.map((x,j)=>(a[(j+1)%5]+5-x)%5)
    if(!b.some(Boolean)) break
    a=b
  }
  assert(a[0] && a.every(x=>x===a[0]))
}
assert.equal(tables.size,156)
console.log('156 projective tables, each generates a nonzero constant by differences')

// In F(x,y), a=xY, b=y. No fifth-power steps in this comparison.
const [,p,q]=doc.match(/^F +p = ([abAB]+)\n +q = ([abAB]+)$/m)
const second=readFileSync(new URL('../burnside-5/Burnside5/Core/SecondFortyTwo.lean',import.meta.url),'utf8')
  .match(/def letters := "([xyXY]+)"/)[1]
const change=w=>free(w.replace(/./g,c=>({a:'xY',A:'yX',b:'y',B:'Y'})[c]))
const g='aabABBAB',z='Yxy'
const P=change(conj(g,p)),t=conj(z,'x'),other=conj('x',z)
assert.equal(change(conj(g,inv(q)+p)),second)
assert.equal(P,free('x'+z+'XYX'+inv(z)))
assert.equal(P,free(other+inv(z+'y')+inv(t)))
function subst(w,x,y) {
  return free(w.replace(/./g,c=>({x,y,X:inv(x),Y:inv(y)})[c]))
}
assert.equal(subst(second,'x','xy'),second)
assert.equal(subst(P,'x','xy'),free(P+inv(t)))
assert.equal(subst(second,z,'Y'),inv(second))
assert.equal(subst(t,z,'Y'),other)
assert.equal(free(conj(inv(z),t)),'x')
assert.equal(free(conj(inv(z),z+'y')),'xy')
console.log('F pair, shear, swap and centralizer generators verified in the free group')
