// research/burnside-star/disks/FourBoundary.mjs
// codex-2127. Integer certificates in FourBoundary.md.
import assert from 'node:assert/strict'

// A turn on x changes the position by its exponent. On y a step
// along the chosen forest has exponent 2 or -2.
const mod = i => (i % 5 + 5) % 5
const signs = [-1, 1]
function paths() {
  const edges = [], potential = new Map()
  const key = (...xs) => xs.join()
  for (let p = 0; p < 5; p++) for (const t of [0,1]) {
    for (const m of [-2,-1,1,2]) {
      if (t && !Array.from({length:Math.abs(m)}, (_,i) =>
        mod(p + Math.min(m,0) + i)).every(j => [0,1,3].includes(j))) continue
      const z = mod((t ? 2 : 1)*m)
      for (const x of signs) for (const y of signs)
        for (const u of signs) for (const v of signs) {
          const s = key(p,t,x,y), target = key(mod(p+m),1-t,v,u)
          const score = z === mod(x) && x === u && y === v ? 1 :
            z !== mod(x+u) ? -5 : y === -v ? -2 : -3
          edges.push([s,target,score])
          potential.set(s,0)
        }
    }
  }
  for (let i=0; i<40; i++) for (const [s,t,c] of edges)
    potential.set(t, Math.max(potential.get(t),potential.get(s)+c))
  for (const [s,t,c] of edges) assert(potential.get(t)>=potential.get(s)+c)
  assert.deepEqual([potential.size,edges.length,Math.max(...potential.values())],[40,448,3])
  console.log('40 states, 448 inequalities, maximum path bound 3.')
}
paths()

// Fourier evaluation on the three consecutive marks modulo 11.
const weights = [1,2,3,4], letters = [0,1,2]
const sequences = (alphabet,d) => d === 0 ? [[]] :
  sequences(alphabet,d-1).flatMap(w => alphabet.map(i => [...w,i]))
function bracket([i,...rest]) {
  if (!rest.length) return [[1,[i]]]
  return bracket(rest).flatMap(([s,w])=>[[s,[i,...w]],[-s,[...w,i]]])
}
for (const d of [1,2,3]) {
  const walks = sequences(weights,d).filter(w => {
    const seen = new Set([0])
    let s = 0
    for (const t of w) seen.add(s=mod(s+t))
    return seen.size === d+1
  })
  const pivots = new Map()
  for (const indices of sequences(letters,d)) {
    const terms = bracket(indices)
    let row = walks.map(w => terms.reduce((c,[s,I]) =>
      c + s*3**mod(I.reduce((b,i,j)=>b+i*w[j],0)),0))
    for (let j=0; j<row.length; j++) if (row[j]%11) {
      if (!pivots.has(j)) {
        pivots.set(j,row)
        break
      }
      const p = pivots.get(j)
      row = row.map((a,i)=>(p[j]*a-row[j]*p[i])%11)
    }
  }
  assert.equal(pivots.size,[0,3,3,8][d])
}
console.log('Consecutive triples have Lie ranks at least 3, 3, 8.')

// D, E, F, H are decagons, P and Q have perimeter twenty.
const kinds = {D:[2,1,1,1], E:[1,1,1,1], F:[1,2,1,1], H:[2,2,1,1],
               P:[1,1,1,-1], Q:[1,1,-1,-1]}
function corner([code,a,b]) {
  const [x,y,u,v] = kinds[code]
  return [a==='+'?x:-x, b==='+'?y:-y, u,v]
}
const T = ([x,y,u,v]) => [v*y,x,v,u]
const B = ([x,y,u,v]) => [y,u*x,v,u]
const flip = ([x,y,u,v]) => [x,v*y,u,v]
const type = ([x,y,u,v]) => {
  const name = Object.keys(kinds).find(key=>kinds[key].join()===[Math.abs(x),Math.abs(y),u,v].join())
  assert(name)
  return name
}
const advance = (step,f,n) => n ? advance(step,step(f),n-1) : f
const endpoint = (f,g,n) => {
  const images = []
  for (const [l,r] of [[f,g],[flip(g),flip(f)]])
    for (const i of signs) for (const j of signs)
      images.push([l,r].flatMap(([x,y,u,v])=>[i*x,j*y,u,v]).concat(n).join())
  return images.sort()[0]
}
const vertices = [
  [60,'D++ E-- E--','212'], [20,'D++ E-- P-+','222'],
  [60,'D++ E-- Q-+','232'], [20,'D++ D++ E+-','122'],
  [20,'D++ P-- E--','222'], [60,'D++ Q-- E--','232'],
  [60,'D++ D+- Q++','222'], [20,'H++ F-- F--','212']
]
const polygons = [
  [12,'Q','E3 D2 D2 E3 D2 D2 D2 D2 D2'], [9,'Q','E3 D2 E3 D2 E3 D2 E3 D2'],
  [4,'P','E2 D2 E2 D2 E2 D2 E2 D2 E2 D2'],
  [20,'E','Q3 D2 Q3 D2'], [20,'E','Q3 D2 E1 D2 D2'],
  [20,'E','P2 D2 E1 D2 E1 D2'], [20,'F','F1 E2 P2 E2 D1 H2'],
  [60,'D','Q2 E2 E2 Q2 D2'], [4,'H','F2 F2 F2 F2 F2']
]
const arcs = new Map(), turns = new Map()
const count = (tab,key,m) => tab.set(key,(tab.get(key)??0)+m)
const side = (f,g,n) => type(f)+type(g)+n
let V=0, F=0
for (const [m,labels,lengths] of vertices) {
  V+=m
  const v=labels.split(' ').map(corner), w=Array.from(lengths,Number)
  assert.equal(mod(v.reduce((s,f)=>s+f[0],0)),0)
  for (let i=0;i<3;i++) {
    const f=v[i], g=v[(i+1)%3], h=v[(i+2)%3], n=w[i], l=w[(i+2)%3]
    assert(n>=1 && n<=3)
    if (n===3) assert([f,g].some(a=>type(a)==='Q'))
    for(let j=1;j<n;j++) assert.equal(advance(T,f,j)[0]+advance(B,g,j)[0],0)
    count(arcs,endpoint(f,g,n),m)
    count(arcs,endpoint(advance(B,g,n),advance(T,f,n),n),-m)
    count(turns,side(advance(B,f,l),advance(T,h,l),l)+side(f,g,n),m)
  }
}
for (const [m,start,code] of polygons) {
  F+=m
  let f=kinds[start], length=0
  const seq=code.split(' ').map(([g,d])=>{
    const n=Number(d), s=side(f,kinds[g],n)
    f=advance(T,f,n)
    length+=n
    return s
  })
  assert.equal(length, ['P','Q'].includes(start)?20:10)
  assert.deepEqual(f,kinds[start])
  seq.forEach((s,i)=>count(turns,seq.at(i-1)+s,-m))
}
assert([...arcs.values(),...turns.values()].every(v=>v===0))
assert.deepEqual([V,F],[320,169])
console.log('320 trivalent vertices, 169 polygons. All endpoint and corner totals match.')
