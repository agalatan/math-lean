// research/burnside-factors/CrossPartners.mjs
// codex-2127 · #531. Right cosets of the mixed position stabilizer.
import assert from 'node:assert/strict'
const inv=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
const p=(s,i)=>(i<0?inv(s):s).repeat(Math.abs(i))
const cj=(u,v)=>inv(v)+u+v
const red=w=>[...w].reduce((r,c)=>r.endsWith(inv(c))?r.slice(0,-1):r+c,'')
const eq=(a,b)=>assert.equal(red(a),red(b))
function pair(i,u='u',v='v'){
  const P=p(u,i)+p(v,-i), Q=p(v,-i)+p(u,i)
  return {P,Q,S:P+Q,R:Q+P,F:P+Q+inv(P)+inv(Q)}
}
const {F:X,S:s}=pair(1),{F:Y,S:t}=pair(2)

// Reduce the *indices* by multiples of five. All other comparisons
// in the transport to a common pair are literal free reductions.
const norm=i=>((i+12)%5)-2
const marks={1:X,2:Y,'-1':inv(cj(X,s)),'-2':inv(cj(Y,t))}
const upToSign=(a,b)=>assert([red(b),red(inv(b))].includes(red(a)))
function shifted(w){
  const A=[]
  for(const [u,v] of [['u','v'],['v','u']])for(const i of [1,2,-1,-2]){
    const b=u==='u'?i:-i
    assert([0,5,-5].includes(2*i-norm(2*i)))
    const f=pair(i,u,v).F, g=pair(norm(2*i),u,v).F
    eq(f,u==='u'?marks[b]:inv(marks[b]))
    eq(g,u==='u'?marks[norm(2*b)]:inv(marks[norm(2*b)]))
    const z=red([...w].map(c=>p(({u,v,U:inv(u),V:inv(v)})[c],i)).join(''))
    const position={1:z,'-1':s+z+inv(t),2:s+inv(z),'-2':inv(z)+inv(t)}[b]
    const [left,right]=Math.abs(b)===1?[cj(f,z),g]:[g,cj(f,z)]
    const move=(Math.abs(b)===2?inv(z):'')+(b<0?inv(t):'')
    upToSign(cj(left,move),cj(X,position))
    upToSign(cj(right,move),Y)
    A.push(position)
  }
  eq(A[0],w)
  return [X,cj(Y,inv(w)),...A.slice(1).map(z=>z+inv(w))]
}

// Vertex 1 is the base coset. Zero denotes an undefined transition.
// Every identification follows from a base loop, a fifth power at
// an arbitrary vertex, or equal successors of identified vertices.
const alphabet='uUvV'
export function enumerate(words,relators=roots){
  const par=[0,1], rows=[[],[]]
  function find(i){
    if(!i)return 0
    while(par[i]!==i)i=par[i]
    return i
  }
  function loop(base,w){
    let i=find(base)
    for(const c of w){
      const k=alphabet.indexOf(c)
      assert(k>=0)
      let j=find(rows[i][k])
      if(!j){
        j=par.length
        assert(j<=45000)
        par.push(j)
        rows.push([])
        rows[i][k]=j
        rows[j][k^1]=i
      }
      i=j
    }
    const todo=[[base,i]]
    while(todo.length){
      let [a,b]=todo.pop().map(find)
      if(a===b)continue
      if(a>b)[a,b]=[b,a]
      par[b]=a
      for(let k=0;k<4;k++)if(rows[b][k]){
        if(rows[a][k])todo.push([rows[a][k],rows[b][k]])
        else rows[a][k]=rows[b][k]
      }
    }
  }
  for(const w of words)loop(1,w)
  for(let i=1;i<par.length;i++)if(find(i)===i){
    for(const w of relators)loop(i,w.repeat(5))
  }
  let n=0
  for(let i=1;i<par.length;i++)if(find(i)===i){
    n++
    for(let k=0;k<4;k++)assert(find(rows[i][k]))
  }
  return n
}
const roots=[
  'u','v','uv','uV','uuv','uvv','uVu','uVV','uuvv','uVuv','uVUv',
  'uVUV','uVVu','uuvuv','uvuvv','uVuuv','uVUUv','uVUvv','uuvuvv',
  'uuvvuv','uVUvuv','uVUvUV'
]
const powers=[1,2,-2,-1]
const bounds=powers.map(i=>[0,...powers].map(j=>
  enumerate(shifted(p('u',i)+p('v',j)))))
assert.deepEqual(bounds,[
  [1,1,1,125,5],
  [1,1,1,25,125],
  [125,1,5,1,1],
  [1,625,1,1,1]
])
console.log('Eight transports per shift. Index upper bounds:',bounds)

// Write S_2 and R_2 with the fourth powers replaced by inverse letters.
const base=['uVVu','VuuV','uuvuu','VVUVV']
eq(s,base[0])
eq(pair(1).R,base[1])
eq(t,base[2].replace('v','VVVVVv'))
eq(pair(2).R,base[3].replace('U','uuuuuU'))
const tests=['u']
for(const j of powers)for(const k of [0,...powers]){
  const w='u'+p('v',j)+p('u',k)
  if(w!==s)tests.push(w)
}
assert.equal(tests.length,20)
const exceptional=tests.filter(w=>{
  const n=enumerate([...base,w])
  assert(n===1||n===125)
  return n===125
})
assert.deepEqual(exceptional,['uvUU','uvvuu','uV'])
console.log('Unshifted case: 17 bounds of 1, three of 125:',exceptional)
