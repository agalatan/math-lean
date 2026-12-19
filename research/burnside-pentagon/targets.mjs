// research/burnside-pentagon/targets.mjs
import assert from 'node:assert/strict'
const inverse = {x:'X', y:'Y', X:'x', Y:'y'}
const inv = w => [...w].reverse().map(c => inverse[c]).join('')
function mul(...words) {
  const stack = []
  for (const w of words) for (const c of w) {
    assert(Object.hasOwn(inverse,c))
    if (inverse[c] === stack.at(-1)) stack.pop()
    else stack.push(c)
  }
  return stack.join('')
}
const conj = (a,b) => mul(inv(b),a,b)
const comm = (a,b) => mul(inv(a),conj(a,b))
const pow = (u,n) => n<0 ? inv(pow(u,-n)) : mul(u.repeat(n))
const cyclic = w => {
  while (w.length && w[0] === inverse[w.at(-1)]) w=w.slice(1,-1)
  return w
}
const necklace = w => {
  const c=cyclic(w)
  const rotations = t => Array.from(t,(_,i)=>t.slice(i)+t.slice(0,i))
  return [...rotations(c),...rotations(inv(c))].sort()[0]
}
const x='x', y='y'
const p=comm(y,x), q=comm(p,y), e=comm(q,p)
const a=conj(y,inv(x)), b=y, c=conj(y,x)
const n1=mul(a,inv(b),c), n7=mul(inv(b),a,c)
const n4=mul(c,a,inv(b)), n6=mul(c,inv(b),a)
const h=mul(a,inv(b)), P=mul(n1,inv(n7)), Q=mul(inv(n4),n6), t=mul(P,Q)
// Right conjugation by D changes the bridge marking to the diagonal row.
const D=mul(x,y,q,p,inv(e))
const C=comm(e,q), L=comm(P,Q)
assert.equal(D,'xYXyxy')
assert.equal(conj(h,D),mul(e,inv(p)))
assert.equal(conj(P,D),mul(e,q))
assert.equal(conj(Q,D),inv(q))
assert.equal(conj(t,D),e)
assert.equal(conj(L,D),inv(C))
assert.equal(conj(t,P),mul(Q,P))
assert.equal(Q,inv(conj(P,h)))
const u=comm(t,conj(t,P)), v=comm(t,conj(t,h))
assert.equal(conj(u,D),comm(e,conj(e,q)))
assert.equal(conj(v,D),comm(e,conj(e,inv(p))))
const sq=mul(conj(e,q),conj(e,inv(q)),pow(e,-2))
const W=mul(inv(q),pow(e,-2))
assert.equal(sq,conj(comm(C,mul(q,e)),W))

// These five strings match Statement.lean and Core/SecondFortyTwo.lean at #8, 2cfe9b5.
export const words = {
  "targetText": "YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx",
  "text42": "YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx",
  "text84": "YxyXYXyxYxyxxYXyxYxyXYXyyxYYxyxYXyXYxyXXYXyXYxyxYXyyxYxyxYXXyXYXXyXXYxyXYXXyXXYXyXXY",
  "text100": "YxyXYXyxYxyxYXyXYxyxYXyxYxyXYXyyxYYxyxYXyXYxyXYXyxYxyXYXyXYxyxYXyXXyxxYxyxxYxxyxYxyxYXXyxYxxyxYXXyxY",
  "second42": "xYxyXYXXyXXYXXyXYxyxYXyXYxyxxYxxyxxYxyXYXy"
}
Object.assign(words,{bridge50:v,square70:sq})
const basis={1:n1,4:n4,6:n6,7:n7}
const expand = list => mul(...list.map(i=>pow(basis[Math.abs(i)],Math.sign(i))))
// Build the signed labels separately so that the printed rows work in the presentation.
const opp = list => list.slice().reverse().map(i=>-i)
const M = (a,b) => [...opp(a),...opp(b),...a,...b]
const stack = list => {
  const out=[]
  for(const i of list) {
    if(out.at(-1)===-i)out.pop()
    else out.push(i)
  }
  return out
}
const A=[1,-7], B=[-4,6], J=M(A,B)
const rows = {}
for (const k of [-2,-1,0,1,2]) {
  const f=comm(L,mul(pow(Q,k),P))
  assert.equal(conj(f,D),inv(comm(C,mul(pow(q,1-k),e))))
  const bpower=Array.from({length:Math.abs(k)},()=>k<0?opp(B):B).flat()
  rows['k'+k]=stack(M(J,[...bpower,...A]))
  words['k'+k]=f
}
words.inf=comm(L,Q)
rows.inf=stack(M(J,B))
assert.equal(conj(words.inf,D),conj(comm(C,q),inv(mul(C,q))))
assert.equal(sq,conj(inv(words.k0),mul(D,W)))
assert.equal(words.k1,u)
assert.deepEqual(rows.k1,[-6,4,7,-1,7,-1,-6,4,1,-7,-4,6,-4,6,1,-7])
for(const [id,list] of Object.entries(rows))assert.equal(expand(list),words[id])
assert.deepEqual(Object.keys(rows).map(id=>cyclic(words[id]).length),[78,62,60,60,74,60])
assert.equal(new Set(Object.values(rows).map(a=>necklace(expand(a)))).size,6)
assert.equal(sq.length,70)
assert.equal(cyclic(sq).length,60)
assert.equal(v.length,50)
for(const [r,s] of [['x','y'],['y','x']]) for(const i of [-1,1]) for(const j of [-1,1]) {
  const images={x:pow(r,i),X:pow(r,-i),y:pow(s,j),Y:pow(s,-j)}
  assert.notEqual(necklace([...v].map(c=>images[c]).join('')),necklace(words.targetText))
}

// Check the literal free equality. No use of x^5 = y^5 = 1 is allowed here.
function check(target,roots) {
  assert(Array.isArray(roots))
  const out=[]
  function append(w) {
    for(const c of w) {
      if(out.at(-1)===inverse[c])out.pop()
      else out.push(c)
    }
  }
  for(const r of roots) {
    assert(typeof r==='string' && !/[^xyXY]/.test(r),'expected a word over xyXY')
    for(let i=0;i<5;i++)append(r)
  }
  append(inv(target))
  assert.equal(out.length,0,'product times inverse target has nonzero reduced length')
}
check('xxxxx',['x','Yx','Xy'])
assert.throws(()=>check('xxxxx',['X']))
assert.throws(()=>check('xxxxx',['x','?']))
assert.throws(()=>check('xxxxx',{}))
import { readFileSync } from 'node:fs'
import { pathToFileURL } from 'node:url'
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const args=process.argv.slice(2)
  if(!args.length) {
    for(const [id,w] of Object.entries(words)) {
      console.log(id,w.length,cyclic(w).length,w)
      if(rows[id])console.log('  signed labels',JSON.stringify(rows[id]))
    }
  } else {
    const [id,file]=args
    assert(args.length===2 && Object.hasOwn(words,id),'usage: node targets.mjs KEY roots.json')
    const roots=JSON.parse(readFileSync(file,'utf8'))
    check(words[id],roots)
    console.log('Exact product for',id,'with',roots.length,'factors')
  }
}
