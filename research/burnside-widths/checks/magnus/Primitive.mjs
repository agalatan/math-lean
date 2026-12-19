// Primitive.mjs
// Certify the spanning assertion used in the Magnus digit expansion.
import assert from 'node:assert/strict'

const bits = (n,k) => k.toString(2).padStart(n,'0')
const words = n => Array.from({length: 1<<n}, (_,k) => bits(n,k))
const lyn = w => [...w].every((_,i) => i===0 || w<w.slice(i))
const weight = w => w.split('1').length-1
const brackets = new Map()
// Homogeneous tensors are stored as lists of nonzero [word,coefficient] pairs.
function bracket(w) {
  if (brackets.has(w)) return brackets.get(w)
  assert(lyn(w))
  if (w.length===1) return [[w,1]]
  let i=1
  while(!lyn(w.slice(i))) i++
  const z = new Map()
  const add = (a,v) => z.set(a, ((z.get(a)??0)+v+25)%5)
  for(const [x,c] of bracket(w.slice(0,i))) for(const [y,d] of bracket(w.slice(i))) {
    add(x+y,c*d)
    add(y+x,-c*d)
  }
  const answer = [...z].filter(([a,c])=>c!==0).sort(([a],[b]) => a<b?-1:a>b?1:0)
  assert.deepEqual(answer[0],[w,1])
  brackets.set(w,answer)
  return answer
}
function commutatorFifth() {
  let z=[['',1]]
  for(let i=0;i<5;i++)
    z=z.flatMap(([x,c])=>[[x+'01',c],[x+'10',(5-c)%5]])
  return z
}
function rank(rows,k) {
  const basis = Array(k)
  let r=0
  for(const a of rows) {
    for(let i=0;i<k;i++) {
      if(!a[i]) continue
      const b=basis[i]
      if(!b) {
        const u=[0,1,3,2,4][a[i]]
        for(let j=i;j<k;j++) a[j]=(a[j]*u)%5
        basis[i]=a
        r++
        break
      }
      const u=5-a[i]
      for(let j=i;j<k;j++) a[j]=(a[j]+u*b[j])%5
    }
  }
  return r
}
// A row indexed by (a,b) counts assignments of the slots in each word to
// two nonempty subsequences a,b. The number of ones is conserved.
function certify(block,extra) {
  const n=block[0].length, k=block.length
  const rows=new Map()
  for(let j=0;j<k;j++) {
    for(let m=1;m<(1<<n)-1;m++) {
      let a=1,b=1
      for(let i=0;i<n;i++) {
        const t=Number(block[j][i])
        if((m>>i)&1) a=2*a+t
        else b=2*b+t
      }
      const key=a*(1<<n)+b
      if(!rows.has(key)) rows.set(key,new Uint8Array(k))
      const row=rows.get(key)
      row[j]=(row[j]+1)%5
    }
  }
  const vectors=block.filter(lyn).map(bracket).concat(extra)
  const pivots=new Set()
  const index=new Map(block.map((a,i)=>[a,i]))
  for(const v of vectors) {
    const z=v.map(([a,c])=>[index.get(a),c])
    const [lead,u]=z[0]
    assert.equal(u,1)
    assert(!pivots.has(lead))
    pivots.add(lead)
    assert(z.every(([i])=>i>=lead))
    for(const row of rows.values()) {
      let c=0
      for(const [i,t] of z) c+=row[i]*t
      assert.equal(c%5,0)
    }
  }
  const r=rank(rows.values(),k)
  assert.equal(k-r,vectors.length)
  return r
}
for(let n=1;n<=10;n++) {
  const w=words(n)
  let r=0
  for(let l=0;l<=n;l++) {
    let extra=[]
    if(n===5 && (l===0 || l===5)) extra=[[[l===0?'00000':'11111',1]]]
    if(n===10 && l===5) extra=[commutatorFifth()]
    r+=certify(w.filter(t=>weight(t)===l),extra)
  }
  console.log(n,w.length,r,w.length-r,w.filter(lyn).length)
}
