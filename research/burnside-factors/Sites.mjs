// research/burnside-factors/Sites.mjs
// codex-2127 · #613
import assert from 'node:assert/strict'

const inv=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
const swap=w=>w.replace(/[aAbB]/g,x=>({a:'b',b:'a',A:'B',B:'A'})[x])
const power=s=>s<0?'A'.repeat(-s):'a'.repeat(s)
const U='abab', V='baba', D='BABAB'
function states(bound){
  const list=[{w:'abaBBBaba',v:'abab_baba'}]
  for(const l of [U,D])for(const r of [V,D])for(let s=-bound;s<=bound;s++){
    const extra=Number(l===D)+Number(r===D)
    if((s+extra)%5===0)list.push({w:l+power(s)+r,v:U+'_'.repeat(Math.abs(s)+extra)+V})
  }
  return list
}

// Supplemental free replay of the linear component through length 52.
// Each edge is a literal conjugated fifth power. No quotient oracle.
function reduce(w){
  const line=[]
  for(const x of w)if(line.at(-1)===inv(x))line.pop()
  else line.push(x)
  return line.join('')
}
const limit=52
const expected=new Set(states(limit).map(x=>x.w).filter(w=>w.length<=limit))
const seen=new Set([U+V])
for(const w of seen){
  for(let q=1;5*q<=2*w.length+2;q++){
    const m=Math.ceil((5*q-2)/2)
    for(let i=0;i+m<=w.length;i++){
      const r=w.slice(i,i+q), f=r.repeat(5), h=w.slice(0,i)
      if(r[0]===inv(r.at(-1))||w.slice(i,i+m)!==f.slice(0,m))continue
      const t=reduce(h+inv(f)+inv(h)+w)
      assert.equal(t,reduce(h+inv(f.slice(m))+w.slice(i+m)))
      if(t.length<=limit)seen.add(t)
    }
  }
}
assert.deepEqual(seen,expected)
console.log('linear words at peak',limit,seen.size)

let a='a',b='b'
for(let j=0;j<7;j++) [a,b]=[a+b,b+a]
const block={a:a.slice(0,32),b:b.slice(0,32)}
assert.equal(block.a.slice(9,19),'a'+U+V+'a')
for(const x of ['a','b'])for(const y of ['a','b'])assert(a.slice(0,8).includes(x+y))
const factors=(s,n)=>new Set(Array.from({length:s.length-n+1},(_,i)=>s.slice(i,i+n)))
const gaps=(x,y)=>block[x].slice(18)+block[y].slice(0,10)
const list=states(78)
const options={a:list.map(s=>s.w),b:list.map(s=>swap(s.w))}

// Every short window touching a site starts inside that site or in
// the previous 24 letters. Stop a branch at its first mismatch.
let count=0
for(const letters of factors(a.slice(0,32),5)){
  const [x,y,z,t,u]=letters, pre=gaps(x,y), post=gaps(y,z), next=gaps(z,t), last=gaps(t,u)
  function test(w,q,m,start,end,level){
    for(let j=q;j<Math.min(w.length,m);j++)if(w[j]!==w[j-q])return
    if(w.length>=m){
      if(new Set(w.slice(0,q)).size>1)assert(q===2&&start<=0&&end>=m)
      return
    }
    assert(level<3)
    for(const h of options[level===1?z:t])
      test(w+h+(level===1?next:last),q,m,start,end,level+1)
  }
  for(const w of options[y]){
    const v=pre+w+post
    for(let q=2;q<=30;q++){
      const m=Math.ceil((5*q-2)/2)
      for(let i=Math.max(0,25-m);i<24+w.length;i++){
        count++
        test(v.slice(i),q,m,24-i,24+w.length-i,1)
      }
    }
  }
}
console.log('initial short-window tests',count)

// Verify that each centered 15-letter neighborhood has a single output.
// Also collect every possible 16-letter factor away from a junction.
const H=new Map(), F=new Set()
function add(raw,decoded=raw){
  for(const f of [x=>x,inv,swap,x=>inv(swap(x))]){
    const w=f(raw),v=f(decoded)
    assert.equal(w.length,v.length)
    for(let i=7;i<w.length-7;i++){
      const key=w.slice(i-7,i+8)
      if(H.has(key))assert.equal(H.get(key),v[i])
      H.set(key,v[i])
    }
    for(const key of factors(w,16))F.add(key)
  }
}
add(a)
for(const x of 'ab')for(const z of 'ab')for(const {w,v} of list){
  const pre=gaps(x,'a'), post=gaps('a',z)
  add(pre+w+post,pre+v+post)
}
console.log('internal decoder entries',H.size)

// The final level-six block of P is theta^6(a) at odd depth.
// Only the first and last 45 letters of c are used.
for(const i of [5,9]){
  const c=a.slice(i+2,i+47)+a.slice(0,64)+a.slice(0,i), C=inv(c)
  for(const [l,r] of [[C,c],[c,C]]){
    const seam=l.slice(-45)+'aa'+r.slice(0,45)
    const twin=l.slice(-45)+'a'+r.slice(0,45)
    const other=r.slice(-45)+'a'+l.slice(0,45)
    for(const z of [seam,twin,other])for(let j=7;j<z.length-7;j++){
      const key=z.slice(j-7,j+8)
      if(H.has(key))assert.equal(H.get(key),z[j])
    }
    for(const [word,sibling] of [[seam,twin],[twin,seam]]){
      const f=word.slice(37,53)
      assert(!F.has(f)&&!sibling.includes(f)&&!other.includes(f))
      assert.equal(word.indexOf(f),37)
      assert.equal(word.lastIndexOf(f),37)
      const possible=[]
      for(let j=38;j<53;j++)for(let e=1;e<=14;e++){
        if(word.slice(j-e,j)!==word.slice(j,j+e))continue
        const repaired=word.slice(0,j-e)+word.slice(j)
        if(repaired.includes(sibling.slice(37,53)))possible.push([j-45,e])
      }
      assert.deepEqual(possible,word===seam?[[1,1]]:[])
      console.log('cut',i,word===seam?'seam':'twin',f,possible)
    }
  }
}
