// codex-2f29. Exact elimination over F_5 for the mixed square cases.
// Run with node Quadratic.mjs. No imports beyond the standard library.
import assert from 'node:assert/strict'

const limit = 12
const words = []
function grow(w) {
  if (w.includes('xxxxx') || w.includes('yy')) return
  words.push(w)
  if (w.length < limit) { grow(w+'x'); grow(w+'y') }
}
grow('')
words.sort((a,b) => a.length-b.length || (a>b)-(a<b))
const n = words.length
const index = new Map(words.map((w,i) => [w,i]))
const vector = () => new Int32Array(n)
const one = () => { const v = vector(); v[0] = 1; return v }

// u = 1+x, v = 1+y-tx.  x^5 = 0, y^2 = l*y+c.
// dir = 0,1 append x,y and dir = 2,3 prepend x,y.
function check(t,l,c) {
  const edges = Array.from({length:4}, (_,dir) => words.map((w,i) => {
    if (w.length === limit) return null
    const a = 'xy'[dir%2], z = dir<2 ? w+a : a+w
    if (z.includes('xxxxx')) return []
    if (z.includes('yy')) return [[i,l],[index.get(dir<2 ? w.slice(0,-1) : w.slice(1)),c]]
    return [[index.get(z),1]]
  }))
  function letter(dst,dir,i,h) {
    assert(words[i].length < limit)
    for (const [j,d] of edges[dir][i]) {
      assert(j !== undefined)
      dst[j] = (dst[j]+d*h)%5
    }
  }
  function evaluate(w) {
    let v = one()
    for (const g of w) {
      const out = v.slice()
      for (let i=0;i<n;i++) if (v[i]) {
        letter(out,0,i,(g==='u'?1:5-t)*v[i])
        if (g==='v') letter(out,1,i,v[i])
      }
      v = out
    }
    return v
  }

  // Every inserted row is a true relation, with largest pivot first.
  // A pivot below the limit enters the queue once, for both left and
  // right multiplication by x and y. No term over the limit is dropped.
  const rows = new Array(n), queue = []
  function insert(v) {
    for (let i=n-1;i>=0;i--) if (v[i]) {
      if (rows[i]) {
        const a = 5-v[i]
        for (const [j,d] of rows[i]) v[j] = (v[j]+a*d)%5
      } else {
        const inv = [0,1,3,2,4][v[i]]
        const row = []
        for (let j=i;j>=0;j--) if (v[j]) row.push([j,v[j]*inv%5])
        rows[i] = row
        if (words[i].length < limit) queue.push(row)
        return
      }
    }
  }
  function equation(a,b) {
    if (Math.max(a.length,b.length)>limit) return
    const v=evaluate(a), w=evaluate(b)
    for (let i=0;i<n;i++) v[i] = (v[i]+5-w[i])%5
    insert(v)
  }
  equation('vvvvv','')
  for (const g of ['uv','vu']) for (let i=1;i<=4;i++) for (let j=1;j<=4;j++) {
    // Split (g[0]^i g[1]^j)^5 at any block boundary. Invert the suffix.
    const blocks = Array.from({length:10}, (_,k) => g[k%2].repeat(k%2 ? j : i))
    for (let k=0;k<=10;k++) {
      const a = blocks.slice(0,k).join('')
      const b = blocks.slice(k).reverse().map(w=>w[0].repeat(5-w.length)).join('')
      equation(a,b)
    }
  }
  for (const row of queue) for (let dir=0;dir<4;dir++) {
    const v=vector()
    for (const [i,h] of row) letter(v,dir,i,h)
    insert(v)
  }
  const counts = Array(limit+1).fill(0)
  words.forEach((w,i)=>{ if (!rows[i]) counts[w.length]++ })
  return counts
}

let cases=0
for (let t=1;t<=4;t++) for (let l=0;l<=4;l++) for (let c=0;c<=4;c++) {
  if (t===4 && !l && !c) continue // (v-u)^2=0, handled directly
  const d=check(t,l,c)
  if (c) assert(d.every(x=>x===0))
  else if (l) assert(d.slice(5).every(x=>x===0))
  else {
    console.log('t',t,'remaining columns',d.join(' '))
    assert(d[limit]<=5)
  }
  cases++
}
console.log(n,'columns,',cases,'cases checked')
