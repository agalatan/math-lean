// research/burnside-star/cancellation/RowCosets.mjs
// codex-c94b, #733. Index upper bound by forced equalities, no HWW input.
import assert from 'node:assert/strict'

// Letters 0,1,2,3 stand for x,X,y,Y respectively. Capital means inverse.
const encode = word => Array.from(word, ch => 'xXyY'.indexOf(ch))
const inverse = w => w.slice().reverse().map(i => i ^ 1)
const cycle = (w,i) => w.slice(i).concat(w.slice(0,i))
const rules = [[],[],[],[]]
function relator(w, power=1) {
  for (const v of [w,inverse(w)]) for (let i=0; i<w.length; ++i) {
    const [a,...tail] = Array(power).fill(cycle(v,i)).flat()
    rules[a].push(tail)
  }
}
const r = encode('YXyxYxyX') // [x^y,x^{-1}]
relator([...inverse(r),3,...r,2])
function roots(w) {
  if (w.length && (w[0]^1)!==w.at(-1)) {
    let keep = true
    for (const v of [w,inverse(w)]) for (let i=0;i<w.length;++i) {
      const t = cycle(v,i).join('')
      if (t<w.join('') || (i && t===w.join(''))) keep = false
    }
    if (keep) relator(w,5)
  }
  if (w.length<5) for (let a=0;a<4;++a)
    if ((a^1)!==w.at(-1)) roots([...w,a])
}
roots([])
function enumerate(subgroup,expected) {
  const table = [null], parent=[0], edges=[], pairs=[]
  function fresh() {
    const x = parent.length
    assert.ok(x<200000)
    parent.push(x)
    table.push([0,0,0,0])
    return x
  }
  function get(x) {
    while (parent[x]!==x) {
      parent[x]=parent[parent[x]]
      x=parent[x]
    }
    return x
  }
  function link(x,a,y) {
    assert.ok(x && y && get(x)===x && get(y)===y && a>=0 && a<4)
    const u=table[x][a], v=table[y][a^1]
    if (u && u!==y) pairs.push([u,y])
    if (v && v!==x) pairs.push([v,x])
    if (!u && !v) {
      table[x][a]=y
      table[y][a^1]=x
      edges.push([x,a])
    }
  }
  function merge() {
    while (pairs.length) {
      const [u,v]=pairs.pop()
      let x=get(u), y=get(v)
      if (x===y) continue
      if (x>y) [x,y]=[y,x]
      const row=table[y]
      for (let a=0;a<4;a++) if (row[a]) {
        assert.equal(table[row[a]][a^1],y)
        table[row[a]][a^1]=0
      }
      parent[y]=x
      table[y]=null
      for (let a=0;a<4;a++) if (row[a]) link(x,a,get(row[a]))
    }
  }
  function scan(x,y,w) {
    let i=0, j=w.length
    while (i<j && table[x][w[i]]) x=table[x][w[i++]]
    if (i===j) {
      if (x!==y) pairs.push([x,y])
      return
    }
    while (i+1<j && table[y][w[j-1]^1]) y=table[y][w[--j]^1]
    if (i+1===j) link(x,w[i],y)
  }
  function deduce() {
    while (edges.length) {
      const [v,a]=edges.pop()
      let x=get(v), y=table[x][a]
      if (!y) continue
      for (const w of rules[a]) {
        scan(y,x,w)
        if (pairs.length) {
          merge()
          x=get(x)
          y=table[x][a]
          assert.ok(y)
        }
      }
    }
  }
  const base=fresh()
  for (const w of subgroup) {
    let x=base
    for (let i=0;i<w.length;i++) {
      const y=i===w.length-1 ? base : table[x][w[i]] || fresh()
      link(x,w[i],y)
      merge()
      x=get(y)
    }
  }
  deduce()
  for (let x=1;x<parent.length;x++) if (x===get(x)) {
    for (let a=0;a<4 && x===get(x);++a) if (!table[x][a]) {
      link(x,a,fresh())
      deduce()
    }
  }
  let count=0
  for (let x=1;x<parent.length;x++) if (x===get(x)) {
    ++count
    for (let a=0;a<4;++a) {
      const y=table[x][a]
      assert.ok(y && y===get(y))
      assert.equal(table[y][a^1],x)
      for (const w of rules[a]) assert.equal(w.reduce((z,c)=>table[z][c],y),x)
    }
  }
  assert.equal(count,expected)
  console.log('Complete table:',count,'live rows from',parent.length-1,'names.')

  return {table,base}
}
enumerate([[2],r],3125)
const {table,base}=enumerate([[2]],15625)

// Prove the reverse bound and check exponent five. The orbit of the base
// supplies a word for each point. A second point is moved by the stabilizer.
const words=[]
words[base]=[]
const queue=[base]
for (const x of queue) for (let a=0;a<4;a++) {
  const y=table[x][a]
  if (!words[y]) {
    words[y]=[...words[x],a]
    queue.push(y)
  }
}
assert.equal(queue.length,15625)
assert.equal(table[base][2],base)
const other=queue.find(x=>table[x][2]!==x)
assert.ok(other)
let checked=0
for (const x of queue) for (let k=0;k<5;k++) {
  const w=[...Array(k).fill(2),...words[x]]
  for (const p of [base,other]) {
    let q=p
    for (let i=0;i<5;i++) for (const a of w) q=table[q][a]
    assert.equal(q,p)
  }
  ++checked
}
console.log('All',checked,'elements have fifth power one.')
