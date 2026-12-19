// burnside-5/tools/FixedLift.mjs
import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { rows } from "./hww.mjs"

// x = g2, y = g1. The tail on g11,...,g34 is abelian.
const blank = () => new Uint32Array(35)
const tab = Array.from({length:35}, () => Array(35).fill([]))
for (const [[j,i],w] of rows) {
  assert(j > i && j <= 34 && i >= 1 && i <= 10 && w.every(k => k > j && k <= 34))
  tab[j][i] = w
}

// Append gi. Cache the conjugate by gi of the part on g(i+1),...,g10.
// Each recursive call has strictly larger generator index.
const cache = Array.from({length:11}, (_,i) => i ? new Uint8Array(35*5**(10-i)) : null)
const work = Array.from({length:11}, blank)
function append(v,i) {
  if (i > 10) { v[i] = (v[i]+1)%5; return }
  let key = 0
  for (let j=i+1;j<=10;j++) key = key*5+v[j]
  const p = cache[i], idx = key*35, t = work[i]
  if (!p[idx]) {
    t.fill(0)
    for (let j=i+1;j<=10;j++) for (let r=0;r<v[j];r++) {
      append(t,j)
      for (const z of tab[j][i]) append(t,z)
    }
    t[0] = 1
    p.set(t,idx)
  }
  for (let j=11;j<=34;j++) t[j] = p[idx+j]
  for (let j=11;j<=34;j++) if (v[j]) {
    t[j] += v[j]
    for (const z of tab[j][i]) t[z] += v[j]
  }
  v[i] = (v[i]+1)%5
  for (let j=i+1;j<=10;j++) v[j] = p[idx+j]
  for (let j=11;j<=34;j++) v[j] = t[j]%5
}

// Echelon basis of the fixed tail. The article rules out earlier coordinates.
const C = [[11,24,24,24,24,30,30,30,30], [16,33,33,33], [23], [25],
  [26,31,31,31,33,33,33,33], [29], [32], [34]]
const omit = blank()
for (const c of C) {
  const v = blank()
  for (const j of c) for (const k of tab[j][1]) v[k]++
  assert(v.every(n => n%5 === 0))
  assert(!omit[c[0]])
  omit[c[0]] = 1
}
assert.equal(new Set(tab.slice(11).map(r => r[1][0]).filter(Boolean)).size,16)

// Write w = y^j c r with c in the fixed tail. Normalize by LEFT multiplication.
// To remove a basis vector move it across the prefix on g2,...,g10.
// The pivot is unchanged, since all commutators go to higher indices.
const u = blank(), d = blank()
function strip(v) {
  u.set(v)
  let m = 0
  for (const c of C) {
    const i = c[0]
    if (!u[i]) continue
    if (i===11 || i===16 || i===26) m += u[i]*(i===11 ? 1 : i===16 ? 5 : 25)
    d.fill(0)
    for (const j of c) d[j]++
    for (let j=2;j<=10;j++) for (let z=0;z<v[j];z++) {
      for (let k=34;k>=i;k--) if (d[k]) {
        for (const q of tab[k][j]) d[q] = (d[q]+d[k])%5
      }
    }
    const a = 5-u[i]
    for (let k=i;k<=34;k++) u[k] = (u[k]+a*d[k])%5
  }
  return m
}

// Split a word of length at most 31 as v w^{-1} at a middle letter boundary.
// Retain every half with its length and literal spelling, including duplicates
// of the same coset. Skip only the pairs with total length above 31.
// The two exact keys encode 12 and 13 base-five digits. Hashing only selects
// a bucket. No probabilistic equality or modular hash comparison is used.
const capacity = 11985237
const bucket = new Uint32Array(2**24)
const array = () => new Uint32Array(capacity+1)
const left = array(), right = array(), link = array(), bits = array()
const size = new Uint8Array(capacity+1), tag = new Uint8Array(capacity+1)
const digits = Array.from({length:33},(_,i) => i+2).filter(i => !omit[i])
assert.equal(digits.length,25)
const inv = w => [...w].reverse().map(c => String.fromCharCode(c.charCodeAt(0)^32)).join("")
function spell(b,n) {
  let s = ""
  while (n--) { s = "xXyY"[b&3]+s; b >>>= 2 }
  return s
}
const words = new Set()
let count = 0, distinct = 0
function visit(v,w,n,i) {
  const m = strip(v)
  let a = 0, b = 0
  for (let j=0;j<12;j++) a = 5*a+u[digits[j]]
  for (let j=12;j<25;j++) b = 5*b+u[digits[j]]
  const k = (Math.imul(a,1597334677)^Math.imul(b,3812015801))>>>8
  let fresh = true
  for (let j=bucket[k];j;j=link[j]) if (left[j]===a && right[j]===b) {
    fresh = false
    if (tag[j]===m || n+size[j]>31) continue
    const s = spell(w,n)+inv(spell(bits[j],size[j]))
    assert.equal(s.length,31,s)
    words.add(s<inv(s) ? s : inv(s))
  }
  if (fresh) distinct++
  count++
  assert(count<=capacity)
  link[count] = bucket[k]
  bucket[k] = count
  bits[count] = w
  size[count] = n
  tag[count] = m
  left[count] = a
  right[count] = b
  if (n===16) return
  const t = levels[n]
  t.set(v)
  for (let j=1;j<=4;j++) {
    append(t,i)
    const r = Math.min(j,5-j)
    const z = (i===1 ? 2 : 0)+(j>2 ? 1 : 0)
    if (n+r<=16) visit(t,r===1 ? 4*w+z : 16*w+5*z,n+r,3-i)
  }
}
const levels = Array.from({length:16},blank)
visit(blank(),0,0,2)
assert.equal(count,capacity)
const exponent = w => [...w].reduce((n,c) => n+(c==="y")-(c==="Y"),0)
const normalized = [...words].filter(w => exponent(w)%5===0)

// Use the same r0 as the proof of Schreier.sound, on the swapped commutator.
// A discrepancy on one point is enough. Both affine starting values 0 and 1
// are included so that the test also detects a change of slope.
const source = readFileSync(new URL("../Burnside5/Tools/Basis.lean",import.meta.url),"utf8")
const chunk = source.split("def r0 : Table\n")[1].split("\n").slice(0,4)
const r0 = Object.fromEntries(chunk.map(line => {
  const [,letter,hex] = /^ \| (.) => (0x[0-9a-f]+)$/.exec(line)
  return [letter,Array.from({length:125},(_,i) => Number((BigInt(hex)>>BigInt(15*i))&32767n))]
}))
function moves(w) {
  const swap = {x:"y",y:"x",X:"Y",Y:"X"}
  const target = [...inv(w)+"Y"+w+"y"].map(c => swap[c])
  for (let k=0;k<125;k++) for (const j of [0,1]) {
    let a=k,b=j
    for (const c of target) {
      const t = r0[c][a]
      a = (t&127)%125
      b = (b*((t>>7)&15)+(t>>11))%11
    }
    if (a!==k || b!==j) return true
  }
  return false
}
for (const w of words) {
  assert(/^(?:X[yY]{1,2}x[yY]{1,2})*X[yY]{1,2}x$/.test(w) ||
         /^(?:x[yY]{1,2}X[yY]{1,2})*x[yY]{1,2}X$/.test(w))
  assert(moves(w))
  // Use x^{-1} as the marking in the half beginning with a positive x.
  const v=blank()
  for (const l of w) {
    const isX=l.toLowerCase()==="x"
    const positive=isX ? l!==w[0] : l==="y"
    for(let i=0;i<(positive ? 1 : 4);i++) append(v,isX ? 2 : 1)
  }
  assert(v[11]!==0 && v[11]===v[16] && v[11]+v[26]===5)
}

// Expand the two lists in the text, reducing in C5 * C5 before substitution.
// Inversion identifies a word with the inverse spelling, without cyclic shifts.
function reduce(w) {
  const s=[]
  for (const c of w) {
    const a=c.toLowerCase(), n=c===a ? 1 : 4
    if (s.length && s.at(-1)[0]===a) s.at(-1)[1]=(s.at(-1)[1]+n)%5
    else s.push([a,n])
    if (s.at(-1)[1]===0) s.pop()
  }
  return s.map(([a,n]) => n<=2 ? a.repeat(n) : a.toUpperCase().repeat(5-n)).join("")
}
const pow = (w,n) => (n<0 ? inv(w) : w).repeat(Math.abs(n))
const cj = (w,t) => inv(t)+w+t
const leftBracket = (w,t) => w+t+inv(w)+inv(t)
const expanded = new Set()
function include(h,unit) {
  const base = reduce(h).replace(/^[aA]+|[aA]+$/g,"")
  for (const x of ["x","X"]) for (const y of ["y","Y"]) {
    const b = cj(y,x)
    const w = reduce([...base].map(l => ({a:y,A:inv(y),b,B:inv(b)})[l]).join(""))
    assert.equal(w.length,31)
    assert.equal(exponent(w)%5!==0,unit)
    expanded.add(w<inv(w) ? w : inv(w))
  }
}
{
  const a="a", A="A", u=leftBracket(a,"b"), U=inv(u)
  const P=cj(u,A), Q=cj(u,a), T=A+A+u
  for (const [l,r] of [
    [U+U+P+Q,cj(a,u+u)+pow(cj(a,u),-2)+a],
    [Q+U+U+P,A+cj(a,U)+cj(a,u)+A],
    [u+inv(Q)+inv(P)+u,a+a+cj(A,inv(T))+cj(A,T)],
    [P+Q+U+U,a+pow(cj(a,U),-2)+cj(a,U+U)]
  ]) {
    assert.equal(reduce(l),reduce(r))
    include(l,true)
  }
}
assert.equal(expanded.size,16)
for (const [i,r,s,rotations] of [
  [1,-2,1,[0,1,2,3,4,5]], [1,-1,-2,[0,1,4,5]], [1,1,2,[2,3]],
  [2,1,-1,[0,2]], [2,-1,1,[4]]
]) {
  const P=cj(pow("a",r),pow("b",i)), Q=cj(pow("a",s),pow("b",i+1))
  const syll=[P,Q,pow(P,-2),Q,P,pow(Q,-2)]
  const U=leftBracket(P,Q), T=P+inv(Q)
  assert.equal(reduce(syll.join("")),reduce(U+cj(inv(U),T)))
  for (const n of rotations) include(syll.slice(n).concat(syll.slice(0,n)).join(""),false)
}
assert.equal(expanded.size,76)
assert.deepEqual(expanded,words)
const abelian = new Set([6,11,16,...Array.from({length:16},(_,i) => i+19)])
for (const j of abelian) {
  for (const i of abelian) assert.equal(tab[j][i].length,0)
  for (const i of [1,4]) assert(tab[j][i].every(q => abelian.has(q)))
}
// The opposite rotations form disjoint pairs covering the 60 normalized words.
const paired = new Set()
for (const x of ["x","X"]) for (const [i,r,s] of [[1,-2,1],[1,1,2],[2,1,-1]]) {
  for (const y of i===2 ? ["y"] : ["y","Y"]) {
    const b=cj(y,x), P=cj(pow(y,r),pow(b,i)), Q=cj(pow(y,s),pow(b,i+1))
    const syll=[P,Q,pow(P,-2),Q,P,pow(Q,-2)]
    const W=n=>reduce(syll.slice(n).concat(syll.slice(0,n)).join(""))
    for (let n=0;n<3;n++) {
      if (i===2) assert.equal(W(n+3),W(n).replace(/[yY]/g,inv))
      for (const w of [W(n),W(n+3)]) paired.add(w<inv(w) ? w : inv(w))
    }
  }
}
assert.deepEqual(paired,new Set(normalized))
assert.equal(distinct,8502027)
assert.equal(normalized.length,60)
console.log({count,distinct,words:words.size,normalized:normalized.length})
