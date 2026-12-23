// research/burnside-star/rank/LightTurns.cjs
// codex-2127. #768. Exact turn weights for the two literal TwoLines products.
'use strict'
const assert = require('node:assert/strict')
const bar = c => String.fromCharCode(c.charCodeAt(0) ^ 32)
const inv = s => [...s].reverse().map(bar).join('')
function reduce(s) {
  const a = []
  for (const c of s) {
    if (a.at(-1) === bar(c)) a.pop()
    else a.push(c)
  }
  return a.join('')
}
function cyclic(s) {
  s = reduce(s)
  while (s.length > 1 && bar(s[0]) === s.at(-1)) s = s.slice(1, -1)
  return s
}
const lyndon = s => Array.from({length: s.length - 1}, (_, i) => s < s.slice(i + 1)).every(Boolean)
function L(s) {
  if (s.length === 1) return s
  for (let i = 1; i < s.length; ++i) if (lyndon(s.slice(i))) {
    const x = L(s.slice(0, i)), y = L(s.slice(i))
    return reduce(inv(x) + inv(y) + x + y)
  }
  throw new Error(s)
}
const C = (h, x) => h + x + inv(h)
const c = L("abb"), d = L("abbb"), u = L("aaabab"), v = L("aababb"), w = L("aabbab"), z = L("ababbb")
const r = "ab" + v + w + w + inv(z), s = "aB" + inv(u) + v + z + z
const t = "ab" + c + d + u + v + v + inv(z), l = "aB" + c + u + w
const x = "ab" + u, y = "aB" + u, h = "aB" + c + d + d + d + u + v + v + v
const f = L("aaab"), g = L("aab"), k = L("ab"), m8 = L("aabababb"), n8 = L("aabaabab")
const J = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"
const cases = [
  [C(f+f+f+c+c+c, inv(x+m8+m8+m8)), C("b"+c+g, inv(x)), C("bbb"+k, x+x),
    y+n8+n8+n8, C("bb", h+h), C("bbb"+k+k, h+h)],
  [r, C("bb", s), inv(t), C("bb", l+l)]
]
const words = cases.map(roots => reduce(inv(J) + roots.map(w => w.repeat(5)).join("")))
assert.deepEqual(words.map(w => w.length), [6500, 3494])

// All signed cyclically reduced light roots, with rotations and both orientations.
const laws = []
function addLaw(s) {
  if (s.length && bar(s[0]) !== s.at(-1)) laws.push(s)
  if (s.length < 5) for (const e of "abAB") if (bar(e) !== s.at(-1)) addLaw(s+e)
}
addLaw("")
assert.equal(laws.length, 372)

// Units in the mod-5 Magnus algebra through degree nine. A monomial's
// index is its bit string (X=0,Y=1) prefixed with a sentinel 1.
const degree = 9, N = 2 << degree
function ident() {
  const z = new Uint8Array(N)
  z[1] = 1
  return z
}
function mulChar(z, c) {
  const bit = +(c.toLowerCase() === 'b')
  if (c === 'a' || c === 'b') {
    for (let j = z.length-2+bit; j > 1; j -= 2) z[j] = (z[j]+z[j>>1]) % 5
  } else {
    for (let j = 2+bit; j < z.length; j += 2) z[j] = (z[j]+5-z[j>>1]) % 5
  }
  return z
}
function mag(w) {
  const z = ident()
  for (const x of w) mulChar(z, x)
  return z
}

// Nonconstant terms of the light fifths are in degree >=5, so products
// of two such terms vanish. Close their additive span under conjugation.
const basis = Array(N).fill(null), rank = Array(degree+1).fill(0)
function rowReduce(z, insert = false) {
  for (let i = 32; i < N; ++i) if (z[i]) {
    const row = basis[i]
    if (row) {
      const d = 5-z[i]
      for (let j = i; j < N; ++j) z[j] = (z[j]+d*row[j]) % 5
    } else if (insert) {
      const d = [0,1,3,2,4][z[i]]
      for (let j = i; j < N; ++j) z[j] = (z[j]*d) % 5
      basis[i] = z
      rank[31-Math.clz32(i)]++
      return true
    }
  }
  return false
}
function impose(z) {
  if (!rowReduce(z, true)) return
  // Difference u = (1+X) z (1+X)^(-1) - z solves u(1+X) = Xz - zX.
  for (let bit = 0; bit <= 1; ++bit) {
    const u = new Uint8Array(N)
    for (let i = 32; i < N/2; ++i) u[i+((1+bit)<<(31-Math.clz32(i)))] = z[i]
    for (let j = 2+bit; j < N; j += 2) u[j] = (u[j]+10-z[j>>1]-u[j>>1]) % 5
    impose(u)
  }
}
for (const s of laws) {
  const z = mag(s.repeat(5))
  assert.equal(z[1], 1)
  assert(!z.subarray(2, 32).some(Boolean))
  z[1] = 0
  impose(z)
}
assert.deepEqual(rank.slice(5), [6,5,14,25,50])

// Prefix classes. For each degree-4 truncation choose a common
// representative r. Only q=r^(-1) through degree 4 affects q(z-r).
function inverseLow(z) {
  const q = new Uint8Array(32)
  q[1] = 1
  for (let i = 2; i < 32; ++i) {
    let v = z[i]
    for (let k = 1; (i>>k)>1; ++k) v += z[i>>k]*q[(i%(1<<k))+(1<<k)]
    q[i] = (5-v%5)%5
  }
  return q
}
function relative(z, r, q) {
  const y = new Uint8Array(N)
  for (let i = 32; i < N; ++i) {
    let d = z[i]+5-r[i]
    for (let k = 5; (i>>k)>1; ++k) {
      const j = (i%(1<<k))+(1<<k)
      d += (z[j]+5-r[j])*q[i>>k]
    }
    y[i] = d%5
  }
  rowReduce(y)
  return y
}
// All six heavy boundaries in the first case close individually.
const identity=mag('')
for(const w of cases[0]){
  const z=mag(w.repeat(5))
  assert.deepEqual(z.slice(0,32),identity.slice(0,32))
  assert(!relative(z,identity,identity).some(Boolean))
}

// The 96 cyclically reduced alternating roots, including proper powers,
// with a distinguished positive turn (b-syllable follows a-syllable).
const sy = ['b','B','bb','BB','a','A','aa','AA']
const roots = []
for(let p=0;p<4;p++) for(let q=4;q<8;q++){
  roots.push([p,q])
  for(let r=0;r<4;r++) for(let s=4;s<8;s++){
    if([p,q,r,s].reduce((t,j)=>t+sy[j].length,0)<=5) roots.push([p,q,r,s])
  }
}
assert.equal(roots.length,96)
const trie = {children:[], leaf:false}
for(const r of roots){
  let x=trie
  for(let j=0;j<r.length*5-1;++j){
    const h=r[j%r.length]
    x=x.children[h]??={children:[], leaf:false}
  }
  assert(!x.leaf)
  x.leaf=true
}

// A lookup accelerator only. Always verify all coefficients through
// degree four before comparing additive tails.
function key(z){
  return 5*(5*(5*(5*(5*(5*(5*z[2]+z[3])+z[5])+z[9])+z[11])+z[17])+z[19])+z[23]
}
function exact(z,r,q){
  return Buffer.from(relative(z,r,q)).toString("base64")
}
function compareLow(z,r){
  for(let i=1;i<32;++i)assert.equal(z[i],r[i])
}
function check(W,weights,target,length,count,support){
  assert.equal(W.length,length)
  const map=new Map(), nodes=[],wt=[]
  const z=mag('')
  for(let i=0;i<W.length;++i){
    if(W[(i-1+W.length)%W.length].toLowerCase() !== W[i].toLowerCase()){
      const k=key(z)
      if(!map.has(k))map.set(k,[z.slice(),inverseLow(z),new Map()])
      const [r,q,v]=map.get(k)
      compareLow(z,r)
      const id=exact(z,r,q)
      if(!v.has(id)){
        v.set(id,nodes.length)
        nodes.push(z.slice())
        wt.push(0)
      }
      wt[v.get(id)]+=W[i].toLowerCase()==='b'?1:-1
    }
    mulChar(z,W[i])
  }
  const one=mag('')
  compareLow(z,one)
  assert(!relative(z,one,one).some(Boolean))
  const phi=[...weights].map(c=>({'0':0,'+':1,'-':-1})[c])
  assert.equal(phi.length,nodes.length)
  assert(phi.every(Number.isInteger))
  const score=phi.reduce((s,t,i)=>s+t*wt[i],0)
  assert.equal(score,target)
  for(const [k,[r,q,v]] of map){
    for(const [label,i] of v)if(!phi[i])v.delete(label)
    if(!v.size)map.delete(k)
  }
  let checks=0
  for(let i=0;i<nodes.length;++i)if(phi[i]){
    const z=nodes[i], low=z.slice(0,32)
    function dfs(T,sgn,val,path){
      if(T.leaf){
        assert(Math.abs(val)<=2)
        ++checks
      }
      for(let j=0;j<T.children.length;++j)if(T.children[j]){
        const h=sy[j],next=path+h
        for(const c of h)mulChar(low,c)
        const hit=map.get(key(low))
        let shift=0
        if(hit){
          const [r,q,v]=hit
          compareLow(low,r)
          const w=z.slice()
          for(const c of next)mulChar(w,c)
          shift=phi[v.get(exact(w,r,q))]||0
        }
        dfs(T.children[j],-sgn,val+sgn*shift,next)
        for(let a=h.length-1;a>=0;--a)mulChar(low,bar(h[a]))
      }
    }
    dfs(trie,-1,phi[i],"")
  }
  assert.equal(nodes.length,count)
  assert.equal(phi.filter(Boolean).length,support)
  assert.equal(checks,support*96)
  console.log({length:W.length,nodes:nodes.length,support:checks/96,checks,score,lightBound:Math.ceil(score/2)})
}
// Certificate data in order of first occurrence of a turn vertex.
// Found by linear programming. The check uses integer arithmetic only.
check(cyclic(words[0]),
  "00-00+0+0+000+00-000-00+000+-000-000-0000000000000000000000000000000000000000000000000000000000" +
  "00000-00+000+-000-00+-000-0000+-0-0000+-000-0000+0+-0-0-000-000-00+000+-00+00-000-00+-000-0-000" +
  "-0000+0+-0-00+000+000+0+000+-00+000+000+-00+000+00-00+000+0+-000-00000-+000+00-00+000+00-00+000" +
  "+000+00-00+-000-000-00+000+-00+00-0000+0+0+000+-0000+000+0+-00+0+000+000+0+000+-000-00+00-0-00+" +
  "000+0+000+000+0+0+0+-0000+000+-000-00+00-00+00-0-00+000+-0000+000+0+-0000+000+0+000+00-0000+00-" +
  "000-+000+00-0000+0+0+000+000+-0000+-00+000+000+0+-000-0-0000+000+0+-0-000-00+000+0+000+-0-0000+" +
  "00-00+0+000+00-00+000+-00+0+-000-00+00-0000+0+-000-0000+-00+000+0+000+000+-0-000-0000+0+000+00-" +
  "000-000-000-0-000-00+000+-000-00+000+-000-0-00+000+000+0+0+000+00-00+000+-00+-0-000-00+00-000-0" +
  "-0-0000+000+-00+000+-000-0000+-0-00+-000-00+00-0000+0+-0000+000+0+-000-0-000-000-0-0-000-00000-" +
  "+000+00-000-000-000-+000+000+00-0-000-00+000+-000-00+0+000+00-00+0+000+00-00+000+0+0+-000-00+00" +
  "0+0+000+-00+00-000-00+0+000+0+000+000+0+0+-000-00+000+-000-0-0-000-0000+0+-0000+00-00+000+0+-00" +
  "0-00000-+000+00-00+000+000+00-0000+00-00+0+0+000000000+0000-+000+00-00+00-00+00-0-0++00-0---00+" +
  "00-000-+000+00-00+00-00+00-0--0+00-0---0-00+000+0+000+00-00+00-00+00-+00++00-0---0-00+000+0+000" +
  "+00-00+00-00+00-0-0++00-0---0-00+0000-+000+00-00+00-00+00-0--0+00-0---0-00+-+++0+000+00-000-+00" +
  "0+000+000+00-000-0-000-00+0+++0+00-0++0+00-00+00-00+00-000-+0000-00+0+++0+00--00-+00-00+00-00+0" +
  "0-000-+000+000+0+++0+00--0+0+00-00+00-00+00-000-0-000-00+0+++0+00-0++0+00-00+00-00+00-000-+0000" +
  "+00000+000+0000-00+00-00+00-000-0-000-0-000-000-000-+000+0000-000-0-000-00+0000-+0000-00+000+0+" +
  "000+000+000+00-0000+00-000-00+0000-000-000-000-00+00-00+00-000-+000+0+00000+00-000-0-000-000-00" +
  "0-+000+000+000+00-000-000-000-+000+0000-000-+000+000+000+000+000+000+0000-00+00-000-00+00-000-+" +
  "000+0+0000-00+0000-+00000+00-000-0-000-00+000+0+000+000+000+0+00000+00-000-0-000-00+00000+00-00" +
  "+00-00000-+000+00-0000+00-000-0-000-0-000-00+000+00-000-00+000+00-000-00+0000-0-000-00+000+00-0" +
  "00-000-000-0-000-000-000-00+0000-000-0000+00-00+00-00+00-000-0-000-0-000-00+000+00-000-00+0000-" +
  "0-000-00+0000-+0000-00+000+0+000+00-00000-0-000-00+000+0000+0+000+00-000-00+00-000-00+0000-00+0" +
  "000-0000+00-000-+00000+00-00+00-000-0-00000-00+0+-0000+0+00-0000+-000-0-00+-00+000+-000-00+00-0" +
  "00-00+0+0+-000-0-0000+00-0-000-00+-000-00+00-000-00+0000-00+0000-000-00+000+0+000+0000-0-0000+0" +
  "0-00+00-000-+0000-000-0-00+000+-000-00+00-0000+0+-00+-000-0-0000+000+-000-00+-0-0-0000+-0000+00" +
  "0+-000-00+0+00-00+00-00+0000-0000+00-000-000-00+000+0+000+00000+00-00+00-00+00-000-+00000+000+-" +
  "0-0000+0+00-000-0-000-0-0-0-0-000-0-0000+00-00+000+0+0+0+-000-0-000-0000+0+000+0+0+0+00-000-000" +
  "-00+00-0000+000+00-000-0000+-0000+000+0000-00+00-00+00-000-+000000-00+0+0+000+-000-000-00+000+-" +
  "00+0+-000-00+000+000+-000-0-0-00+-0000+0+000+000+-000-0-00+00-00+0000-00+000+000+00-000-000-00+" +
  "000+0+000+0000-00+000+00-00+00-000-0-0000+00-0-0-000-00+000+000+-000-0-00+0+-000-00+000+00-0-00" +
  "0-0-0-0-0-000-00+00-00+00-000-00000+00-00+00-000-00+000+000+0000-00+00-000-0-000-00+00000+00-00" +
  "0-00+00-000-+0000-0000+0+-000-00+000+00-0-000-00+0+-0-000-00+000+000+0+000+-00+-00+000+0+00-000" +
  "-00+000+-0-000-00+00-000-0000+00-000-000-00+000+000+0+00-0000+00-0000+00-00+00-000-0-0000+00-00" +
  "+-000-0-000-000-00+000+0+0+0+-000-0-000-0000+0+000+0+0+0+0+000+0+000+00-00+000+-0-00+00-0000+00" +
  "0+000+00-000-00+00-00+00000+000+00-000-0-000-000-00+00-000-+0000-0000+0+0+000+-0000+00-0-0000+-" +
  "0-0-0-000-00+00-0000+0+000+-0-0-0-000-00+00-00+00-000-0-00+00-00+00-0000+000+00-00+000+00-000-0" +
  "00-000-000-000-+000+000+000+00-000-+000+00000+0+-000-00+000+00-0-0000+0+-00+-0000+-000-000-0-00" +
  "00+-0-00+-0000+0+00-000-00+000+0+-00+00-00+00000+000+00-000-000-00+000+000+0+0000-000-00+000+00" +
  "-00+00-000-+00000+00-0-00+000+0+000+000+0+000+-0-00+-000-00+000+00-00+000+0+-00+-0000+0+000+00-" +
  "0-0000+0+", 1775,6498,3809,1220)
check(cyclic(words[1]),
  "+-0000+0+000+00-00+00-0000+-0000+000+0+0+000+-0000+00-0-00000-000-0000+00-00+000+00-00+000+00-0" +
  "000+-000-00+000+000+00-00+00-0000+00-000-00+000+0+000+000+00-00+000+000+-000-000-00+000+-000-00" +
  "+0+0+000+0+000+00-00+000000-00000-00+000+-000-00+00-000-00+000+-000-00+00-0000+0000-0-00+00-000" +
  "-000-00+000+0+00-00+0000-000-00+000+-000-000-00+000+-000-00+0+-000-00+00-0000+-00000-00+00000+0" +
  "0-00+00-000-00+0000-00+000+-000-000000+00-00+000+-000-00+00-000-00+000+0+000+0000-00+00-00+000+" +
  "-000-00+00-000-0-000-00+0+-0000+-000-0000+-00000-000-0000+0000-0-00+00-00+000+00-000-0-000-000-" +
  "00+000+00-00+00-000-00+000+000+000+-0000+000+00-00+000+000+-000-000-00+000+-000-00+0+0+000+-000" +
  "-000-0-0000+000+00000+00-00+0+0000-00+000+00-0000+00-00+00000+00-00+000+-000-00+00-000-00+000+-" +
  "00000000000000000000000000000000000000000-0-00+00-000-+000+00-00+000+00-000-0000+000+-000-00+00" +
  "-0000+-000-00+000+0+000+00-00+000+-000-0000+000+00-00+000+0000-00+000+000+-000-00+0000-000-00+0" +
  "+0+00-000-+000+00-00+000+000+00-0000+000+0+000+-000-000-0-0000+-0000+0+000+00-00+000+-000-00+00" +
  "-000000+00-00+0000-000-00+000+00-000-00+000+00-00+0+0+00-000-+000+00-00+00-00+000+000+00-0000+0" +
  "00+-000-000-0-000-0-000-00+000+00-00+000+-000-00+0000-00+000+00000+000+00-00+000+-000-00+000+00" +
  "0+000+0+0+00-000-+000+00-00+0000-000-+000+0000-0-0000+-000-0000+-000-0-0000+-000-00+000+000+00-" +
  "00+000+000+000+00-000-000-00+000+000+00-00+000+000+00-00+0+0+00-000-+000+00-00+000+00-00+000+00" +
  "-00+0000-00+00-0000+-000-00+000+-000-00+000+000+-000-00+00-0000+000+0000-000-00+000+000+-000-00" +
  "+000+00-00+-000-00+00-000-00+000+0+0+0+-0000+-0000+00-0-000-0-0000+00-000-+000+00-00+000+00-000" +
  "00-00+000+-0000+000+000+0+000+00-00+0000-00+00-00+000+000+000+0+000+00-00+00-00+000+0+0+0+0+000" +
  "+-0000+00-00+000+0+00-00+000+0+000+00-0000+00-000-+000+00-000-00+00-0000+00-000-000-00+000+-000" +
  "-00+00-000-0000+00-00+00-0000+000+-0000+-0-0-00+000+0+00-000-0-000-00+0+000+000+0+000+00-00+000" +
  "+00-000-0000+000+-0000+000+00-00+000+00-00+000+0+000+000+000+00-000-0-000-0-0000+000+-000-00+-0" +
  "-0-000-0-0000+00-0-000-00+000+00-000-+000+00-00+00-000-000-0000+000+0+000+000+000+-000-000-00+0" +
  "00+-000-00+00-000-000-000-00+000+000+00-00+000+0+-00+0+000+-0000+00-00+000+-00+000+000+0+000+00" +
  "-00+000+000+00-0000+00-0-000-00+000+0+00-00+000+00-000-+000+000+000+00-000-+000+00-00+000+00-00" +
  "0-00+00-00+00-00+000+00-000-00+00-00+00-00+000+00-000-00+00-000-00+00-000-+000+00-00+000+00-000" +
  "-000-0-00+00-00+000+00-0000+0+00-00+00-00+000+00-000-+000+00-0000+00-000-+000+00-00+0000-00+00-" +
  "000-0-00+00-00+000+00-000-0-000-0-000-00+000+00-0000+00-00+00-00+00-000-+000+00-00+000+00-000-0" +
  "0+00-00+00-000-000-00+000+0+00-00+00-00+000+00-000-+0000-000-00+00-000-+000+00-00+000+00-000-00" +
  "0-0-00+000+00-000-00+000+0+000+0+00-00+000+00-0000+00-00+00-00+00-000-+000+00-00+0000-00+00-000" +
  "-0-00+00-00+0000-00+000+0+00-0-000-00+000+00-000-+000+000+000+00-000-+000+00-00+000+00-000-000-" +
  "0-00+000+00-000-00+000+-0000+0+00-00+000+00-000-0-0000+00-00+00-000-+000+00-00+0000-00+000+000+" +
  "-000-00+00-000-00+000+-0000+0+00-00+000+00-000-+000+00-0000+00-000-+000+00-00+0000-00+00-000-0-" +
  "00+00-00+000+000+000+0+00-00+00-00+000+00-000-00+00-000-00+00-000-+000+00-00+0000-00+00-000-0-0" +
  "0+00-00+000+000+000+0+0", 952,3492,3158,952)
