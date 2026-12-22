// codex-8e3d, #509 and #521. ShortPartners.md. Run with Node.js 20+.
import assert from 'node:assert/strict'
import {a as g,h as h,mul,inv,first,bracket} from '../burnside-pentagon/collect.mjs'

// Free reduction modulo fifth powers of the individual marks only.
const I=w=>[...w].reverse().map(c=>c.toUpperCase()===c?c.toLowerCase():c.toUpperCase()).join('')
function red(w) {
  let s=''
  for(const c of w) {
    if(s.endsWith(I(c))) s=s.slice(0,-1)
    else if(s.endsWith(c+c)) s=s.slice(0,-2)+I(c+c)
    else s+=c
  }
  return s
}
const cj=(v,w)=>red(I(w)+v+w)
const power=(w,n)=>red((n<0?I(w):w).repeat(Math.abs(n)))
const sub=(w,a,b)=>red([...w].map(c=>({a,b,A:I(a),B:I(b)})[c]).join(''))
const evalAt=(w,a,b)=>mul(...[...w].map(c=>({a,b,A:inv(a),B:inv(b)})[c]))
function W(a,b,r,s) {
  const u=cj(power(a,r),b+b), v=cj(power(a,s),I(b+b))
  return red(u+v+I(u)+I(v))
}
for(const r of [1,-1]) for(const s of [1,-1]) {
  const w=W('a','b',r,s)
  const S=cj(power('a',r),'bb')+cj(power('a',s),'BB')
  assert.equal(cj(w,S), W('a','b',-r,-s))
  assert.equal(W('A','B',r,s), I(W('a','b',-s,-r)))
}

const c=bracket(h,g), t=bracket(bracket(c,h),bracket(c,g))
const p=bracket(t,g), q=bracket(t,h)
const through7=v=>Array.from(v.slice(1,19))
assert.deepEqual(through7(q).slice(-4),[0,0,4,2])
assert.deepEqual(through7(p).slice(-4),[1,2,0,0])
for(const r of [1,-1]) {
  const d=red(('a'+power('b',r)).repeat(2)+'AA')
  const diff=red(W('a',cj('b',d),r,-r)+I(W('a','b',-r,r)))
  const C=evalAt('Bab',g,h)
  assert.equal(first(evalAt(diff,g,C)),-1)
  const err=evalAt(diff,g,h)
  assert.equal(first(err),17)
  if(r===1) {
    assert.deepEqual(through7(err),through7(q))
    assert.deepEqual(through7(evalAt(diff,h,g)),through7(inv(p)))
  }
  // m(U,V)=(UV^-1)^2 U with h=b and y=a.
  const A=n=>power('a',n)
  const U=A(-2*r)+'bAA', V=A(2*r)+'baa'
  const f=(U+I(V)).repeat(2)+U
  assert.equal(red(A(2*r)+f),red('b'+sub(d,'a','Bab')))
  console.log('sign',r,'independent slots 15-18',through7(err).slice(-4),'marked error trivial')
}

const J='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
const k='babaBAA', E=w=>sub(w,'babb','B'), P=w=>sub(w,cj('aBB',k),cj('b',k))
assert.equal(E(J),I(J))
assert.equal(P(J),J)
assert.equal(E('ab'),'bab')
assert.equal(E('aB'),cj('aB','B'))
assert.equal(E('Ba'),cj('Ba','bb'))
function subst(word,step) {
  const tab={g:J}
  let w=step
  for(const [l,z] of ['ab','cd','ef','hi','jk']) {
    tab[l]=w
    tab[z]=E(w)
    w=P(w)
  }
  return red([...word].map(c=>c===c.toLowerCase()?tab[c]:I(tab[c.toLowerCase()])).join(''))
}
assert.equal(subst('AAgkkGCgiiiGEEgfGeegIIGccgKGaa','a'),'bAB')
assert.equal(red('bAB'+E('a')),'BB')
console.log('Literal J2, one-letter and three two-letter steps verified')

// Coset125.py with u=a, v=b. Name 0 is reserved for a missing edge.
const roots='a b aB ab aaB aab aBB abb aaBB abAB abAb abaB aabAB aabab aBaBB abbAB'.split(' ')
const names=[0,1], edge=[[],[]]
const find=i=>names[i]===i?i:(names[i]=find(names[i]))
function loop(base,w) {
  let i=find(base)
  for(const x of w) {
    const t='aAbB'.indexOf(x)
    assert(t>=0)
    if(!edge[i][t]) {
      const j=names.length
      assert(j<=2024)
      names.push(j)
      edge.push([])
      edge[i][t]=j
      edge[j][t^1]=i
    }
    i=find(edge[i][t])
  }
  const todo=[[base,i]]
  while(todo.length) {
    let [a,b]=todo.pop().map(find)
    if(a===b) continue
    if(a>b) [a,b]=[b,a]
    names[b]=a
    for(let t=0;t<4;t++) if(edge[b][t]) {
      if(edge[a][t]) todo.push([edge[a][t],edge[b][t]])
      else edge[a][t]=edge[b][t]
    }
  }
}
for(const x of 'abcdefghijk') loop(1,subst(x,'ba'))
for(let i=1;i<names.length;i++) if(find(i)===i) {
  for(const v of roots) loop(i,v.repeat(5))
}
assert.equal(names.length-1,2024)
for(let i=1;i<names.length;i++) assert.equal(find(i),1)
for(let t=0;t<4;t++) assert.equal(find(edge[1][t]),1)
console.log('ba',names.length-1,'coset names, one live name')
