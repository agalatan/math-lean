// research/burnside-factors/CutRise.mjs
// codex-2127 · #607
import assert from 'node:assert/strict'

const inverse=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(w){
  const r=[]
  for(const x of w)if(r.at(-1)===inverse(x))r.pop()
  else r.push(x)
  return r.join('')
}
function move(w,i,root,expected,minChange=-2){
  const h=w.slice(0,i)
  const t=reduce(h+inverse(root.repeat(5))+inverse(h)+w)
  assert.equal(t,expected)
  assert(minChange<=t.length-w.length && t.length-w.length<=2)
  return t
}
let T='a',Y='b'
for(let j=0;j<9;j++) [T,Y]=[T+Y,Y+T]
for(const pair of ['aa','ab','ba','bb'])assert(T.slice(0,8).includes(pair))

// Start at every letter of either spelling of every syllable.
// Once a partial match fails, no choice farther on can restore it.
function matches(word){
  const runs=word.match(/(.)\1*/g)
  assert(runs.every(d=>d.length<=2))
  const options=runs.map(d=>d.length===2?[d,inverse(d[0]).repeat(3)]:[d])
  const hits=new Set()
  for(let q=2;q<=13;q++){
    const m=Math.floor(5*q/2)
    function extend(j,s){
      for(let k=q;k<Math.min(s.length,m);k++)if(s[k]!==s[k-q])return
      if(s.length>=m){hits.add(s.slice(0,m));return}
      if(j<options.length)for(const d of options[j])extend(j+1,s+d)
    }
    for(const [j,row] of options.entries())for(const d of row)
      for(let start=0;start<d.length;start++)extend(j+1,d.slice(start))
  }
  return [...hits].sort()
}
assert.deepEqual(matches(T),[])
for(const i of [5,7,9]){
  const h=T.slice(0,i),x=T[i],f=T.slice(i+2,i+2+48),l=T.slice(0,64)+h
  assert.equal(x,T[i+1])
  const hits=new Set()
  for(const [F,E] of [[f,l],[inverse(l),inverse(f)]])
    for(const v of [E+x+inverse(E),inverse(F)+x+F,inverse(F)+x+x+F])
      for(const hit of matches(v))hits.add(hit)
  assert.deepEqual([...hits].sort(),i===7?['aabaaba','abaabaa']:[])
  console.log('short matches',i,[...hits].sort())
}

const U='abab',V='baba',D='BABAB'
assert.equal(T.slice(9,19),'a'+U+V+'a')
assert.equal(Y.slice(9,19),'b'+V+U+'b')
let t=move(U+V,0,'ab','BABABA'+V)
t=move(t,6,'ba',D+'AA'+D)
for(let j=0;j<=32;j++){
  t=move(t,5,'A'.repeat(2*j+1),D+'a'.repeat(5*j+3)+D)
  t=move(t,0,'BA',U+'a'.repeat(5*j+4)+D)
  move(t,5*j+8,'BA',U+'a'.repeat(5*j+5)+V)
  t=move(t,4,'a'.repeat(2*j+2),U+'A'.repeat(5*j+6)+D)
  t=move(t,0,'ab',D+'A'.repeat(5*j+7)+D)
}
console.log('insertion cycle through 165 added letters')

assert.equal(T.slice(0,9),T.slice(0,5)+'aabb')
for(const k of [7,9]){
  const X=T.slice(0,2**k),y=Y.slice(0,2**k),P=X+y+y+X+y
  for(const i of [5,9]){
    const h=P.slice(0,i),c=P.slice(i+2)+h,C=inverse(c)
    assert.equal(reduce(inverse(h)+P+h),'aa'+c)
    assert(c.endsWith(T.slice(0,64)+h))
    assert(c.startsWith(T.slice(i+2,i+2+48)))
    const s='a'+c+'a'+C,r='a'+C+'a'+c,w=s+s+'a',v=r+r+'a'
    assert.equal(s.repeat(5),w+c+v+C)
    assert.equal(r.repeat(5),v+C+w+c)
    if(i===5)continue
    for(const [z,j] of [[w,s.length-6],[v,c.length-5]]){
      const pre=z.slice(0,j),post=z.slice(j+10)
      assert.equal(z.slice(j-1,j+11),'ABABBABababb')
      const a=move(z,j+6,'ab',pre+'BABBABBABABA'+post)
      const b=move(a,j,'BAB',pre+'babbabABA'+post,-3)
      for(const u of [z,a,b])assert.equal(reduce(u+u),u+u)
      console.log('cut 9',k,z.length,a.length,b.length)
    }
  }
}
