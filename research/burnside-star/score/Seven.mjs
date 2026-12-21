// codex-2f29, task #209. Central power coordinates for the cyclic tests.
import assert from 'node:assert/strict'
import {coords} from '../../burnside-joint/code/Central.mjs'
const fifth=w=>Array.from(coords([...w].map(c=>({a:'x',b:'y',A:'X',B:'Y'})[c]).join('').repeat(5)),Number)
const N=33
const pivots=new Map()
function row(v){
  v=v.slice()
  for(let i=0;i<N;i++)if(v[i]){
    const p=pivots.get(i)
    if(!p){
      const f=[0,1,3,2,4][v[i]]
      pivots.set(i,v.map(x=>x*f%5))
      return true
    }
    const f=5-v[i]
    for(let j=i;j<N;j++)v[j]=(v[j]+f*p[j])%5
  }
  return false
}
assert(row(fifth('a'))&&row(fifth('b')))
// Generate all alternating cyclic syllable lists up to cost seven
// and reject proper powers, rotated copies and inverse copies.
const types=Array.from({length:8},()=>[])
const flip=c=>({a:'A',A:'a',b:'B',B:'b'})[c]
function visit(l=[],s=''){
  if(l.length&&l.length%2===0){
    let keep=true
    for(const a of [l,l.slice().reverse().map(w=>[...w].map(flip).join(''))]){
      for(let j=0;j<a.length;j++){
        const rotated=[...a.slice(j),...a.slice(0,j)].join('')
        if(rotated<s||(a===l&&j&&rotated===s))keep=false
      }
    }
    if(keep)types[s.length].push(s)
  }
  for(const a of l.length%2?['B','b','BB','bb']:['A','a','AA','aa'])
    if(a.length+s.length<=7)visit([...l,a],s+a)
}
visit()
for(let i=2;i<=6;i++){
  for(const w of types[i])row(fifth(w))
  assert.deepEqual([types[i].length,N-pivots.size],[[2,29],[4,25],[5,20],[16,10],[32,1]][i-2])
  console.log(i,types[i].length,N-pivots.size)
}
assert.equal(pivots.size,32)
const select=[]
for(const w of types[7].sort()){
  const copy=new Map(pivots)
  if(row(fifth(w))&&pivots.size===N)select.push(w)
  for(const x of pivots.keys())if(!copy.has(x))pivots.delete(x)
}
assert.equal(types[7].length,80)
assert.equal(select.length,40)
console.log(types[7].length,select.length,select.join(' '))
export {pivots,types,select}
