// codex-2f29. Lexicographic elimination in the associated graded group ring.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
const bytes = readFileSync(new URL('../burnside-pentagon/hww.json', import.meta.url))
assert.equal(createHash('sha256').update(bytes).digest('hex'),
  '10648ff923fe8d017e90ab99468d390318b0231e40f72b43785e2760d1befd3d')
const rel = JSON.parse(bytes)
const weight = [0,1,1]
for(let k=3;k<=34;k++){
  const parents=rel.filter(([,v])=>v.length===1 && v[0]===k)
  assert.equal(parents.length,1)
  const [[j,i]]=parents[0]
  assert(j<k && i<j)
  weight.push(weight[i]+weight[j])
}
const top = Math.max(...weight)
for(const [[j,i],v] of rel)for(const k of v)assert(weight[k]>=weight[i]+weight[j])
const zero=()=>Array(35).fill(0)
const basis=(i)=>{const v=zero(); v[i]=1; return v}
function bracket(x,y,n){
  const v=zero()
  for(const [[j,i],t] of rel){
    const c=(x[j]*y[i]-x[i]*y[j]+25)%5
    if(!c)continue
    for(const k of t)if(weight[k]===n)v[k]=(v[k]+c)%5
  }
  return v
}
const lyndon = w => [...w].every((_,i)=>!i || w<w.slice(i))
const memo=new Map([['a',basis(1)],['b',basis(2)]])
function evalWord(w){
  if(memo.has(w))return memo.get(w)
  for(let i=1;i<w.length;i++)if(lyndon(w.slice(i))){
    const u=w.slice(0,i), v=w.slice(i)
    assert(lyndon(u)&&u<v&&u+v<v+u)
    const result=bracket(evalWord(u),evalWord(v),w.length)
    memo.set(w,result)
    return result
  }
  assert.fail('Lyndon split')
}
const selected=[]
for(let n=1;n<=top;n++){
  const rows=new Map()
  for(let j=2**n-1;j>=0;j--){
    const w=j.toString(2).padStart(n,'0').replaceAll('0','a').replaceAll('1','b')
    if(!lyndon(w))continue
    let x=evalWord(w)
    for(const [p,y] of rows){
      const k=x[p]
      if(k)x=x.map((a,i)=>(a+25-k*y[i])%5)
    }
    const p=x.findIndex(t=>t!==0)
    if(p===-1)continue
    assert.equal(weight[p],n)
    const c=[0,1,3,2,4][x[p]]
    rows.set(p,x.map(t=>t*c%5))
    selected.push(w)
  }
  assert.equal(rows.size,weight.filter(t=>t===n).length)
}
selected.sort().reverse()
const large=selected.map(w=>w.repeat(4)).join('')
const runs=w=>w.replace(/a+/g,'a').replace(/b+/g,'b').length
assert.equal(selected.length,34)
console.log(selected.join(' '))
const diameter = runs(large)
const words = readFileSync(new URL('./Adian/Law/Basis.check',import.meta.url),'utf8')
  .trim().split('\n').filter(l=>l.startsWith('basis ')).map(l=>l.split(' ')[2].toLowerCase())
assert.deepEqual(words.slice(0,2),['x','y'])
const mixed = words.slice(2)
assert.equal(mixed.length,31)
assert(mixed.every(w=>w[0]!==w.at(-1)))
const length = Math.max(...mixed.map(w=>runs(w.replaceAll('x','a').replaceAll('y','b'))))
assert.equal(length,6)
assert.equal(diameter,658)
console.log('weight',large.length,'syllables',diameter,'mod-five cutoff',2*diameter+length-1)
const loop = 2*diameter+1
assert.equal(loop+2*44,1405)
assert.equal(3*loop,3951)
console.log('index five, H moves',loop+2*44,'arbitrary',3*loop)
