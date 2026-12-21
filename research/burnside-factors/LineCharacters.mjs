// codex-8e3d, #414. Run with Node.js. See LineCharacters.md.
import assert from 'node:assert/strict'
import {letters,zero,bracket,plus,piv,close,reduce,first,reset,ranks,five,inv,bpow,line,sub,comm,value}
  from './ShiftTensors.mjs'
import {mul,inv as inverse,bracket as pair,pow,one} from '../burnside-pentagon/collect.mjs'
import {v,W,D} from './FifthCharacter.mjs'

const w='Cabb', r='bCBc'
const diff=(x,y)=>x+y+inv(x)+inv(y)
const iter=(n,f,x)=>n===0?x:iter(n-1,f,f(x))
const mark=(i,j)=>iter(i,y=>diff(w,y),iter(j,y=>diff('b',y),r))
const tags=five.flatMap(i=>five.map(j=>10*i+j))
const wt=t=>2+Math.floor(t/10)+t%10
const m=t=>mark(Math.floor(t/10),t%10)
const high=tags.filter(t=>wt(t)>=5&&wt(t)<=7)
const tensor=Object.fromEntries(tags.filter(t=>wt(t)<=7).map(t=>[t,value(m(t))]))
const S=value(five.map(i=>bpow(2*i)+'C'+bpow(-2*i)+'abb').join(''))
const comms=[], triples=[]
for(const i of tags)for(const j of tags)if(i<j&&wt(i)+wt(j)<=7) {
  const b=comm(m(i),m(j))
  comms.push([i,j,value(b)])
  for(const k of tags)if(wt(i)+wt(j)+wt(k)<=7) triples.push(value(comm(b,m(k))))
}

// The weight-six relation also holds on the marked largest finite image.
const correction=[[0,2,2],[0,11,1],[0,20,2],[1,10,3]]
const extra=m(22)+correction.map(([i,j,k])=>comm(m(i),m(j)).repeat(k)).join('')
const step=(x,y)=>mul(x,y,inverse(x),inverse(y))
const a=t=>iter(Math.floor(t/10),y=>step(W[0],y),iter(t%10,y=>step(v,y),D[0]))
assert.deepEqual(mul(a(22),...correction.map(([i,j,k])=>pow(pair(a(i),a(j)),k))),one)
assert.deepEqual(pair(a(1),a(11)),one)

// The seventh layer is multilinear. Each plane is spanned by a displayed pair.
const planes=[]
for(const s of five)for(const t of five)planes.push(['a'+'c'.repeat(s),'b'+'c'.repeat(t)])
for(const t of five)planes.push(['a'+'b'.repeat(t),'c'])
planes.push(['b','c'])
const raw=planes.map(words=>{
  const L=words.map(x=>[...x].reduce((z,c)=>plus(z,1,letters['abc'.indexOf(c)]),zero()))
  let list=[bracket(...L)]
  for(let i=2;i<7;i++)list=list.flatMap(w=>L.map(z=>bracket(w,z)))
  reset()
  const b=list.filter(w=>close(w))
  assert.equal(b.length,4)
  return b
})
function impose(ids){for(const i of ids)for(const y of raw[i])close(y)}
const marked=[0,25,30], all=planes.map((_,i)=>i)
const others=all.filter(i=>!marked.includes(i))
const rows=['aCBAcACabcABcbaBCabcAC','AcaCabcAcACaCabcAcaCCBBA']
function start(mask){
  reset()
  const words=[line(0),line(1),line(2),...rows.filter((_,i)=>mask>>i&1)]
  for(const q of five.slice(1))for(const j of five)for(const swap of [false,true]){
    const x='a'.repeat(q),z=bpow(j)+'c'.repeat(q)+bpow(-j)
    for(const word of words)close(value(sub(word,{a:swap?z:x,b:bpow(q),c:swap?x:z})))
  }
  impose(marked)
  // Independence of the six low marks in their leading degrees.
  const low=[]
  for(const t of [0,1,10,2,11,20]){
    const y=reduce(tensor[t])
    for(const [j,z] of low)if(y[j]){
      const c=5-y[j]
      for(let i=j;i<121;i++)y[i]=(y[i]+c*z[i])%5
    }
    const j=y.findIndex(Boolean)
    assert(j>0 && j<(3**(wt(t)+1)-1)/2)
    low.push([j,y.map(b=>b*[0,1,3,2,4][y[j]]%5)])
  }
}
function derived(){
  for(const b of triples)close(b,false)
  for(const [,,b] of comms)close(b,false)
}
function otherMarks(){for(const t of high)if(t!==12)close(tensor[t],false)}
start(3)
assert.equal(first(S),-1)
start(0)
impose(all)
derived()
otherMarks()
assert.equal(first(plus(S,3,tensor[12])),-1)
assert.notEqual(first(S),-1)
console.log('Both rows kill S. With all pair restrictions alone B3 detects S.')

// Obtain exact coordinates on the span of all remaining planes. Record
// only new pivot columns after reducing modulo the old space.
function coordinates(k,mode) {
  start(k)
  if(mode===1)for(const y of triples)close(y,false)
  if(mode>=2)derived()
  if(mode===3) {
    otherMarks()
    assert.equal(first(plus(S,3,tensor[12])),-1)
  }
  const target=reduce(S)
  const rows=others.map(i=>raw[i].map(reduce))
  const old=piv.slice()
  for(const z of rows.flat())close(z,false)
  assert.equal(first(S),-1)
  const indices=[]
  piv.forEach((v,i)=>{if(v&&!old[i])indices.push(i)})
  assert.equal(indices.length,mode<2?34:29)
  const project=x=>Uint8Array.from(indices,i=>x[i])
  return [project(target),rows.map(L=>L.map(project))]
}
function supports(k,mode) {
  const [target,rows]=coordinates(k,mode)
  const stack=[],base=[]
  function dependent(x,append){
    const y=x.slice()
    for(let i=0;i<y.length;i++)if(y[i]){
      const v=base[i]
      if(!v){
        if(append){
          stack.push(i)
          const b=[0,1,3,2,4][y[i]]
          base[i]=y.map(a=>a*b%5)
        }
        return false
      }
      const c=5-y[i]
      for(let j=i;j<y.length;j++)y[j]=(y[j]+v[j]*c)%5
    }
    return true
  }
  const hits=[], counts=Array(7).fill(0)
  function visit(start,path){
    counts[path.length]++
    if(dependent(target,false)){
      assert.equal(path.length,6)
      hits.push(path)
    }
    if(path.length===6)return
    for(let i=start;i<rows.length;i++){
      const len=stack.length
      for(const row of rows[i])dependent(row,true)
      visit(i+1,[...path,others[i]])
      while(stack.length>len)delete base[stack.pop()]
    }
  }
  visit(0,[])
  assert.deepEqual(counts,[1,28,378,3276,20475,98280,376740])
  return hits
}
const masks=[[1,2,6,17,20,24],[1,2,16,21,23,29]]
for(const k of [1,2]){
  const word=supports(k,0), abelian=supports(k,2)
  coordinates(k,1)
  coordinates(k,3)
  assert.deepEqual([word.length,abelian.length],k===1?[30,135]:[5,104])
  assert(abelian.some(x=>x.join()===masks[k-1].join()))
  assert(!word.some(x=>x.join()===masks[k-1].join()))
  console.log(rows[k-1].length,'six-plane supports, word and abelian',word.length,abelian.length)
}

// Products are collected as X^a Y^b U^c V^d Z^e, with [X,U]=[Y,V]=Z.
const mod=n=>(n%5+5)%5
const times=([a,b,c,d,e],[x,y,z,t,h])=>[a+x,b+y,c+z,d+t,e+h-c*x-d*y].map(mod)
const wedge=([a,b,c,d],[x,y,z,t])=>mod(a*z+b*t-c*x-d*y)
function image(t,offset){
  const vector=({1:[1,0,0,0],10:[0,1,0,0],2:[0,0,0,1],
    11:[0,0,1,4],20:[0,0,4,0]})[t]??[0,0,0,0]
  return [...vector,({13:1,30:offset,31:4,32:4})[t]??0]
}
for(const t of five){
  const product=xs=>xs.reduce(times,[0,0,0,0,0])
  // Reconstruct P^i T^j r, first expanding the v translations, then P.
  const expand=(n,f)=>n?times(expand(n-1,j=>f(j+1)),expand(n-1,f)):f(0)
  const g=(i,j)=>expand(j,b=>expand(i,a=>image(10*a+b,t)))
  const out=product(five.map(i=>product(five.slice(0,2*i%5).reverse().map(j=>g(i,j)))))
  assert.deepEqual(out,[0,0,0,0,mod(3*t+1)])
}
for(const k of [1,2]){
  start(k)
  impose(masks[k-1])
  for(const i of five)for(const e of [1,-1]){
    close(value(sub(extra,{a:e===1?'a':'A',b:e===1?'b':'B',
      c:bpow(i)+(e===1?'c':'C')+bpow(-i)})))
  }
  for(const x of triples)close(x)
  assert.deepEqual(ranks(),[1,29,72,306])
  assert.notEqual(first(S),-1)
  // Check that all high marks and all brackets respect the central coordinate.
  const t=3-k
  const z=value(comm(m(1),m(11)))
  const constraints=comms.map(([i,j,y])=>[y,wedge(image(i,t),image(j,t))])
  for(const i of high)constraints.push([tensor[i],image(i,t)[4]])
  constraints.push([S,mod(3*t+1)])
  const initial=piv.filter(Boolean)
  for(const [x,c] of constraints)close(plus(x,5-c,z),false)
  assert.notEqual(first(z),-1)
  reset()
  for(const y of initial)close(y,false)
  const size=()=>piv.filter(Boolean).length
  derived()
  assert.equal(size()-initial.length,9)
  assert.equal(first(S),-1)
  assert.equal(high.filter(i=>close(tensor[i],false)).length,2)
  console.log('Rank eight, derived rank nine, S in derived, lift offset',t,'value',mod(3*t+1))
}
