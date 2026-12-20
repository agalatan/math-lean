// research/burnside-star/lifts/Witnesses.mjs
// codex-2127. Node.js >=20. Paper inputs and scope in Witnesses.md.
import assert from 'node:assert/strict'
import {v,zero,ad,inv,mul,product,power,closure,bracket} from '../code/Hww.mjs'

const range=n=>Array.from({length:n},(_,i)=>i)
const mod=x=>(x%5+5)%5
const mark=i=>v[mod(i)]
const lead=x=>x.findIndex(Boolean)
const comm=(X,Y)=>closure(X.flatMap(x=>Y.map(y=>bracket(x,y))))
const G=closure(v)
assert.equal(G.length,12)
const mid=(x,y,z)=>product([x,z,power(y,-2)])
const m=i=>mid(mark(2*i),mark(2*i+2),mark(2*i+4))
const N=closure([m(0),m(1)],v)
assert.equal(N.length,8)
console.log('Finite star and normal closure of the two words, log orders',G.length,N.length)

// Realize the larger two-generator model inside G on a different marking.
const y=v[0], c=m(0), z=mul(y,c)
const model=[mul(power(y,2),inv(z)),y,z,mul(inv(y),power(z,2)),mul(power(y,-2),power(z,-2))]
assert.deepEqual(bracket(c,ad(y,c)),zero())
assert.equal(closure([y,c]).length,5)
assert.equal(lead(product(model)),28)
for(const j of [2,3])assert.deepEqual(product(range(5).map(i=>model[i*j%5])),zero())
for(const i of range(5))assert.deepEqual(mid(model[i],model[(i+1)%5],model[(i+2)%5]),zero())

// Module from Character27. Coordinates 1,s,t,s^2,st,t^2,u,w,e on r.
const O=Array(9).fill(0)
const unit=i=>O.map((_,j)=>+(j===i))
const plus=(x,y,n=1)=>x.map((a,i)=>mod(a+n*y[i]))
const s=([a,b,c,d,e,f,g,h])=>[0,a,0,b,c,0,mod(d-f),e,mod(h-f)]
const t=([a,b,c,d,e,f,g])=>[0,0,a,0,b,c,mod(-e),mod(d-f),mod(g-e+f)]
const act=(f,i,x)=>{
  for(let n=0;n<mod(i);n++)x=plus(x,f(x))
  return x
}
const r=[O]
for(const i of range(5))r.push(plus(r[i],act(t,i,unit(0))))
assert.deepEqual(r[5],O)
for(const i of range(9)){
  const x=unit(i)
  assert.deepEqual(t(s(x)),s(t(x)))
  for(const f of [s,t])assert.deepEqual(f(f(f(f(x)))),O)
}
const moves=r.slice(0,5).map(x=>[1,x]).concat(r.slice(0,5).map(x=>[4,plus(O,act(s,-1,x),-1)]))
const step=([i,x],j)=>[mod(i+moves[j][0]),plus(x,act(s,i,moves[j][1]))]
const qval=ids=>ids.reduce(step,[0,O])
for(const j of [1,4])assert.deepEqual(qval(range(5).map(i=>i*j%5)),[0,O])
assert.deepEqual(qval([0,2,4,1,3]),[0,[0,0,0,0,0,0,1,3,4]])
assert.deepEqual(qval([0,3,1,4,2]),[0,[0,0,0,0,0,0,4,3,0]])

const W='aacBabcabaBCC'
const positions=(w,i,d)=>[...w].map(l=>mod(i+d*'abc'.indexOf(l.toLowerCase()))+(l<'a'?5:0))
const letters=v.concat(v.map(inv))
const testTriple=(i,d)=>{
  const ids=positions(W,i,d)
  assert.deepEqual(product(ids.map(j=>letters[j])),zero())
  assert.deepEqual(qval(ids),[0,[0,0,0,0,0,0,-d,2*d*d,d*(d+3-i)].map(mod)])
}
for(const i of range(5))for(const d of [1,2,3,4]){
  const X=mark(i),Y=mark(i+d)
  const pal=bracket(product([X,Y,X]),product([inv(Y),X,inv(Y)]))
  assert.deepEqual(pal,zero())
  assert.deepEqual(bracket(bracket(bracket(Y,X),X),Y),zero())
  const U=model[i],V=model[mod(i+d)]
  assert(lead(bracket(product([U,V,U]),product([inv(V),U,inv(V)])))>0)
  assert(lead(bracket(bracket(bracket(V,U),U),V))>0)
  testTriple(i,d)
}
for(const d of [1,2]){
  const pair=[v[0],v[d]]
  let g=closure(pair)
  const sizes=[g.length]
  for(let i=1;i<=4;i++){
    g=closure(g.flatMap(x=>pair.map(y=>bracket(x,y))),pair)
    sizes.push(g.length)
  }
  assert.deepEqual(sizes,[6,4,3,1,0])
  const triple=pair.concat([v[d*2]])
  const A=closure(triple.slice(1).map(z=>mul(z,inv(v[0]))),triple)
  assert.deepEqual([closure(triple).length,A.length,comm(A,A).length],[11,10,5])
}
console.log('Verified the two pair witnesses, 20 triple orientations and finite subgroup orders.')

// Collect in G with the distinct HWW pivots as a positive pc basis.
function coords(x){
  const w=[]
  for(const [i,p] of G.entries()){
    const k=lead(p),start=w.length
    while(x[k]){
      w.push(i)
      assert(w.length-start<5)
      x=mul(inv(p),x)
    }
  }
  assert.deepEqual(x,zero())
  return w
}
const table=G.map((x,i)=>G.map((y,j)=>{
  if(j<=i)return []
  const w=coords(bracket(y,x))
  assert(w.every(k=>k>j))
  return w
}))
const words=letters.map(coords)
function extend(g,id){
  const e=g.slice()
  function push(i){
    e[i]=(e[i]+1)%5
    let j=i+1
    while(j<e.length&&(!e[j]||!table[i][j].length))j++
    if(j===e.length)return
    const old=e.slice(j)
    e.fill(0,j)
    for(let k=j;k<e.length;k++)for(let n=0;n<old[k-j];n++){
      push(k)
      for(const p of table[i][k])push(p)
    }
  }
  for(const h of words[id])push(h)
  return e
}
const key=e=>e.reduce((a,b)=>a*5+b,0)
function ball(ids,expected){
  const alphabet=ids.concat(ids.map(i=>i+5))
  const one={g:new Uint8Array(G.length),q:[0,O],len:0}
  const seen=new Map([[0,one]])
  let front=[one],conflicts=0
  for(let len=1;len<=6;len++){
    const next=[]
    for(const cur of front)for(const id of alphabet){
      const g=extend(cur.g,id),k=key(g),q=step(cur.q,id),prev=seen.get(k)
      if(!prev){
        const entry={g,q,len}
        seen.set(k,entry)
        next.push(entry)
      }else{
        assert.equal(q[0],prev.q[0])
        const diff=plus(q[1],prev.q[1],-1)
        if(diff.slice(0,8).some(Boolean)){
          assert.equal(len+prev.len,12)
          assert.deepEqual(diff.slice(0,6),O.slice(0,6))
          assert.equal(diff[7],0)
          conflicts++
        }
      }
    }
    assert.equal(next.length,expected[len])
    front=next
  }
  assert.equal(conflicts,ids.length===2?12:36)
  console.log('Marks',ids.join(''), 'spheres',expected.join(','),'discrepancies',conflicts)
}
for(const d of [1,2]){
  ball([0,d],[1,4,12,32,88,236,620])
  ball([0,d,2*d],[1,6,30,144,696,3348,16036])
}
