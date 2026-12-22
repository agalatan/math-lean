// codex-8e3d, #406. Word identities and the HWW lower bounds.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {a,h as u,inv,mul,pow,bracket as comm,first as slot,one}
  from '../burnside-pentagon/collect.mjs'

const k=[0,1,2,3,4], mod=j=>(j%5+5)%5
const inverse=x=>[...x].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(x) {
  let r=''
  for(const c of x) {
    if(r.endsWith(inverse(c))) r=r.slice(0,-1)
    else if(c.toLowerCase()==='b' && r.endsWith(c+c)) r=r.slice(0,-2)+inverse(c+c)
    else r+=c
  }
  return r
}
function sub(x,p,q) {
  const d={a:p,b:q,A:inverse(p),B:inverse(q)}
  return reduce([...x].map(c=>d[c]).join(''))
}
const cj=(x,y)=>reduce(inverse(y)+x+y)
const src=readFileSync(new URL('./FifthCharacter.cpp',import.meta.url),'utf8')
const literal=src.match(/const string literal = "([aAbB]+)"/)[1]
const original=readFileSync(new URL('./PrimitivePrefix.cpp',import.meta.url),'utf8')
assert.equal(literal,original.match(/const string J2 = "([aAbB]+)"/)[1])
assert.equal(src.match(/const string control = "([aAbB]+)"/)[1],
  original.match(/const string J1 = "([aAbB]+)"/)[1])
const V=cj('b','a'), Z=cj(V,'a')
const words=k.map(i=>reduce(V.repeat(i)+inverse(Z)+inverse(V).repeat(i)+'b'+V+V))
const product=reduce(k.map(i=>words[2*i%5]).join(''))
assert.equal(product,cj(literal,'baa'))
const r=inverse(V+V)+'B'+inverse(V+V)
for(const i of k) {
  assert.equal(sub(words[i],'Ba','b'),words[(i+1)%5])
  const t=cj(sub(words[i],'a','B'),inverse(r))
  assert.equal(sub(t,'BBa','b'),inverse(words[mod(-i)]))
}

// Heisenberg normal form Y^y X^x Z^z, with [X,Y]=Z.
const times=([y,x,z],[j,i,h])=>[mod(y+j),mod(x+i),mod(z+h+x*j)]
for(const t of k) {
  const images=[[0,1,0],[0,1,0],[0,1,0],[1,1,0],[4,1,t]]
  assert.deepEqual(k.map(i=>images[2*i%5]).reduce(times),[0,0,mod(2+t)])
}
for(const [i,j] of [[0,1],[0,2],[1,2]]) {
  const rows=k.map(t=>[1,t,t*(t-1)/2])
  let sum=0
  for(const x of k) for(const y of k) if(x<y)
    sum+=3*(rows[x][i]*rows[y][j]-rows[y][i]*rows[x][j])
  assert.equal(mod(sum),i===1?1:0)
}

function subgroup(gens) {
  const table=[],bank=new Map()
  function add(g) {
    let i
    while((i=slot(g))>0 && bank.has(i)) g=mul(bank.get(i)[5-g[i]],g)
    if(i<0) return
    const t=pow(g,[0,1,3,2,4][g[i]])
    bank.set(i,k.map(j=>pow(t,j)))
    table.push(t)
  }
  for(const x of gens) add(x)
  for(let i=0;i<table.length;i++) for(let j=0;j<i;j++) add(comm(table[i],table[j]))
  return table
}
function derived(F,G) {
  const comms=L=>L.flatMap(x=>G.map(y=>comm(x,y)))
  let t=subgroup(comms(F))
  for(;;) {
    const next=subgroup([...t,...comms(t)])
    if(next.length===t.length) return t
    t=next
  }
}
const v=mul(inv(a),u,a),w=mul(inv(a),v,a)
const W=k.map(i=>mul(pow(v,i),inv(w),pow(v,mod(-i)),u,pow(v,2)))
const D=W.slice(1).map(x=>mul(x,inv(W[0])))
const H=subgroup(W),L=subgroup(D)
const H2=derived(H,H), H3=derived(H2,H), L2=derived(L,L)
assert.deepEqual([H.length,H2.length,H3.length,L.length,L2.length],[15,11,8,5,2])
assert.deepEqual(mul(...k.map(i=>W[2*i%5])),one)
assert.equal(subgroup([...L2,mul(...D)]).length,L2.length)
const f=D[0],g=mul(D[1],pow(f,3)),h=mul(D[2],pow(g,2),pow(f,2))
const alpha=comm(f,g),beta=comm(f,h),ch=comm(W[0],h)
assert.equal(subgroup([...H3,beta,mul(ch,inv(alpha)),comm(g,h)]).length,H3.length)
assert.equal(subgroup([...H3,alpha,comm(W[0],f),comm(W[0],g)]).length,H2.length)
console.log('Literal norm, shear, reflection, five central offsets, wedges and HWW layers checked')
export {W,D,v,subgroup,derived}
