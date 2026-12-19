// burnside-5/tools/Adjacent42.mjs
import assert from "node:assert/strict"
import { rows } from "./hww.mjs"

// Represent a=x and b=x^y on g_2 and g_2 g_3 with y=g_1.
const N=34, table=Array.from({length:N+1},()=>Array(N+1).fill([]))
for(const [[j,i],w] of rows){
  table[j][i]=w
  assert(j>i&&i<=10&&w.every(k=>k>j)) // generators past coordinate ten commute
}
assert.deepEqual(table[2][1],[3])
function append(v,i){
  v[i]=(v[i]+1)%5
  let j=i+1
  while(j<=N&&(!v[j]||!table[j][i].length)) j++
  if(j>N)return
  const t=v.slice()
  v.fill(0,j)
  for(;j<=N;j++)for(let r=0;r<t[j];r++){
    append(v,j)
    for(const z of table[j][i])append(v,z)
  }
}
// Write the current vector as P T, with T in the abelian tail.
// Cache P g_i and multiply it by T^{g_i} using addition in the tail.
const cache=[null,null,new Map(),new Map()], empty=()=>new Uint16Array(N+1)
function right(v,i){
  let key=0
  for(let j=1;j<=10;j++)key=key*5+v[j]
  let p=cache[i].get(key)
  if(!p){
    p=v.slice(); p.fill(0,11); append(p,i); cache[i].set(key,p)
  }
  const w=p.slice()
  for(let j=11;j<=N;j++)if(v[j]){
    w[j]+=v[j]
    for(const h of table[j][i])w[h]+=v[j]
  }
  for(let j=11;j<=N;j++)w[j]%=5
  return w
}

// A digit is the nonzero exponent of the next alternating syllable.
const weight=m=>1+Math.min(+m,5-m)
const cost=s=>[...s].reduce((n,m)=>n+weight(m),0)
const inv=s=>[...s].reverse().map(c=>5-c).join("")
const scale=(s,k)=>[...s].map(c=>(c*k)%5).join("")
const rotate=(s,i)=>s.slice(i)+s.slice(0,i)
function canonical(s){
  let best=s
  for(const z of [s,inv(s)])for(let k=1;k<5;k++){
    const w=scale(z,k)
    for(let i=0;i<w.length;i++){
      const p=rotate(w,i)
      if(cost(p)<cost(best)||(cost(p)===cost(best)&&p<best))best=p
    }
  }
  return best
}
const spell=s=>[...s].map((c,i)=>(i%2?(c<3?"b":"B"):(c<3?"a":"A")).repeat(weight(c)-1)).join("")

// Every cyclic word of cost <=42 splits into two segments of cost <=22.
// Read the first clockwise from a and the inverse of the second from b.
const map=new Map(), terminal=new Set(), exact=new Set()
let halves=0,hits=0
function visit(v,s,length,side){
  if(s.length){
    halves++
    const key=String.fromCharCode(...v)
    if(side===0){
      if(!map.has(key))map.set(key,[])
      map.get(key).push(s)
    }else{
      for(const u of map.get(key)??[])if((u.length+s.length)%2===0&&cost(u)+length<=42){
        hits++
        const w=u+inv(s)
        terminal.add(canonical(w))
        exact.add(spell(w))
      }
    }
  }
  if(length>=21)return
  let t=v
  for(let k=1;k<5;k++){
    t=right(t,2)
    if((s.length+side)%2)t=right(t,3)
    if(length+weight(k)<=22)visit(t,s+k,length+weight(k),side)
  }
}
visit(empty(),"",0,0)
visit(empty(),"",0,1)

// Split off one or two cyclic conjugates of powers in C5 * C5.
// For an initial segment p and a root u beginning that segment,
// left multiplication by u^{-5} gives the remaining word.
function reduce(u,z){
  const s=u+z
  const w=[]
  for(let i=0;i<s.length;i++){
    let c=+s[i]
    const g=(i+(i<u.length?1:0))%2
    if(w.length&&w.at(-1)[0]===g)c=(w.pop()[1]+c)%5
    if(c)w.push([g,c])
  }
  while(w.length%2&&w.length>1){
    const [g,k]=w.pop(), c=(k+w.shift()[1])%5
    if(c)w.push([g,c])
  }
  return w.map(a=>a[1]).join("")
}
function trivial(s,budget){
  if(!s)return true
  if(!budget)return false
  for(let i=0;i<s.length;i++){
    const p=rotate(s,i)
    for(let j=2;j<=p.length/2;j+=2){
      const t=reduce(inv(p.slice(0,j).repeat(5)),p)
      if(t.length<p.length&&trivial(t,budget-1))return true
    }
  }
  return false
}
const exceptional=[],hist={}
for(const s of terminal){
  const m=cost(s)
  hist[m]=(hist[m]??0)+1
  if(!trivial(s,2))exceptional.push(spell(s))
}
console.log({halves,hits,hist,exceptional})
assert.equal(halves,551080)
assert.equal(hits,2248)
assert.equal(terminal.size,30)
assert.deepEqual(exceptional.sort(),["abAAbbAAbaBAbaBBaaBBabAB","abABBAABBAbaBAbaabbaabAB"])

// The two exceptions come from the same criterion on two distinct pairs.
const raw="BAbbAAbbABabABaaBBaaBAba"
const reverse=s=>[...s].reverse().map(c=>String.fromCharCode(c.charCodeAt(0)^32)).join("")
const p="Ba",q="A"+p+"a"
let product=""
for(const c of "aBABAbAbabaB")for(const l of {a:p,A:reverse(p),b:q,B:reverse(q)}[c]){
  if(product.at(-1)===reverse(l))product=product.slice(0,-1)
  else product+=l
}
assert.equal(product,raw)
const invert=(s,letters)=>[...s].map(c=>letters.includes(c.toLowerCase())?
  String.fromCharCode(c.charCodeAt(0)^32):c).join("")
assert(exact.has(exceptional[0]))
assert(exact.has(exceptional[1]))
assert.equal(rotate(invert(raw,"ab"),12),exceptional[0])
assert.equal(rotate(invert(raw,"b"),23),exceptional[1])
assert.equal([...exceptional[1]].map(c=>({a:"x",A:"X",b:"Yxy",B:"YXy"})[c]).join("")
  .replaceAll("yY",""),"xYxyXYXXyXXYXXyXYxyxYXyXYxyxxYxxyxxYxyXYXy")
