// Burnside-Shift/CheckSOS.mjs
// Exact verification of a proposed group-ring certificate for the gap.
// With no arguments this replays the baseline L + 16/3 = (3D-4)^2/3.
import assert from 'node:assert/strict'
import fs from 'node:fs'
const inv=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
function reduce(w){
  const stack=[]
  for(const z of w)if(stack.at(-1)===inv(z))stack.pop();else stack.push(z)
  return stack.join('')
}
const comm=(a,b)=>reduce(inv(a)+inv(b)+a+b)
const p=comm('y','x'),q=comm(p,'x')
const mark=[ 'y',comm(p,'y'), ...[2,3,4].map(i=>reduce('X'.repeat(i)+q+'x'.repeat(i))) ]
const expand=w=>{
  assert.equal(typeof w,'string')
  assert(/^[abcdeABCDE]*$/.test(w))
  return reduce([...w].map(c=>{const z=mark['abcde'.indexOf(c.toLowerCase())];return c>='a'?z:inv(z)}).join(''))
}
const lap=[['','8'],...['c','d'].flatMap(c=>[c,c+c,inv(c),inv(c+c)].map(w=>[w,'-1']))]
const baseline={denom:'3',shift:'16',factors:[['1',lap.map(([w,s])=>[w,w?'-3':'20'])]],equalities:[]}
const cert=process.argv[2]?JSON.parse(fs.readFileSync(process.argv[2])):baseline
function integer(z){assert.equal(typeof z,'string');assert(/^-?[0-9]+$/.test(z));return BigInt(z)}
const den=integer(cert.denom),lambda=integer(cert.shift)
assert(den>0n)
const parent=new Map()
function root(s){
  let t=s
  while(parent.has(t))t=parent.get(t)
  if(s!==t)parent.set(s,t)
  return t
}
for(const [w,z,words] of cert.equalities){
  const g=expand(w),h=expand(z)
  assert(Array.isArray(words))
  for(const u of words)assert(typeof u==='string'&&/^[xyXY]*$/.test(u))
  assert.equal(reduce(g+inv(h)),reduce(words.map(u=>u.repeat(5)).join('')))
  if(root(g)!==root(h))parent.set(root(g),root(h))
}
const res=new Map()
function add(w,k){const s=root(expand(w));res.set(s,(res.get(s)??0n)+k)}
function square(k,terms){
  for(const [w,a] of terms)for(const [z,b] of terms)add(inv(w)+z,k*integer(a)*integer(b))
}
add('',lambda)
square(3n*den,lap)
for(const [w,a] of lap)add(w,-8n*den*integer(a))
for(const [a,terms] of cert.factors){
  const weight=integer(a);assert(weight>=0n)
  square(-weight,terms)
}
let mass=0n
for(const x of res.values())mass+=x<0n?-x:x
const sufficient=100000n*(lambda+mass)<=492473n*den
console.log({den,lambda,mass,sufficient})
if(!process.argv[2]){assert.equal(mass,0n);assert(!sufficient)}
