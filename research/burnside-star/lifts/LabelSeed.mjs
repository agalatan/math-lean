// research/burnside-star/lifts/LabelSeed.mjs
// codex-2127. Common 35-root identity and class-three coordinates.
import assert from 'node:assert/strict'
const mod=x=>(x%5+5)%5
const inv=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join('')
const power=(w,n)=>(n<0?inv(w):w).repeat(Math.abs(n))
function reduce(w){
  let r=''
  for(const c of w)r=r.endsWith(inv(c))?r.slice(0,-1):r+c
  return r
}
const beta=(w,n)=>reduce([...w].map(c=>c==='a'?'a'+power('b',n):c==='A'?power('b',-n)+'A':c).join(''))
const ad=(w,q)=>reduce(w+q+inv(w))
const Q='abAB',W='AABaaB',q=reduce(Q+inv(W)),p='AABaaBa',g='baa'
const roots=[]
for(let i=1;i<=4;i++)for(let j=i-1;j>=0;j--){
  for(let r of [ad(p,'bA'),'AABaaaa','A']){
    for(let k=0;k<j;k++)r=ad(W,beta(r,-1))
    roots.push(ad(q.repeat(i),r))
  }
}
roots.push(q,ad(inv(g),Q),inv('Aba'),'B',inv(Q))
assert.equal(roots.length,35)
assert.equal(reduce(roots.map(w=>w.repeat(5)).join('')),'')

const mul=([x,y,z,u,v],[a,b,c,d,e])=>{
 const h=y*a-x*b
 return [x+a,y+b,z+c+3*h,u+d+3*(z*a-x*c+h*(a-x)),v+e+3*(z*b-y*c+h*(b-y))].map(mod)
}
const O=[0,0,0,0,0]
const word=w=>[...w].reduce((r,c)=>mul(r,({a:[1,0,0,0,0],A:[4,0,0,0,0],b:[0,1,0,0,0],B:[0,4,0,0,0]})[c]),O)
export { roots, inv, power, word }
