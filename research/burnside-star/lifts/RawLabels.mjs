// research/burnside-star/lifts/RawLabels.mjs
// codex-2127. Research only, external to Lean.
// codex-2127, research only. Run node RawLabels.mjs
import assert from 'node:assert/strict'
const mod=x=>(x%5+5)%5, recip=[0,1,3,2,4]
const pivots=[]
function insert(row){
  for(let j=0;j<row.length;j++)if(row[j]){
    if(!pivots[j]){pivots[j]=row.map(x=>x*recip[row[j]]%5);return true}
    const v=5-row[j]
    for(let i=j;i<row.length;i++)row[i]=(row[i]+pivots[j][i]*v)%5
  }
  return false
}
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
const H=Array(31).fill(0)
for(const w of roots){
  let x=0,y=0,z=0
  for(const c of w){
    if(c==='a'){z+=y;x++}
    if(c==='A'){z-=y;x--}
    if(c==='b')y++
    if(c==='B')y--
  }
  x=mod(x);y=mod(y)
  const s=x||y
  if(!s){H[30]=mod(H[30]+z);continue}
  const t=x?recip[x]*y%5:5,h=mod((z-3*x*y)*recip[s])
  H[5*t+h]=mod(H[5*t+h]+s)
}
assert.equal(H.join(''),'0144122010141224444434143440200')
console.log('Literal 35-root identity and 31 label totals verified.')
// Each 6-tuple means a,b,c,d,m,n. It defines a genuine substitution
// with vector matrix [[a,b],[c,d]] and central log row [m,n].
const moves=[
  [0,1,1,0,0,0],[0,1,1,0,0,1],[0,1,1,0,0,2],
  [0,1,1,0,1,0],[0,1,1,0,1,1],[0,1,1,0,2,0],
  [0,1,1,1,0,0],[0,1,1,1,0,1],[0,1,1,1,0,2],
  [0,1,2,0,0,0],[0,1,2,1,0,0]
]
for(const [a,b,c,d,m,n] of moves){
  const det=mod(a*d-b*c),out=Array(31).fill(0)
  assert(det)
  for(let t=0;t<6;t++){
    const x=t===5?b:(a+b*t)%5,y=t===5?d:(c+d*t)%5,r=t===5?n:(m+n*t)%5
    const s=x||y,T=x?recip[x]*y%5:5
    for(let j=0;j<5;j++)out[5*T+(det*j+r)*recip[s]%5]=H[t*5+j]*s%5
  }
  const m2=[],m3=[]
  for(let t=0;t<6;t++){
    const row=out.slice(5*t,5*t+5)
    assert.equal(row.reduce((x,v)=>x+v,0)%5,0)
    assert.equal(row.reduce((x,v,j)=>x+v*j,0)%5,0)
    m2.push(row.reduce((x,v,j)=>x+v*j**2,0)%5)
    m3.push(row.reduce((x,v,j)=>x+v*j**3,0)%5)
  }
  for(let t=0;t<5;t++){
    assert.equal(m2[t],mod(m2[0]+t*m2[5]))
    assert.equal(m3[t],mod(m3[0]+t*(m3[1]-m3[0]-m3[5])+t*t*m3[5]))
  }
  assert(insert(out))
}
console.log('Independent substitutions:',moves.length)
pivots.length=0
// These word samples span a superset of every fixed-label difference.
let tails=[['aaaaa',4],['bbbbb',4]]
let level=['BAba']
for(let i=3;i<=6;i++){
  level=level.flatMap(w=>['a','b'].map(c=>inv(w)+inv(c)+w+c))
  for(let w of level)tails.push([w,i-1])
}
let samples=[]
function grid(prefix,i,budget){
  samples.push(prefix)
  for(let j=i;j<tails.length;j++){
    const [w,c]=tails[j]
    if(c<=budget)grid(prefix+w,j,budget-c)
  }
}
grid('',0,5)
assert.equal(samples.length,44)
// A monomial index is a leading 1 followed by bits 0 for X and 1 for Y.
// This arbitrary coordinate projection suffices for a lower bound.
function least(w){for(let i=1;i<w.length;i++)if(w.slice(i)<=w)return false;return true}
const cols=[]
for(let i=32;i<2048;i++){
  const w=i.toString(2).slice(1)
  if(least(w)||w==='00000'||w==='11111'||w==='0101010101')cols.push(i)
}
assert.equal(cols.length,221)
function magnus(w){
  const u=new Uint8Array(128);u[1]=1
  for(const c of w){
    const k=c.toLowerCase()==='a'?0:1
    if(c==='a'||c==='b')for(let j=63;j>0;j--)u[2*j+k]=(u[2*j+k]+u[j])%5
    else for(let j=1;j<=63;j++)u[2*j+k]=(5+u[2*j+k]-u[j])%5
  }
  u[1]=0;return u
}
function fifth(w){
  const u=magnus(w)
  let v=u
  for(let h=2;h<=5;h++){
    // The h-fold product can be discarded above degree h+5.
    const a=new Uint16Array(1<<(h+6))
    for(let i=2;i<v.length;i++)if(v[i]){
      const m=1<<(h+6-(31-Math.clz32(i)))
      for(let j=2;j<m;j++)if(u[j])a[((i-1)<<(31-Math.clz32(j)))+j]+=v[i]*u[j]
    }
    v=a.map(x=>x%5)
  }
  return v
}
const dirs=['a','ab','abb','abbb','abbbb','b']
const rows=dirs.map(fifth)
let rank=0
for(const x of rows)for(const y of rows){
  const r=cols.map(j=>j<1024?0:x[j>>5]*y[32+j%32]%5)
  rank+=insert(r)
}
assert.equal(rank,17)
const top=[]
for(let t=0;t<6;t++)for(let h=0;h<5;h++){
  const w=dirs[t]+power('BAba',t===5?h:(h+3*t)%5)
  const u=fifth(w)
  top.push(cols.map(i=>u[i]))
  for(const suffix of samples.slice(1)){
    const v=fifth(w+suffix)
    rank+=insert(cols.map(i=>(5+v[i]-u[i])%5))
  }
}
const fifthG=fifth('BAba')
top.push(cols.map(i=>fifthG[i]))
assert.equal(rank,181)
const choice=cols.map((_,j)=>mod(top.reduce((s,p,i)=>s+(i===30?1:(i%5)**3)*p[j],0)))
assert(!insert(choice))
for(const row of top)rank+=insert(row)
assert.equal(rank,200)
console.log('Product, tail, total ranks 17, 181, 200. Canonical row passed.')
