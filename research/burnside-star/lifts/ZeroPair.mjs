// research/burnside-star/lifts/ZeroPair.mjs
// codex-2127. Research only, external to Lean.
// Run with Node.js 20+. All computations here are external to Lean.
import assert from 'node:assert/strict'
const k=n=>(n%5+5)%5
const flip=x=>({a:'A',A:'a',b:'B',B:'b'})[x]
const inv=w=>[...w].reverse().map(flip).join('')
const power=(w,n)=>(n<0?inv(w):w).repeat(Math.abs(n))
function reduce(w,cyclic=false,order=false){
  const s=[]
  for(const x of w) {
    if(s.at(-1)===flip(x))s.pop()
    else if(order && x.toLowerCase()==='b' && x===s.at(-1) && x===s.at(-2)){
      s.pop();s.pop();s.push(flip(x),flip(x))
    }else s.push(x)
  }
  while(cyclic&&s.length&&s[0]===flip(s.at(-1))){s.shift();s.pop()}
  return s.join('')
}
const red=w=>reduce(w,false,true) // normal form in Z * C5
const q='abAB',g='BAba'
function data(w){
  let x=0,y=0,z=0,u=0,v=0
  for(const s of w){
    if(s.toLowerCase()==='b'){
      const t=s==='b'?1:-1
      v+=t*z; y+=t
      continue
    }
    const t=s=='a'?1:-1
    u+=z*t+(t===1?0:y)
    v+=y*(y-1)/2*t
    z+=y*t;x+=t;
  }
  return [x,y,z,u,v].map(r=>(r%5+5)%5)
}
const comm=(x,y)=>inv(y+x)+x+y
assert.deepEqual(data('ba'),[1,1,1,0,0])
// Independent BCH conversion. Check right multiplication by each of a,A,b,B
// from every a^x b^y g^z [g,a]^u [g,b]^v normal form.
import { word as logCoordinates } from './LabelSeed.mjs'
function toLog([x,y,z,u,v]){
  return [x,y,z-3*x*y,u+3*z*(1-x)+3*x*x*y,v+3*z*(1-y)-3*x*y*y].map(k)
}
for(let n=0;n<3125;n++){
  const indices=[0,1,2,3,4].map(i=>Math.floor(n/5**i)%5)
  const representative=['a','b',g,comm(g,'a'),comm(g,'b')].map((w,i)=>w.repeat(indices[i])).join('')
  assert.deepEqual(data(representative),indices)
  for(const letter of 'aAbB'){
    const w=representative+letter
    assert.deepEqual(toLog(data(w)),logCoordinates(w))
  }
}
console.log('All 12500 signed Hall-coordinate transitions agree with BCH.')
assert.deepEqual([g,comm(g,'a'),comm(g,'b')].map(data),
  [[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]])
assert.deepEqual(data(q).slice(0,3),[0,0,4])
const shear=(w,i)=>w.replace(/[aA]/g,c=>c==='a'?'a'+power('b',i):power('b',-i)+'A')
const mul=([x,i],[y,j])=>[red(x+shear(y,-i)),k(i+j)]
const opp=([x,i])=>[red(shear(inv(x),i)),k(-i)]
const times=(...l)=>l.reduce(mul,['',0])
const elt=x=>[red(x),0]
const pow=(g,n)=>times(...Array(Math.abs(n)).fill(n<0?opp(g):g))
const act=(g,h)=>times(opp(h),g,h)
const sig=['',1],b=elt('b'),a=elt('a')
const u=i=>act(sig,pow(a,i))
const f=(i,d)=>times(u(i-d),opp(u(i)),u(i+d))
const r=f(0,1),c=f(2,-1)
assert.deepEqual(r,[q,1])
assert.deepEqual(c,['AABaaB',1])
assert.deepEqual(act(f(0,1),opp(u(1))),f(0,-1))
assert.deepEqual(mul(c,opp(u(2))),act(elt(q),elt('baa')))
const weight=([w,d])=>[d,data(w)[1]]
assert.deepEqual(weight(mul(r,opp(c))),[0,2])
const [word,degree]=times(c,r,opp(c),opp(r))
assert.equal(degree,0)
const rotation='bAbAbAbaBaaBAAABaaBa'
assert.equal(word.length,rotation.length)
assert((word+word).includes(rotation))
const h1=reduce(power('bA',-5)+rotation)
assert.equal(reduce(power('aBa',-5)+h1,true),'AAAAA')
for(const word of ['bA','aBa','A'])assert(data(word).slice(0,2).some(Boolean))
assert.deepEqual(act(f(2,-1),opp(u(1))),f(2,1))
const X=times(pow(u(-1),2),b,u(2))
const witness=f(-1,-1)
assert.deepEqual(times(b,u(2)),f(1,1))
assert.deepEqual(weight(witness),[1,1])
assert.deepEqual(weight(X),[3,1])
assert.deepEqual(weight(mul(X,pow(witness,-3))),[0,3])
const v=i=>red(power('Aba',-i)+power('b',-i)+'abA'+power('b',i-1)+power('Aba',i+1))
const star=d=>red(Array.from({length:5},(_,i)=>v(k(i*d))).join(''))
const scale=w=>w.replace(/[bB]/g,c=>c.repeat(3))
const scaleElt=([w,d])=>[red(scale(w)),k(3*d)]
// Substituting b -> b^3, sigma -> sigma^3. u_{-1}=u_4 uses a^5=1.
assert.deepEqual(scaleElt(X),times(elt(v(0)),opp(u(2))))
for(let i=0;i<5;i++)assert.deepEqual(act(elt(v(0)),pow(u(2),-i)),elt(v(i)))
assert.equal(star(1),red(power('abABB',5)))
const zroot=power(scale(q),3)
assert.deepEqual(data(zroot).slice(0,4),[0,0,1,4])
const marks=[[0,3,-1],[4,2,-1],[3,1,-1],[2,3,1],[3,2,1],[4,1,1]]
const c2=i=>i*(i-1)/2,c3=i=>i*(i-1)*(i-2)/6
const sum=f=>k(marks.reduce((s,[j,i,d])=>s+d*f(j,i),0))
assert.deepEqual([sum((j,i)=>i*c3(j)-j*c3(i)),sum((j,i)=>c2(i)*c2(j)),
  sum((j,i)=>3*j*c3(i))],[0,0,1])
const e=(j,i)=>power(v(0),j)+v(i)+power(v(0),-1-j)
const P=marks.map(([j,i,d])=>power(e(j===0?0:j-5,i),d)).join('')
assert.equal(reduce(P),reduce(v(0)+inv(v(0)+v(1)+v(2)+v(3))+v(3)+v(2)+v(1)))
assert.deepEqual(data('A'+q+'a'+inv(q)).slice(2,4),[0,4])
console.log('Shear identities, root vectors and profile (0,0,1) verified.')

import { rows as hww } from '../../burnside-5/tools/hww.mjs'
assert.equal(hww.length,151)
const raw=hww.map(([[j,i],w])=>[j,i,...w])
const table=Array.from({length:35},()=>Array.from({length:35},()=>[]))
for(const [j,i,...w] of raw){
  assert(i>0&&i<j&&j<=34&&w.every(t=>t>j&&t<=34))
  assert(!table[i][j].length)
  table[i][j]=w
}
const N=595
const idx=(i,j)=>j*(j-1)/2+i-1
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
function kill(i,j){
  const v=new Uint8Array(N)
  v[idx(i,j)]=1
  assert(row(v))
}
kill(1,1);kill(2,2)
const defined=new Set([1,2])
for(let i=1;i<=34;i++)for(let j=i+1;j<=34;j++){
  const w=table[i][j]
  if(w.length===1&&!defined.has(w[0])){defined.add(w[0]);kill(i,j)}
}
assert.equal(defined.size,34)
// Insert one letter at a time, carrying formal central corrections.
function collect(w,initial){
  const e=new Uint8Array(35),t=new Uint8Array(N)
  function use(i,j,n=1){t[idx(i,j)]=(t[idx(i,j)]+n)%5}
  if(initial)use(...initial)
  function letter(i){
    let start=35
    for(let j=34;j>i;j--)if(e[j]){
      use(i,j,e[j])
      if(table[i][j].length)start=j
    }
    if(++e[i]===5){e[i]=0;use(i,i)}
    if(start>34)return
    const old=e.slice(start)
    e.fill(0,start)
    for(let j=start;j<=34;j++)for(let n=0;n<old[j-start];n++){
      letter(j)
      for(const h of table[i][j])letter(h)
    }
  }
  for(const i of w)letter(i)
  return [e,t]
}
let count=0
function compare([e,t],[f,p]){
  assert.deepEqual(e,f)
  row(t.map((a,i)=>k(a-p[i])))
  count++
}
for(let i=1;i<=34;i++)for(let j=i+1;j<=34;j++){
  const swap=[i,j,...table[i][j]]
  compare(collect([j],[i,i]),collect([...swap,i,i,i,i],[i,j]))
  compare(collect([i],[j,j]),collect([j,j,j,j,...swap],[i,j]))
  for(let l=j+1;l<=34;l++){
    compare(collect([j,l,...table[j][l],i],[j,l]),collect([l,...swap],[i,j]))
  }
}
assert.equal(count,7106)
assert.equal(N-pivots.size,31)
function fifth(w){
  const [e,t]=collect([...w.repeat(5)].flatMap(x=>({a:[1],b:[2],A:[1,1,1,1],B:[2,2,2,2]})[x]))
  assert(!e.some(Boolean))
  return t
}
const roots='AB Ab AAB AAb ABB Abb AABB AAbb ABAb ABaB AABAB AABAb AABaB AABab AAbAB AAbAb ABAbb ABBaB ABBab ABaBB AABABB AABAbb AABBAb AABBaB AABBab AABabb AAbAbb ABABab ABaBab AABABaB AABABab'.split(' ')
assert.equal(roots.length,31)

// Keep the overlap quotient before adding the 31 spanning powers.
export const centralData = { overlaps: new Map(pivots), collect, fifth, table }
for(const w of roots){
  assert(w.length<=7&&data(w).slice(0,2).some(Boolean))
  assert(row(fifth(w)),w)
}
assert.equal(pivots.size,N)
console.log(count,'overlaps. Remaining dimensions before and after the 31 powers are 31 and 0.')

// Cubics in the order s^3, s^2 t, s t^2, t^3.
// The three transformed coordinates use the forward relation only.
const bin=(i,j)=>j?i*bin(i-1,j-1)/j:1
const pent=d=>Array.from({length:4},(_,j)=>
  k([0,1,2,3,4].reduce((s,i)=>s+bin(i,3-j)*bin(k(i*d),j+1),0)))
for(let d=1;d<=4;d++)for(let i=0;i<3;i++)for(let j=0;j<3-i;j++)
  assert.equal(k([0,1,2,3,4].reduce((s,l)=>s+bin(l,i)*bin(k(l*d),j+1),0)),0)
const cubic=([a,b,c,d])=>[k(a-c),k(b-d),k(3*(c+d))]
assert.deepEqual([1,2,3,4].map(pent).map(cubic),[[0,0,0],[1,3,4],[4,3,2],[0,0,1]])
console.log('Forward, two stars and reverse in the three cubic coordinates verified.')

// A second use of the HWW table. Project the collector to ordinary
// coordinates to check the shift extension of the finite marked subgroup.
{
  const seq=(n,fn)=>Array.from({length:n},(_,i)=>fn(i))
  const flat=x=>Array.from(x,(a,i)=>Array(a).fill(i)).flat()
  const evaluate=w=>collect([...w].flatMap(c=>({a:[1],b:[2],A:[1,1,1,1],B:[2,2,2,2]})[c]))[0]
  const multiply=(x,y)=>collect(flat(x).concat(flat(y)))[0]
  const inverse=x=>{const h=multiply(x,x);return multiply(h,h)}
  const bracket=(x,y)=>multiply(inverse(multiply(y,x)),multiply(x,y))
  const marks=seq(5,i=>evaluate(v(i)))
  const basis=new Map()
  function insert(x){
    for(let i=1;i<=34;i++)if(x[i]){
      if(!basis.has(i)){basis.set(i,x);return}
      while(x[i])x=multiply(x,basis.get(i))
    }
  }
  marks.forEach(insert)
  for(;;){
    const members=[...basis.values()]
    for(const x of members)for(const y of members)insert(bracket(x,y))
    if(members.length===basis.size)break
  }
  assert.equal(basis.size,12) // 12 distinct leading positions give the lower bound.
  const one=[0,seq(5,()=>evaluate(''))]
  const prod=([i,x],[j,y])=>[k(i+j),seq(5,t=>multiply(x[t],y[k(t+i)]))]
  const reverse=([i,x])=>[k(-i),seq(5,t=>inverse(x[k(t-i)]))]
  const com=(x,y)=>prod(reverse(prod(y,x)),prod(x,y))
  const product=xs=>xs.reduce(prod,one)
  const im=[one,[0,marks],[1,one[1]]],weight=[0,1,1]
  for(let n=3;n<=34;n++){
    const [j,i]=raw.find(w=>w.length===3&&w[2]===n)
    im[n]=com(im[j],im[i])
    weight[n]=weight[j]+weight[i]
    if(n>14)assert.deepEqual(im[n],one)
  }
  for(const [w,n] of [[4,8],[5,10],[6,14]]){
    assert.deepEqual(weight.map((x,i)=>x<=w?i:0).filter(Boolean),seq(n,i=>i+1))
  }
  for(let j=1;j<=34;j++){
    assert.deepEqual(product(Array(5).fill(im[j])),one)
    for(let i=1;i<j;i++){
      const tail=table[i][j]
      assert(tail.every(l=>weight[l]>=weight[i]+weight[j]))
      assert.deepEqual(com(im[j],im[i]),product(tail.map(l=>im[l])))
    }
  }
  assert.deepEqual(product([11,11,11,12,13,13,13,13,14].map(i=>im[i])),one)
  console.log('Verified all 34 powers and 561 swaps for the finite shear map, and its class-six kernel.')
}
assert.deepEqual(table[3][4].filter(i=>i<=10),[9,9,9])
assert.deepEqual(table[3][5].filter(i=>i<=10),[10,10,10,10])
for(const j of [2,3]){
  assert.deepEqual(cubic([1,3*j,3*j*j,j**3]).slice(0,2),[4,k(4*j)])
  for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let c=0;c<5;c++){
    const f=k(a-j*b+j*j*c)
    assert.deepEqual(cubic([a,b+j*a,c+j*b,j*c]).slice(0,2),[f,k(f*j)])
  }
}
console.log('Class-five HWW tails and both cyclic lifting tests verified in the cubic plane.')
