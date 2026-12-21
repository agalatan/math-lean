// codex-2f29. Run node StarGap.mjs PATH/TO/math-lean from this directory.
import {resolve} from 'node:path'
import {pathToFileURL} from 'node:url'
// All arithmetic is exact on small integers. Uses Hww.mjs from burnside-star.
import assert from 'node:assert/strict'
const {times,zero,mul,inv,ad,bracket,power,v,closure} = await import(pathToFileURL(resolve(process.argv[2],'research/burnside-star/code/Hww.mjs')))
const marks=v.slice(1,4)
const letters=[...marks,...marks.map(inv)]
const derived=g=>closure(g.flatMap(x=>g.map(y=>bracket(x,y))),g)
const D=derived(v), piv=D.map(x=>x.findIndex(Boolean))
assert.deepEqual(piv,[8,14,17,22,26,28,31,34])
assert.equal(closure(v).length,12)
assert.equal(closure(marks).length,11)
assert.equal(derived(marks).length,8)
for(const x of D)for(const y of D)assert.deepEqual(bracket(x,y),zero())
function coords(g){
  const c=[]
  for(let j=0;j<8;j++){
    let n=0
    while(g[piv[j]]){g=mul(inv(D[j]),g);n++;assert(n<5)}
    c.push(n)
  }
  assert.deepEqual(g,zero())
  return c
}
const conj=letters.map(x=>D.map(y=>coords(ad(x,y))))
const diff=letters.map(x=>times(5,i=>coords(mul(ad(power(v[0],i),x),inv(x)))))
const brackets=[[0,1],[0,2],[1,2]].map(([i,j])=>coords(bracket(marks[i],marks[j])))
// Exhaustively check inclusion minimality of the four-entry escape test.
const t = ad(v[0],v[3])
const sub = times(8, mask=>{
  const g=marks.filter((_,i)=>(mask>>i)&1)
  return [closure(g).length,closure([...g,t]).length]
})
assert.deepEqual(sub,[[0,1],[1,6],[1,6],[6,11],[1,4],[6,9],[6,9],[11,11]])
console.log("Three fixed marks, log orders before and after the target",sub)
// The two retained families generate the kernel of the missing
// abelian coordinate in U_R. Test both orientations of the increment.
const families=marks.map(g=>times(5,i=>ad(power(v[0],i),g)))
for(let j=0;j<3;j++){
  const P=families.filter((_,k)=>k!==j).flat()
  const [g,h]=families[j]
  assert.equal(closure(P).length,10)
  assert.equal(closure([...P,mul(inv(g),h),mul(g,inv(h))]).length,10)
  console.log('Missing', 'pqr'[j], 'log order before and after the two increments',10,10)
}
const N=5**8
const digits=n=>times(8,j=>Math.floor(n/5**j)%5)
const dot=(u,v)=>(u[0]*v[0]+u[1]*v[1]+u[2]*v[2]+u[3]*v[3]+u[4]*v[4]+u[5]*v[5]+u[6]*v[6]+u[7]*v[7])%5
// If a,b,c count unordered equal, distance-one, distance-two pairs of
// exponents among five terms, the squared modulus of their SUM is
// (5a + (b-c) sqrt(5))/2. Return an upper bound on 20 times the
// modulus of their MEAN using sqrt(5)<9/4 and sqrt(5)>11/5.
function weight(exps){
  let a=0,bc=0
  for(let i=0;i<5;i++)for(let j=0;j<i;j++){
    const t=Math.abs(exps[i]-exps[j])
    if(!t)a++
    else bc+=(t===1||t===4)?1:-1
  }
  if(a===0&&bc===0)return 0
  if(a===10&&bc===0)return 20
  if(a===2&&bc===0)return 9
  if(a===3&&bc===5)return 15
  if(a===3&&bc===-5)return 6
  assert.fail('Unexpected phase histogram')
}
const tgt=new Int32Array(N*6), wts=new Uint8Array(N*6)
const invariant=[]
for(let n=0;n<N;n++){
  const eta=digits(n)
  let fixed=true
  for(let k=0;k<6;k++){
    let m=0
    for(let i=7;i>=0;i--)m=5*m+dot(eta,conj[k][i])
    if(n!==m)fixed=false
    tgt[6*n+k]=m
    wts[6*n+k]=weight(diff[k].map(u=>dot(eta,u)))
  }
  if(fixed)invariant.push(n)
}
assert.equal(invariant.length,125)
const pairs=[new Set(),new Set()]
const matching=[]
for(const n of invariant){
  const eta=digits(n)
  const slopes=diff.slice(0,3).map(block=>dot(eta,block[1]))
  for(let j=0;j<6;j++)for(let i=0;i<5;i++)
    assert.equal(dot(eta,diff[j][i]),(j<3?1:4)*i*slopes[j%3]%5)
  const comm=brackets.map(u=>dot(eta,u)).join('')
  const desired=['104','014']
  for(let i=0;i<2;i++)for(const [j,[p,q]] of [[0,1],[0,2],[1,2]].entries())
    if(slopes.join("")!==desired[i]&&comm[j]==='0'&&slopes[p]===Number(desired[i][p])&&slopes[q]===Number(desired[i][q]))
      pairs[i].add('pqr'[p]+'pqr'[q])
  if(['104','014'].includes(slopes.join('')))matching.push([slopes.join(''),comm])
}
assert.deepEqual(pairs.map(s=>[...s].sort()),[['pq','pr'],['pq','pr','qr']])
assert.deepEqual(matching.sort(),[['014','221'],['104','140']])
// Translate the dual indices by the matching fixed character. This
// removes the twist without changing the non-fixed set or transitions.
for(const b of [1,2]){
  const weightAt=k=>k%3===0?b:1
  const rows=new Uint16Array(N)
  for(let n=0;n<N;n++)for(let k=0;k<6;k++)rows[n]+=weightAt(k)*wts[6*n+k]
  for(const n of invariant)rows[n]=0
  let max2=0
  for(let n=0;n<N;n++){
    let sum=0
    for(let k=0;k<6;k++){
      const m=tgt[6*n+k],rev=6*m+(k+3)%6
      assert.equal(tgt[rev],n)
      assert.equal(wts[rev],wts[6*n+k])
      sum+=weightAt(k)*wts[6*n+k]*rows[m]
    }
    max2=Math.max(max2,sum)
  }
  assert.equal(max2,b===1?76**2:116**2)
  console.log({b,max2,denominator:(40*(2+b))**2})
}
console.log({fixed:invariant.length,matching,pairs})

// A subset of the 15 markers is infeasible precisely when all three
// families occur and some nonconstant target family is repeated.
for(const slopes of [[1,0,4],[0,1,4]]) {
  const count=mask=>mask.toString(2).replaceAll('0','').length
  const impossible=mask=>{
    const lens=times(3,j=>count((mask>>(5*j))&31))
    return lens.every(x=>x>0)&&lens.some((n,j)=>n>1&&slopes[j])
  }
  let yes=0, minimal=0
  for(let mask=0;mask<2**15;mask++) {
    if(!impossible(mask)){yes++;continue}
    if(times(15,i=>!(mask&(1<<i))||!impossible(mask^(1<<i))).every(Boolean)){
      assert.equal(count(mask),4)
      minimal++
    }
  }
  assert.equal(yes,3752)
  assert.equal(minimal,500)
  console.log({slopes,yes,minimal})
}
