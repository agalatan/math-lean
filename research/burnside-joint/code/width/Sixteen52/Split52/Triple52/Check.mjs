// Check.mjs
// Adapted and extended from Support.mjs and Multiplicity.mjs of
// agalatan/math-lean at b7f4678. See README.md and LICENSE.
// Symmetric reference roots, projective moments, split labels and rank tests.
// Work over F_5. Index 1 is the empty word, x and y append bits 0 and 1.
import assert from 'node:assert/strict'
const degree=Number(process.argv[2])
assert([10,11].includes(degree))
const N=2<<degree, rootCap=2<<(degree-4)
const width=i=>1<<(31-Math.clz32(i))
const mod=k=>(k%5+5)%5
function times(a,b,cap=N) {
  const out=new Uint8Array(cap)
  for(let i=1;i<a.length && i<cap;i++) if(a[i])
    for(let j=1;j<b.length && i*width(j)<cap;j++) if(b[j]) {
      const k=(i-1)*width(j)+j
      out[k]=(out[k]+a[i]*b[j])%5
    }
  return out
}
function series(w,cap) {
  const a=new Uint8Array(cap)
  a[1]=1
  for(const c of w){
    const bit=Number(c.toLowerCase()==='y')
    if(c==='x'||c==='y'){
      for(let i=cap/2-1;i>=1;i--)a[2*i+bit]=(a[2*i+bit]+a[i])%5
    }else{
      for(let i=1;i<cap/2;i++)a[2*i+bit]=mod(a[2*i+bit]-a[i])
    }
  }
  return a
}
const inv=w=>[...w].reverse().map(c=>c.toUpperCase()===c?c.toLowerCase():c.toUpperCase()).join('')
const comm=(a,b)=>inv(a)+inv(b)+a+b
const lyndon=w=>[...w].every((_,i)=>!i||w<w.slice(i))
function bracket(w) {
  if(w.length===1)return w
  let i=1
  while(!lyndon(w.slice(i)))i++
  return comm(bracket(w.slice(0,i)),bracket(w.slice(i)))
}
// Pairs (1,t) and (0,1). Using y^(t/2) x y^(t/2) sets the log area to zero.
const dirs=['x','yyyxyyy','yxy','yyyyxyyyy','yyxyy','y']
const gens=[]
for(let i=4;i<rootCap;i++) {
  const w=i.toString(2).slice(1).replaceAll('0','x').replaceAll('1','y')
  if(lyndon(w))gens.push([w.length-1,series(bracket(w),rootCap)])
}
for(const c of ['x','y'])gens.push([4,series(c.repeat(5),rootCap)])
// Put the two fifth powers in weight order, alongside the weight-five brackets.
gens.sort((a,b)=>a[0]-b[0])
function fifth(a) {
  a=a.slice()
  a[1]=0
  const square=times(a,a)
  return times(times(square,square),a)
}
// Keep every coefficient from degree five onwards.
function project(a){return a.slice(32)}
function log5(a){
  const v=fifth(a),s=times(v,v)
  return project(v.map((k,i)=>(k+2*s[i])%5))
}
function span(previous) {
  const piv=new Map(previous)
  function push(v) {
    v=v.slice()
    for(let j=0;j<v.length;j++)if(v[j]){
      const row=piv.get(j)
      if(!row){
        const t=[0,1,3,2,4][v[j]]
        for(let i=j;i<v.length;i++)v[i]=v[i]*t%5
        piv.set(j,v)
        return true
      }
      const c=5-v[j]
      for(let i=j;i<v.length;i++)v[i]=(v[i]+c*row[i])%5
    }
    return false
  }
  return {push,piv}
}
// In degree n the additive coproduct splits a word in all ways preserving
// relative order in each of two subsequences. Keep multiplicities.
function checkPrimitives(n,expected){
  const m=1<<n, split=new Map()
  for(let col=0;col<m;col++)for(let mask=1;mask<m-1;mask++){
    let left=1, right=1
    for(let i=n-1;i>=0;i--){
      const bit=(col>>i)&1
      if(mask>>i&1) left=left*2+bit
      else right=right*2+bit
    }
    const key=left*(2*m)+right
    if(!split.has(key))split.set(key,new Uint8Array(m))
    const row=split.get(key)
    row[col]=(row[col]+1)%5
  }
  const rel=span(), lie=span()
  for(const row of split.values())rel.push(row)
  assert.equal(m-rel.piv.size,expected)
  for(const [cost,z] of gens)if(cost===n-1){
    assert.equal(z[1],1)
    assert(z.slice(2,m).every(t=>!t))
    const v=z.slice(m,2*m)
    for(const row of split.values())
      assert.equal(row.reduce((t,c,i)=>t+c*v[i],0)%5,0)
    assert(lie.push(v))
  }
  assert.equal(lie.piv.size,expected)
}
for(let n=2;n<=degree-4;n++)checkPrimitives(n,[0,0,1,2,3,8,9,18][n])
// Check the independent fifth tensor powers used for the factor count.
const tensors=span()
for(const s of dirs)assert(tensors.push(fifth(series(s,rootCap)).slice(32,64)))

// Visit the lower set of the Newton interpolation grid, including its origin.
function rows(s) {
  const {piv,push}=span()
  let ct=0
  function visit(a,k,budget) {
    ct++
    push(log5(a))
    for(let j=k;j<gens.length;j++){
      const [cost,b]=gens[j]
      let z=a
      for(let e=1;e<=4 && e*cost<=budget;e++){
        z=times(z,b,rootCap)
        visit(z,j+1,budget-e*cost)
      }
    }
  }
  visit(series(s,rootCap),0,degree-5)
  assert.equal(ct,degree===10?59:134)
  assert.equal(piv.size,s?(degree===10?57:128):(degree===10?1:3))
  return [...piv.values()]
}
const x='x', v='Yxy'
const d=x+v+inv(x)+inv(v)
function free(w) {
  const a=[]
  for(const z of w)if(a.length && a.at(-1)===inv(z))a.pop()
  else a.push(z)
  return a.join('')
}
const word=comm(comm(comm(x,d),d),d)
let cyclic=free(word)
assert.equal(cyclic.length,90)
assert.equal(cyclic.slice(0,19),'YxyxYXyXYxyxYXyXYxy')
while(cyclic[0]===inv(cyclic.at(-1)))cyclic=cyclic.slice(1,-1)
assert.equal(cyclic,'XYXyxxYxyXYXyXYxyxxYXyXYxyXYXyxYxyxYXyXXYxyxYXyxYxyX')
console.log('Degree',degree,'cyclic word',cyclic.length,cyclic)
const target=series(comm(comm(comm('x',d),d),d),N)
target[1]=0
assert(target.slice(0,1024).every(x=>!x)&&target.some(x=>x))
const ids=dirs.map((_,i)=>i),digits=ids.slice(0,5),reference=s=>series(s,rootCap),multiply=(a,b)=>times(a,b,rootCap)
const cut = (v,d)=>v.slice(0,(2<<d)-32)
const subtract = (v,w)=>v.map((x,j)=>mod(x-w[j]))
const add = (v,w,k=1)=>v.map((x,j)=>mod(x+k*w[j]))
const size = S=>S.piv.size
const indices = (n,k)=>Array.from({length:k},(_,i)=>Math.floor(n/5**i)%5)
assert.deepEqual(gens.slice(0,7).map(g=>g[0]),[1,2,2,3,3,3,4])
const roots = dirs.map(s=>{
  let a=reference(s)
  return digits.map(()=>{
    const val=a
    a=multiply(a,gens[0][1])
    return val
  })
})
const logs = roots.map(row=>row.map(log5))

// Fixed initial labels cancel within a pair. Evaluate the difference
// from the prefix alone on the Newton lower set, retaining all other labels.
function differences(base,start,keep) {
  const S=span()
  function visit(a,prefix,k,budget) {
    if(k>start && gens[k-1][0]>keep)S.push(subtract(log5(a),log5(prefix)))
    for(let j=k;j<gens.length;j++){
      const [cost,b]=gens[j]
      let z=a
      for(let e=1;e<=4 && e*cost<=budget;e++){
        z=multiply(z,b)
        visit(z,cost<=keep?z:prefix,j+1,budget-e*cost)
      }
    }
  }
  visit(base,base,start,degree-5)
  return [...S.piv.values()]
}
function linear(base,cost,d) {
  const ref=log5(base)
  return gens.filter(g=>g[0]===cost).map(([,b])=>
    cut(subtract(log5(multiply(base,b)),ref),d))
}
const T=project(target), zero=rows('')
function space(vs,stage) {
 const S=span()
 for(let v of vs)S.push(stage?cut(v,stage):v)
 return S
}
const masks=n=>Array.from({length:64},(_,i)=>ids.filter(j=>i>>j&1)).filter(l=>l.length===n)
const without=(a,b)=>a.filter(i=>!b.includes(i))
const inv5=[0,1,3,2,4]
const conjugate=[]
// Include both possible degree-eleven directions from simultaneous conjugation.
if(degree===11)for(let bit=0;bit<2;bit++){
 let v=new Uint8Array(T.length)
 for(let i=1024;i<2048;i++){
   let l=i+1024+1024*bit-32, r=i*2+bit-32
   v[l]=mod(v[l]-target[i])
   v[r]=mod(v[r]+target[i])
 }
 conjugate.push(v)
}
const extra=[...zero,...conjugate]
const zeros=()=>new Uint8Array(T.length)
function label(a,p){
 for(let j=0;j<p.length;j++)for(let k=0;k<mod(p[j]);k++)a=multiply(a,gens[j+1][1])
 return log5(a)
}

// At either cutoff use all coordinates for the support test.
function support() {
  const lines=dirs.map(rows)
  const n=degree===10 ? 3 : 4
  const combinations=masks(n)
  for(const subset of combinations){
    const U=space([...zero,...subset.flatMap(i=>lines[i])])
    assert.equal(size(U),degree===10?154:364)
    assert(U.push(T))
  }
  console.log('Excluded smaller supports',n,combinations.length)
  return lines
}
const lines=support()

// Full rows for all roots with a prescribed quadratic label.
// Prefix differences kept at levels 1 (fixed a) and 2 (fixed a,u).
function horizontalTests() {
  const hot=roots.map(r=>r.map(b=>differences(b,1,1)))
  const cool=roots.map(r=>r.map(b=>differences(b,1,2)))
  const following=roots.map(r=>r.map(b=>[linear(b,2,8),linear(b,3,8)]))
  const all=space([...lines.flat(),...zero,T])
  assert.equal(size(all),198)
  const columns=[...all.piv.keys()].sort((a,b)=>a-b)
  const narrow=v=>Uint8Array.from(columns,j=>v[j])
  const goal=narrow(T), init=space(zero.map(narrow))
  const H=hot.map(r=>r.map(A=>A.map(narrow)))
  const C=cool.map(r=>r.map(A=>A.map(narrow)))
  function append(S,rows) {
    const A=span(S.piv)
    for(const z of rows)A.push(z)
    return A
  }
  // With nonzero common first moment, only the one-quadruple option remains.
  let masksChecked=0
  for(let n=0;n<125;n++){
    const [a,b,c]=indices(n,3)
    const q=digits.map(t=>mod(a+b*t+c*t*t)).concat(c)
    if(q.filter(x=>x===1||x===4).length<4)continue
    assert.equal(q.filter(x=>!x).length,1)
    const S=span(init.piv)
    let w=zeros()
    for(const i of ids)if(q[i]){
      const h=q[i]===1?1:2
      for(const u of [h,mod(-h)]){
        for(const z of H[i][u])S.push(z)
        w=add(w,logs[i][u],3*inv5[u])
      }
    }
    const l=q.indexOf(0)
    for(const r of digits){
      let v=w, R=span(S.piv)
      for(const u of digits){
        const k=mod(-(u**3)-r)
        if(k)for(const z of H[l][u])R.push(z)
        v=add(v,logs[l][u],k)
      }
      assert.equal(size(R),177)
      for(let coef=1;coef<5;coef++)assert(span(R.piv).push(narrow(add(v,T,-coef))))
      masksChecked++
    }
  }
  assert.equal(masksChecked,60)
  console.log('Five pairs with one quadruple, nonzero moment',masksChecked,'rank 177 -> 178')

  // Two pairs plus at most three unrestricted lines, including absent pairs.
  const deep=roots.map(r=>differences(r[0],0,3))
  let cases=0
  for(const rest of masks(3))for(const e of without(ids,rest))for(const f of without(ids,rest))if(e<f){
    const free=[...zero,...rest.flatMap(i=>lines[i])]
    const pattern=[]
    for(const d of [6,7,8]){
      const S=space(free,d)
      pattern.push(size(S))
      for(const i of [e,f])for(const v of linear(roots[i][0],d-5,d))assert(S.push(v))
      pattern.push(size(S))
    }
    const R=space([...free,...deep[e],...deep[f]])
    assert.deepEqual([...pattern,size(R)],[6,8,15,19,33,39,173])
    assert(R.push(T))
    cases++
  }
  assert.equal(cases,60)
  console.log('Two pairs plus three unrestricted lines',cases,'rank 173 -> 174')

  // Four occupied directions. Three with constant label and a fourth
  // split into two pairs, or a triple and a pair.
  let checked4=0,passed4=0,refined=0
  for(const subset of masks(4))for(const l of subset)for(const m of digits){
    const [i,j,k]=without(subset,[l])
    const stem=[[i,0],[j,0],[k,m]]
    const A=append(init,stem.flatMap(([idx,alpha])=>H[idx][alpha]))
    for(const u of digits)for(const v of digits)if(u<v){
      checked4++
      const W=append(A,[...H[l][u],...H[l][v]])
      if(W.push(goal))continue
      passed4++
      const list=[...stem,[l,u],[l,v]]
      const D=space(list.flatMap(([idx,alpha])=>following[idx][alpha][1]))
      assert.equal(size(D),12)
      for(const [idx,alpha] of list)for(const col of following[idx][alpha][0])D.push(col)
      assert.equal(size(D),22)
      const U=append(init,list.flatMap(([idx,alpha])=>C[idx][alpha]))
      for(const [idx,alpha] of stem)for(const row of second(idx,alpha))U.push(row)
      assert.equal(size(U),114)
      for(const t of [u,v])if(!append(U,second(l,t)).push(goal)){
        assert(l===0&&t===0&&m===0)
        const full=append(init,list.flatMap(([idx,alpha])=>C[idx][alpha]).concat(second(l,t)))
        const old=size(full)
        assert(!span(full.piv).push(goal))
        for(const [idx,alpha] of stem)for(const row of second(idx,alpha))assert(full.push(row))
        assert.equal(size(full),old+9)
        const fix=stem.flatMap(([idx,alpha])=>linear(roots[idx][alpha],3,10).map(narrow).concat(differences(roots[idx][alpha],3,3).map(narrow)))
        // A triple with zero covariance and zero first moment has
        // equal cubic labels. Its quartic mean vanishes by rank 12.
        // Changes mixing u and v therefore cancel on each stem.
        const Z=append(init,[...fix,...C[l][u],...C[l][v],...second(l,t)])
        assert.equal(size(Z),90)
        assert(Z.push(goal))
        refined++
      }
      assert(U.push(goal))
    }
  }
  assert.deepEqual([checked4,passed4,refined],[3000,80,40])
  console.log('Four lines. Tests / first pass / covariance refinements / final pass',checked4,passed4,refined,0)

  // Width 14 with four directions and no pair. Besides cases already
  // covered, there can be two split quadruples or a five-label line.
  let checked=0,passed=0
  for(const subset of masks(4))for(const twin of masks(2))if(twin.every(i=>subset.includes(i))){
    const [l,h]=twin
    const [i,j]=without(subset,twin)
    const stem=[[i,0],[j,0]]
    const A=append(init,stem.flatMap(([idx,alpha])=>H[idx][alpha]))
    const Q=stem.flatMap(([idx,alpha])=>second(idx,alpha))
    for(const u of digits)for(const v of digits)if(u<v)
      for(const e of digits)for(const f of digits)if(e<f){
        checked++
        const W=append(A,[...H[l][u],...H[l][v],...H[h][e],...H[h][f]])
        if(W.push(goal))continue
        passed++
        const list=[...stem,[l,u],[l,v],[h,e],[h,f]]
        const D=space(list.flatMap(([idx,alpha])=>following[idx][alpha][1]))
        assert.equal(size(D),12)
        for(const [idx,alpha] of list)for(const col of following[idx][alpha][0])D.push(col)
        assert.equal(size(D),24)
        const U=append(init,list.flatMap(([idx,alpha])=>C[idx][alpha]).concat(Q))
        assert.equal(size(U),121)
        assert(U.push(goal))
      }
  }
  assert.deepEqual([checked,passed],[9000,2400])
  console.log('Two split quadruples. Tests / first pass / final pass',checked,passed,0)

  // The fifth mass on the exceptional line must be uniform. First
  // discard all nonhorizontal positions before any cubic enumeration.
  let qcount=0, tried=0
  const quints=[]
  for(const subset of masks(4))for(const l of subset)for(const m of digits){
    const [i,j,k]=without(subset,[l])
    const stem=[[i,0],[j,0],[k,m]]
    const W=append(init,stem.flatMap(([r,a])=>H[r][a]).concat(H[l].flat()))
    const total=logs[l].reduce((z,b)=>add(z,b),zeros())
    for(const scale of [1,2,3,4]){
      tried++
      if(span(W.piv).push(narrow(add(T,total,-scale))))continue
      assert.equal(l,0)
      qcount++
    }
    if(l===0)quints.push(stem)
  }
  assert.deepEqual([tried,qcount,quints.length],[1200,200,50])
  // Precompute F(a,u,0) and the three columns of the quartic variables.
  const table=digits.map(a=>Array.from({length:25},(_,j)=>{
    const u=indices(j,2)
    const f=label(roots[0][a],u)
    const z=[0,1,2].map(n=>narrow(subtract(
      label(roots[0][a],[...u,...[0,1,2].map(h=>Number(h===n))]),f)))
    return {f:narrow(f),z}
  }))
  const tail=roots[0].flatMap(b=>differences(b,1,3)).map(narrow)
  // Linear remainder followed by pivot-free coordinates.
  function quotient(A){
    const piv=[...A.piv].sort(([i],[j])=>i-j)
    const keep=Array.from(goal.keys()).filter(j=>!A.piv.has(j))
    return v=>{
      v=v.slice()
      for(const [j,row] of piv)if(v[j]){
        const c=5-v[j]
        for(let l=j;l<v.length;l++)v[l]=(v[l]+c*row[l])%5
      }
      return Uint8Array.from(keep,j=>v[j])
    }
  }
  let polynomials=0,screened=0
  const polys=Array.from({length:15625},(_,p)=>{
    const [a,b,c,d,e,f]=indices(p,6)
    return digits.map(t=>mod(a+b*t+c*t*t)+5*mod(d+e*t+f*t*t))
  })
  for(const stem of quints){
    // Through seven, all four cubic means must vanish. At eight the
    // extra two columns force the mixed first moments on line zero.
    const simple=[...stem,[0,0]]
    assert.equal(size(space(simple.flatMap(([r,a])=>following[r][a][0]),7)),8)
    const A8=space(simple.flatMap(([r,a])=>following[r][a][1]))
    assert.equal(size(A8),12)
    for(const j of [0,1]){
      const f=following[0].map(t=>t[0][j])
      const z=subtract(f[1],f[0])
      assert(A8.push(z))
      for(const t of digits)assert.deepEqual(f[t],add(f[0],z,t))
    }
    const A=append(init,stem.flatMap(([r,a])=>C[r][a].concat(second(r,a))).concat(tail))
    const B=append(A,table.flatMap(r=>r.flatMap(t=>t.z)))
    const loose=quotient(B),tight=quotient(A)
    const obj=loose(goal), ix=obj.findIndex(t=>t!==0)
    const goal2=tight(goal)
    const quick=table.map(r=>r.map(t=>loose(t.f)))
    const final=table.map(r=>r.map(t=>({f:tight(t.f),z:t.z.map(tight)})))
    for(const p of polys){
      polynomials++
      // In the loose quotient solve for 1/k rather than loop over it.
      let coef=0
      if(ix>=0){
        for(const a of digits)coef+=quick[a][p[a]][ix]
        coef=mod(coef*inv5[obj[ix]])
        if(!coef)continue
      }
      let possible=true
      for(let j=0;j<obj.length;j++){
        let r=-coef*obj[j]
        for(let a=0;a<5;a++)r+=quick[a][p[a]][j]
        if(mod(r)!==0){possible=false;break}
      }
      if(!possible)continue
      screened++
      const U=span()
      let z=new Uint8Array(goal2.length)
      for(const a of digits){
        const t=final[a][p[a]]
        z=subtract(z,t.f)
        for(const w of t.z)U.push(w)
      }
      for(const c of (ix>=0?[coef]:[1,2,3,4]))assert(span(U.piv).push(add(z,goal2,c)))
    }
  }
  assert.equal(polynomials,781250)
  assert.equal(screened,4250)
  console.log('Quintuples. Polynomials / loose hits / final hits',polynomials,screened,0)

  // The weighted cubic first moments vanish when the extra
  // columns are independent modulo the quartic columns.
  function cubicRank(list){
    const data=list.map(([i,a])=>following[i][a])
    const S=space(data.flatMap(b=>b[1]))
    assert.equal(size(S),15)
    for(const v of data.flatMap(b=>b[0]))S.push(v)
    return size(S)
  }
  const ranks={}, allowed=[]
  for(let n=0;n<625;n++){
    const row=[0,0,...indices(n,4)]
    const list=row.map((a,i)=>[i,a])
    const S=append(init,list.flatMap(([i,a])=>H[i][a]))
    ranks[size(S)]=(ranks[size(S)]||0)+1
    if(!S.push(goal))allowed.push(row)
  }
  assert.deepEqual(ranks,{127:1,142:24,150:600})
  assert.deepEqual(allowed,digits.slice(1).map(t=>[0,0,t,mod(2*t),mod(3*t),t]))
  console.log('Constant quadratic labels',ranks,'survivors',allowed)
  function second(i,a){
    const F=(x,y)=>label(roots[i][a],[x,y])
    return [[1,0],[0,1],[1,1]].map(([x,y])=>narrow(
      add(add(F(x,y),F(-x,-y)),F(0,0),-2)))
  }
  const cnt=[0,0,0,0]
  for(const row of allowed){
    const list=row.map((a,i)=>[i,a])
    assert.equal(cubicRank(list),27)
    const U=append(init,list.flatMap(([i,a])=>C[i][a]))
    assert.equal(size(U),115)
    const sq=list.map(([i,a])=>second(i,a))
    for(let n=0;n<=3;n++)for(const exceptions of masks(n)){
      const R=append(U,exceptions.flatMap(i=>sq[i]))
      assert.equal(size(R),115+3*n)
      assert(R.push(goal))
      cnt[n]++
    }
  }
  assert.deepEqual(cnt,[4,24,60,80])
  console.log('Zero to three exceptional lines',cnt,'all excluded')

  // Split quadruple. Normalize the first two undoubled labels.
  const totals=[]
  for(const l of ids){
    const idx=without(ids,[l])
    let checked=0,passed=0,left=0
    function visit(list,S) {
      const t=list.length
      if(t<7){
        const i=t<5?idx[t]:l
        for(const a of t<2?[0]:digits){
          if(t===6 && a<=list[5][1])continue
          visit([...list,[i,a]],append(S,H[i][a]))
        }
        return
      }
      checked++
      if(span(S.piv).push(goal))return
      passed++
      const r=cubicRank(list)
      if(r===29){
        const R=append(init,list.flatMap(([i,a])=>C[i][a]))
        assert(R.push(goal))
        return
      }
      assert.equal(r,27)
      assert.equal(l,0)
      assert(list.slice(0,5).every(([,a])=>!a))
      left++
    }
    visit([],init)
    totals.push([checked,passed,left])
  }
  console.log('Split quadruple. Checked, first pass, still open by line',totals)
  assert.deepEqual(totals,ids.map(i=>i?[1250,16,0]:[1250,1210,10]))
}
if(degree===10)horizontalTests()

// Double horizontal. A pair with labels x,y on the two cubic generators.
const ax=ids.slice(1).map(i=>roots[i][0])
const horiz=[...ax,...roots[0]]
const data=horiz.map(r=>({
 low:linear(r,2,8), high:linear(r,3,8),
 cascade:differences(r,1,2), val:digits.map(i=>digits.map(j=>label(r,[i,j])))
}))
function split(a,b){
  const k=inv5[b-a]
  return [...ax.map((_,i)=>[i,1]),[5+a,mod(b*k)],[5+b,mod(-a*k)]]
}
function cubic(){
 const stats={}, hits=[]
 for(let a=0;a<5;a++)for(let b=a+1;b<5;b++){
  const axes=split(a,b)
  const R=space(axes.flatMap(([i])=>data[i].high))
  assert.equal(size(R),15)
  for(const j of [0,1]){
    let z=cut(zeros(),8)
    for(const [i,w] of axes)z=add(z,data[i].low[j],w)
    assert(!span(R.piv).push(z))
  }
  for(const [i] of axes)for(const v of data[i].low)R.push(v)
  assert.equal(size(R),27)
  const S=space([...extra,...axes.flatMap(([i])=>data[i].cascade)])
  if(degree===10){
    const pass0=!span(S.piv).push(T)
    assert.equal(pass0,a!==0)
  }
  for(const x of digits)for(const y of digits){
    if(!x&&!y)continue
    if(degree===11 && (y!==0 || a!==0 && mod(a+b)!==0))continue
    const U=span(S.piv)
    let diff=T
    for(const [i,w] of axes)if(w){
      const f=data[i].val
      const step=(p,q)=>subtract(f[mod(p+w*x)][mod(q+w*y)],f[p][q])
      const row=step(0,0)
      diff=subtract(diff,row)
      for(const [p,q] of [[1,0],[0,1],[2,0],[1,1],[0,2]])U.push(subtract(step(p,q),row))
    }
    const key=[a===0?'a0':mod(a+b)===0?'opp':'rest',size(U),U.push(diff)]
    stats[key]=(stats[key]||0)+1
    if(key[2]===false)hits.push([a,b,x,y])
  }
 }
 if(degree===10){
   assert.equal(hits.length,24)
   assert(hits.every(([a,b,x,y])=>x!==0 && y===0 && (a===0||mod(a+b)===0)))
 }else{
   assert.equal(hits.length,0)
   assert.deepEqual(stats,{'a0,293,true':16,'opp,300,true':8})
 }
 console.log('Cubic differences. Last flag means excluded',stats,'survivors',hits.length)
}
cubic()

function quartic(){
 const high=horiz.map(r=>({
   label: linear(r,3,9), high: linear(r,4,9), cascade:differences(r,1,3),
   shifts:[[0,0],[1,0],[0,1]].map(u=>[0,1,2].map(j=>
      subtract(label(r,[...u,...[0,1,2].map(l=>Number(l===j))]),label(r,u))))
 }))
 const counts={}
 for(let a=1;a<5;a++)for(let b=a+1;b<5;b++){
   const axes=split(a,b)
   const R=space(axes.flatMap(([i])=>high[i].high))
   const old=size(R)
   for(const j of [0,1,2]){
      let z=cut(zeros(),9)
      for(const [i,w] of axes)z=add(z,high[i].label[j],w)
      assert(!span(R.piv).push(z))
   }
   for(const [i] of axes)for(const v of high[i].label)R.push(v)
   assert.equal(size(R),old+18)
   const base=space([...zero,...axes.flatMap(([i])=>high[i].cascade)])
   for(let p=0;p<125;p++){
      const v=indices(p,3),U=span(base.piv)
      let residual=T
      for(const [i,w] of axes){
        const arr=high[i].shifts.map(B=>B.reduce((z,r,j)=>add(z,r,w*v[j]),zeros()))
        for(const z of arr.slice(1))U.push(subtract(z,arr[0]))
        residual=subtract(residual,arr[0])
      }
      const key=[old,size(base),U.push(residual)]
      counts[key]=(counts[key]??0)+1
   }
 }
 assert.deepEqual(counts,{'30,73,true':750})
 console.log('Quartic differences. Last flag means excluded',counts)
}
if(degree===10)quartic()

function nextCases() {
  const hot=roots.map(r=>r.map(b=>differences(b,1,1)))
  const all=space([...lines.flat(),...extra,T])
  assert.equal(size(all),382)
  const columns=[...all.piv.keys()].sort((a,b)=>a-b)
  const narrow=v=>Uint8Array.from(columns,j=>v[j])
  const init=space(extra.map(narrow))
  const H=hot.map(r=>r.map(A=>A.map(narrow)))
  // Width 15, with nonzero first moment. A nonsquare q requires
  // a triple. It has exactly two possible weight distributions.
  let triples=0, tripHits=0
  for(let n=0;n<125;n++){
    const [a,b,c]=indices(n,3)
    const q=digits.map(t=>mod(a+b*t+c*t*t)).concat(c)
    if(q.includes(0)||q.filter(x=>x===1||x===4).length!==3)continue
    for(let j=0;j<8;j++){
      const S=span(init.piv)
      let w=zeros(), mask=j
      for(const i of ids){
        const sq=q[i]===1||q[i]===4
        const options=digits.map(r=>digits.map(u=>mod(-(u**3)-q[i]*u-r))).filter(z=>z.filter(Boolean).length===(sq?2:3))
        assert.equal(options.length,sq?1:2)
        const weights=options[sq?0:mask%2]
        if(!sq)mask>>=1
        for(const u of digits)if(weights[u]){
          for(const row of H[i][u])S.push(row)
          w=add(w,logs[i][u],weights[u])
        }
      }
      for(const k of [1,2,3,4])if(!span(S.piv).push(narrow(add(w,T,-k))))tripHits++
      triples++
    }
  }
  assert.deepEqual([triples,tripHits],[320,1280])
  console.log('Three triples and three pairs, nonzero moment',triples,tripHits)
  // Width 15 on five lines with all lines triples, nonzero second moment.
  let qhits=0, qtot=0
  for(const l of ids){
    const L=digits.map(t=>l===5?1:mod(t-l)).concat(l===5?0:1)
    for(let j=0;j<32;j++){
      const S=span(init.piv)
      let w=zeros(), mask=j
      for(const i of ids)if(L[i]){
        const h=1+(mask%2)
        mask>>=1
        for(const u of digits){
          const k=mod(L[i]*(h*h-u*u))
          if(!k)continue
          for(const row of H[i][u])S.push(row)
          w=add(w,logs[i][u],k)
        }
      }
      for(const k of [1,2,3,4])if(!span(S.piv).push(narrow(add(w,T,-k))))qhits++
      qtot++
    }
  }
  assert.deepEqual([qtot,qhits],[192,768])
  console.log('Five triples, nonzero second moment',qtot,qhits)
}
if(degree===11)nextCases()
console.log('PASS degree',degree)
