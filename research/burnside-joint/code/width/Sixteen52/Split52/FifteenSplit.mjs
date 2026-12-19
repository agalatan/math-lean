// FifteenSplit.mjs
// Work over F_5. Index 1 is the empty word, x and y append bits 0 and 1.
import assert from 'node:assert/strict'
// Adapted from research/burnside-joint/code/Support.mjs at b7f4678.
const degree=11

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

const dirs=['x','yyyxyyy','yxy','yyyyxyyyy','yyxyy','y']
const gens=[]
for(let n=2; n<=degree-4; n++){
  const S=span()
  for(let m=0;m<(1<<(n-2));m++){
    let w=comm('x','y')
    for(let i=0;i<n-2;i++) w=comm(w, m>>i&1?'y':'x')
    const a=series(w,rootCap)
    if(S.push(a.slice(1<<n,2<<n)))gens.push([n-1,a])
  }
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
const d='xYxyXYXy'
const target=series(comm(comm(comm('x',d),d),d),N)
target[1]=0
assert(target.slice(0,1024).every(x=>!x)&&target.some(x=>x))
const rowsByDir=dirs.map(rows)
const zero=rows('')
if(degree===11)checkMultiplicity({
  dirs, gens, span, mod, log5, rowsByDir, zero, target:project(target),
  reference:s=>series(s,rootCap), multiply:(a,b)=>times(a,b,rootCap)
})

function checkMultiplicity({dirs,gens,span,mod,log5,rowsByDir,zero,target,reference,multiply}){
  const ids=[0,1,2,3,4,5], digits=ids.slice(0,5), inv=[0,1,3,2,4]
  const add=(a,b,k=1)=>a.map((x,j)=>mod(x+k*b[j]))
  const sub=(a,b)=>add(a,b,-1)
  const indices=(v,n)=>Array.from({length:n},(_,i)=>Math.floor(v/5**i)%5)
  const cols=span()
  for(const z of [...rowsByDir.flat(),...zero])cols.push(z)
  const base=[...zero]
  // Right conjugating 1+W_{10}+W_{11} by 1+g_1+... adds W_{10}g_1 - g_1 W_{10}.
  for(const i of [0,1]){
    const v=new Uint8Array(target.length)
    for(let j=1024;j<2048;j++){
      const l=j+1024+i*1024-32,r=j*2+i-32
      v[l]=mod(v[l]-target[j-32]);v[r]=mod(v[r]+target[j-32])
    }
    base.push(v)
    cols.push(v)
  }
  cols.push(target)
  const coords=[...cols.piv.keys()].sort((a,b)=>a-b)
  const lengths=Array.from({length:12},(_,d)=>coords.filter(j=>j+32<(2<<d)).length)
  const cut=(v,d)=>v.slice(0,lengths[d])
  const project=(v)=>Uint8Array.from(coords,j=>v[j])
  const zRows=base.map(project), goal=project(target)
  const blank=new Uint8Array(goal.length)
  const basis=(rows,d,init)=>{const S=span(init?.piv);for(const v of rows)S.push(cut(v,d));return S}
  const rank=S=>S.piv.size
  assert.equal(coords.length,382)
  console.log('projection',coords.length)
  const roots=dirs.map(s=>{
    let a=reference(s)
    return digits.map(()=>{
      const val=a
      a=multiply(a,gens[0][1])
      return val
    })
  })
  // Each M[i][a] fixes line i and quadratic label a.
  function setup(root){
    const F=b=>project(log5(b))
    const ref=F(root)
    const linear=k=>gens.filter(([d])=>d===k).map(([,b])=>sub(F(multiply(root,b)),ref))
    function changes(keep,budget){
      const S=span()
      function visit(a,prefix,k,left){
        if(k>1 && gens[k-1][0]>keep)S.push(sub(F(a),F(prefix)))
        for(let j=k;j<gens.length;j++){
          const [d,b]=gens[j]
          let v=a
          for(let e=1;e<=4&&d*e<=left;e++){
            v=multiply(v,b)
            visit(v,d<=keep?v:prefix,j+1,left-d*e)
          }
        }
      }
      visit(root,root,1,budget)
      return [...S.piv.values()]
    }
    const grid={}
    function P(x,y){
      const k=mod(x)+5*mod(y)
      if(!grid[k]){
        let a=root
        for(let i=0;i<mod(x);i++)a=multiply(a,gens[1][1])
        for(let i=0;i<mod(y);i++)a=multiply(a,gens[2][1])
        grid[k]=sub(F(a),ref)
      }
      return grid[k]
    }
    // A prescribed weighted cubic difference vector (x,y) gives
    // this offset plus the span of all translates minus the offset.
    const delta=(x,y)=>{
      const offset=P(x,y)
      const rows=[]
      for(let j=0;j<25;j++){
        const [u,v]=indices(j,2)
        rows.push(sub(sub(P(u+x,v+y),P(u,v)),offset))
      }
      return {offset,rows}
    }
    // At degree 10, fixed cubic labels and a quartic difference v
    // leave only two mixed columns for the common cubic coordinates.
    function quartic(){
      return gens.filter(([d])=>d===3).map(([,b])=>[
        sub(F(multiply(root,b)),ref),
        ...[1,2].map(j=>{
          const a=multiply(root,gens[j][1])
          return sub(sub(F(multiply(a,b)),F(a)),sub(F(multiply(root,b)),ref))
        })
      ])
    }
    return {u:linear(2),v:linear(3),w:linear(4),hot:changes(1,5),cool:changes(2,6),
      cold:changes(3,5),delta,quartic:quartic(),ref}
  }
  const M=roots.map(r=>r.map(setup))
  // Allow nonlinear cubic-only terms on the triple axes.
  for(const s of M.flat()){
    s.Q= [...s.delta(1,0).rows,...s.delta(0,1).rows]
    s.quadr10=[...basis(s.Q,10).piv.values()]
    s.quadr11=[...basis(s.Q,11).piv.values()]
    assert.equal(s.quadr10.length,3)
    assert.equal(s.quadr11.length,7)
  }
  const addC=(S,rows,d=10)=>basis(rows,d,S)
  function sweep(dbl,abs){
    const others=ids.filter(i=>i!==dbl&&i!==abs), m=others.length
    const lines=others.concat([dbl,dbl])
    const stats={}
    const remain=[]
    let count=0,first=0
    function search(labels,old){
      const i=labels.length
      if(i<m+2){
        for(const a of i<2?[0]:digits){
          if(i===m+1&&labels[m]>=a)continue
          search([...labels,a],addC(old,M[lines[i]][a].hot))
        }
        return
      }
      count++
      if(span(old.piv).push(cut(goal,10)))return
      first++
      const axes=labels.map((a,j)=>M[lines[j]][a])
      const S=basis(axes.flatMap(t=>t.v),8)
      assert.equal(rank(S),15)
      const n=rank(basis(axes.flatMap(t=>t.u),8,S))
      const q=basis([...zRows,...axes.flatMap(t=>t.cool)],10)
      for(let pos=0;pos<m;pos++){
        const triples=others.map((l,i)=>i).filter(i=>m===5?i===pos:i!==pos)
        const U=basis(triples.flatMap(j=>axes[j].quadr10),10,q)
        const miss=U.push(cut(goal,10))
        const key=[n,miss]
        stats[key]=(stats[key]??0)+1
        if(n===15+2*(m+2)&&miss)continue
        remain.push({labels,triples})
      }
    }
    search([],basis(zRows,10))
    if(abs===-1)console.log('double',dbl,abs,stats,remain.length)
    return {remain,count,first}
  }
  let countFive=0, firstFive=0, countSix=0, firstSix=0, leftSix=0
  for(const d of ids){
    for(const a of ids)if(a!==d){
      const {count,first,remain}=sweep(d,a)
      countFive+=count;firstFive+=first
      assert.equal(count,250)
      assert.equal(remain.length,0)
    }
    const {count,first,remain}=sweep(d,-1)
    countSix+=count;firstSix+=first;leftSix+=remain.length
    assert.deepEqual([count,first,remain.length],d===0?[1250,1210,50]:[1250,16,0])
    for(const {labels} of remain)assert(labels.slice(0,5).every(x=>x===0))
    console.log('Finished doubled direction',d)
  }
  console.log({countFive,firstFive,countSix,firstSix,leftSix})
  let cubicTests=0, qTest=0, survivor10=0, survivor11=0
  for(const a of digits)for(const b of digits)if(a<b){
    const axes=M.slice(1).map(z=>z[0]).concat([M[0][a],M[0][b]])
    const K=[1,1,1,1,1,mod(b*inv[b-a]),mod(-a*inv[b-a])]
    // Rank checks on the analogous homogeneous constraints.
    for(const [d,lower,higher,n] of [[8,'u','v',15],[9,'v','w',30]]){
      const S=basis(axes.flatMap(z=>z[higher]),d)
      assert.equal(rank(S),n)
      const T=basis(axes.flatMap(z=>z[lower]),d,S)
      assert.equal(rank(T),n+6*(d-6))
      for(let t=0;t<d-6;t++){
        const sum=axes.reduce((r,z,i)=>add(r,z[lower][t],K[i]),blank)
        assert(!span(S.piv).push(cut(sum,d)))
      }
      if(d===9&&a)for(const pos of digits){
        const R=basis(axes[pos].quadr11,9,T)
        assert.equal(rank(R),51)
      }
    }
    const Q10=basis([...zRows,...axes.flatMap(t=>t.cool)],10)
    const Q11=basis([...zRows,...axes.flatMap(t=>t.cool)],11)
    const V=basis([...zRows,...axes.flatMap(t=>t.cold)],10)
    for(let j=0;j<25;j++){
      const [x,y]=indices(j,2)
      const changes=axes.map((t,i)=>t.delta(K[i]*x,K[i]*y))
      const residual=changes.reduce((r,z)=>sub(r,z.offset),goal)
      const rows=changes.flatMap(z=>z.rows)
      const R10=basis(rows,10,Q10)
      let R11
      for(const pos of digits){
        const T=basis(axes[pos].quadr10,10,R10)
        cubicTests++
        if(T.push(cut(residual,10)))continue
        survivor10++
        if(!R11)R11=basis(rows,11,Q11)
        const S=basis(axes[pos].quadr11,11,R11)
        if(S.push(residual))continue
        survivor11++
        assert(j===0&&a>0)
      }
    }
    if(!a)continue
    for(let m=0;m<125;m++){
      const v=indices(m,3), R=span(V.piv)
      let r=cut(goal,10)
      for(const [i,t] of axes.entries()){
        for(let l=0;l<3;l++){
          const sum=t.quartic.reduce((u,z,j)=>add(u,z[l],v[j]*K[i]),blank)
          if(l===0)r=sub(r,cut(sum,10))
          else R.push(cut(sum,10))
        }
      }
      assert(R.push(r))
      qTest++
    }
  }
  assert.deepEqual([cubicTests,survivor10,survivor11,qTest],[1250,150,30,750])
  console.log({cubicTests,survivor10,survivor11,qTest})
  console.log('All split cases excluded')
}
