// SixteenSix.mjs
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
  function add(a,b,k=1){
    const v=new Uint8Array(a.length)
    const t=mod(k)
    for(let i=0;i<v.length;i++)v[i]=(a[i]+t*b[i])%5
    return v
  }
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
    const q4=[3,4,5].map(i=>[3,4,5].map(j=>{
      const a=multiply(root,gens[i][1])
      return sub(sub(F(multiply(a,gens[j][1])),F(a)),sub(F(multiply(root,gens[j][1])),ref))
    }))
    const h5=[root,multiply(root,gens[1][1]),multiply(root,gens[2][1])].map(a=>gens.filter(([d])=>d===4).map(([,b])=>sub(F(multiply(a,b)),F(a))))
    const h67=linear(5).concat(linear(6))
    return {h5,h67,q4,high:changes(3,6),u:linear(2),v:linear(3),w:linear(4),hot:changes(1,5),cool:changes(2,6),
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
  function choices(m,n,start=0){
    if(n===0)return [[]]
    let res=[]
    for(let i=start;i<=m-n;i++)for(const r of choices(m,n-1,i+1))res.push([i,...r])
    return res
  }
  const tally={}
  function count(key){tally[key]=(tally[key]||0)+1}
  function quotient(v,S) {
    v=v.slice()
    for(let i=0;i<v.length;i++) if(v[i]){
      const row=S.piv.get(i)
      if(!row)continue
      const k=5-v[i]
      for(let j=i;j<v.length;j++)v[j]=(v[j]+k*row[j])%5
    }
    return v
  }
  // Enumerate all coefficient vectors for a linear system, including the full kernel.
  function solve(rhs,vectors){
    const R=span(), ker=[],L=rhs.length,n=vectors.length
    const augment=(v,k)=>{const a=new Uint8Array(L+n);a.set(v);if(k>=0)a[L+k]=1;return a}
    for(const [i,v] of vectors.entries()){
      const a=quotient(augment(v,i),R)
      if(a.slice(0,L).some(x=>x))assert(R.push(a))
      else ker.push(a.slice(L))
    }
    const p=quotient(augment(rhs,-1),R)
    if(p.slice(0,L).some(x=>x))return []
    const out=[p.slice(L).map(v=>mod(-v))]
    for(const v of ker){
      const size=out.length
      for(let k=1;k<5;k++)for(let i=0;i<size;i++)out.push(add(out[i],v,k))
    }
    return out
  }
  for(const z of M.flat()){
    const P=(x,y)=>z.delta(x,y).offset
    const even=(x,y)=>add(P(x,y),P(-x,-y)).map(k=>mod(3*k))
    const third=(x,y)=>sub(sub(P(2*x,2*y),P(x,y)),add(P(x,y),add(even(x,y),even(x,y))))
    z.Qxy11=[even(1,0),sub(sub(even(1,1),even(1,0)),even(0,1)),even(0,1)]
    z.H=[third(1,0),third(0,1)]
    const a=sub(sub(third(1,1),z.H[0]),z.H[1])
    const b=add(sub(third(1,-1),z.H[0]),z.H[1])
    z.H=[z.H[0],sub(a,b).map(k=>mod(3*k)),add(a,b).map(k=>mod(3*k)),z.H[1]]
  }
  function high(t,x,y){
    return t.w.map((v,j)=>add(add(v,sub(t.h5[1][j],v),x),sub(t.h5[2][j],v),y))
  }
  // With six slots in the plain case all four active slots are triples.
  // With seven slots, the last two are horizontal. Every nonhorizontal
  // slot has constant u. At most one is a triple, the others are pairs.
  function last(axes,values,q,free,label){
    const plain=axes.length===6
    const base=axes.flatMap((t,i)=>[
      ...(plain?t.high:t.h67),
      ...(free>=5&&i<5?t.q4[0]:t.q4.flat())
    ])
    const S=basis([...zRows,...base],11)
    const variables=[],Y=[];let freeX,freeM
    let r=goal
    for(const [i,t] of axes.entries()){
      const [a,b,c]=q[i]
      assert(b===0&&c===0)
      let mx=blank,my=blank
      for(let j=0;j<3;j++){
        const V=values[3*i+j]
        const [v,x,y]=t.quartic[j]
        r=add(r,v,-V);r=add(r,t.Qxy11[j],-q[i][j])
        mx=add(mx,x,V);my=add(my,y,V)
      }
      if(!plain&&i<5){
        assert(!a&&i!==free)
        if(free>=5)assert(!values[3*i+1]&&!values[3*i+2])
        if(i>=2)variables.push(mx,my)
        continue
      }
      if(a){
        for(const [_,x,y] of t.quartic)S.push(x)
        S.push(t.H[0])
        const v=add(my,t.H[1],a)
        if(!plain)Y.push(v)
        else S.push(v)
      }else if(i===free){
        Y.push(blank)
        freeM=[mx,my]

      }else{
        if(free>=5)freeX=mx
        else S.push(mx)
        if(!plain)Y.push(my)
        else S.push(my)
      }
    }
    if(plain){
      assert(S.push(r))
      count(label+'.last')
      return
    }
    const wide=freeX?[freeX,...axes[free].H,...axes[free].quartic.flatMap(Q=>Q.slice(1))]:[]
    const B=basis([...wide,...Y,...axes.flatMap((t,i)=>i<2?t.w:t.high)],11,S)
    const sol=solve(quotient(r,B),variables.map(v=>quotient(v,B)))
    count(label+'.sol'+sol.length)
    for(const vec of sol){
      const u=[0,0,0,0,...vec]
      const rows=axes.slice(0,5).flatMap((t,i)=>high(t,u[2*i],u[2*i+1]))
      const H=basis(rows,11,S)
      const R=variables.reduce((v,c,i)=>add(v,c,-vec[i]),r)
      {
        // If a quadruple is free, the two indices encode the other horizontal slot’s common u.
        assert.equal(Y.length,2)
        for(const y0 of digits)for(const y1 of digits){
          const y=[y0,y1]
          if(free>=5){
            const x=y[free-5]
            const i=11-free
            const t=axes[free]
            const E=basis(high(axes[i],x,y[i-5]),11,H)
            const Z=Y.reduce((v,c,i)=>add(v,c,-y[i]),add(R,freeX,-x))
            // First allow arbitrary cubic labels on the quadruple, then impose an affine line.
            if(!basis([...t.high,...wide],11,E).push(Z)){
              count(label+'.freeFine')
              for(const d of ids){
                const A=Number(d<5),B=A?d:1
                const C=t.H.reduce((z,v,j)=>add(z,v,A**(3-j)*B**j),blank)
                const fixed=[C,...t.quartic.map(([v,x,y])=>add(x.map(k=>mod(A*k)),y,B)),
                  ...t.w.map((w,j)=>add(sub(t.h5[1][j],w).map(k=>mod(A*k)),sub(t.h5[2][j],w),B))]
                const G=basis(fixed,11,E)
                for(const c of digits){
                  const X=A?0:c,Y=A?c:0
                  const W=add(add(Z,freeM[0],-X),freeM[1],-Y)
                  assert(basis(high(t,X,Y),11,G).push(W))
                }
              }
            }
            count(label+'.free')
            continue
          }
          const keep=axes.slice(5).flatMap((t,i)=>[
            ...high(t,0,y[i]),...t.w.map((w,j)=>sub(t.h5[1][j],w))
          ])
          const T=Y.reduce((v,c,i)=>add(v,c,-y[i]),R)
          assert(basis(keep,11,H).push(T))
          count(label+'.both')
        }
      }
    }
  }
  // Solve the degree-ten system for quartic means and cubic second moments.
  function batch(axes,label){
    const n=axes.length, L=lengths[10]
    const cold=basis([...zRows,...axes.flatMap(t=>t.cold)],10)
    const project10=v=>quotient(cut(v,10),cold)
    const mixed=axes.map(t=>t.quartic.flatMap(Q=>Q.slice(1).map(project10)))
    const all=basis(mixed.flat(),10)
    const pre=[...axes.flatMap(t=>t.v),...axes.flatMap(t=>t.Qxy11)].map(project10)
    const rhs=project10(goal)
    const obj=quotient(rhs,all)
    const list=pre.map(v=>quotient(v,all))
    // In the full-rank regular case eliminate the 21 quartic columns once.
    // These are units in an auxiliary block following the projected entries.
    let solveRegular
    if(label==='regular'){
      const V=span(), d=3*n
      const augmented=(v,i=-1)=>{
        const w=new Uint8Array(L+d)
        w.set(v)
        if(i>=0)w[L+i]=1
        return w
      }
      for(let j=0;j<d;j++)assert(V.push(augmented(list[j],j)))
      assert([...V.piv.keys()].every(j=>j<L))
      const rem=v=>quotient(augmented(v),V)
      const t=rem(obj), a=list.slice(d).map(v=>rem(v))
      solveRegular=ids=>{
        const cols=ids.slice(d).map(i=>a[i-d])
        return solve(t.slice(0,L),cols.map(v=>v.slice(0,L))).map(c=>{
          const r=cols.reduce((v,col,i)=>add(v,col,-c[i]),t)
          return Uint8Array.from([...r.slice(L).map(x=>mod(-x)),...c])
        })
      }
    }
    const seen=new Set()
    const exc=choices(n,16-2*n)
    for(const exceptional of exc){
      const ids=Array.from({length:3*n},(_,i)=>i)
      for(const i of exceptional)ids.push(3*n+3*i,3*n+3*i+1,3*n+3*i+2)
      const solutions=solveRegular?solveRegular(ids):solve(obj,ids.map(i=>list[i]))
      for(const values of solutions){
        const q=axes.map(()=>[0,0,0])
        for(const [j,i] of exceptional.entries())q[i]=[...values.slice(3*n+3*j,3*n+3*j+3)]
        const key=values.slice(0,3*n).join('')+q.flat().join('')
        if(seen.has(key))continue
        seen.add(key)
        const active=q.map((v,i)=>v.some(x=>x)?i:-1).filter(i=>i>=0)
        count(label+'.u'+active.length)
        if(label==='plain')assert.equal(active.length,4)
        if(label==='regular')assert(active.length>0&&active.every(i=>i>=5))
        // With two extra roots over pairs there is room for a quadruple
        // with zero covariance only if all covariances vanish.
        const possibleFree=active.length?[-1]:[-1,...axes.map((t,i)=>i)]
        const r=rhs.slice()
        for(let i=0;i<ids.length;i++)if(values[i]){
          const v=pre[ids[i]], k=5-values[i]
          for(let j=0;j<L;j++)r[j]=(r[j]+v[j]*k)%5
        }
        for(const free of possibleFree){
          const E=span()
          for(let i=0;i<n;i++){
            if(active.includes(i)||i===free){
              for(const row of mixed[i])E.push(row)
            }else for(let t=0;t<2;t++){
              const v=new Uint8Array(L)
              for(let j=0;j<3;j++)if(values[3*i+j]){
                const row=mixed[i][2*j+t], k=values[3*i+j]
                for(let l=0;l<L;l++)v[l]=(v[l]+row[l]*k)%5
              }
              E.push(v)
            }
          }
          if(E.push(r))continue
          count(label+'.mix'+active.length)
          assert(label!=='regular')
          if(!active.length)assert(free>=5)
          last(axes,values,q,free,label)
        }
      }
    }
  }
  // The ten deficient lists. A nonzero common cubic mean is impossible.
  for(const a of digits)for(const b of digits)if(a<b){
    const axes=M.slice(1).map(z=>z[0]).concat([M[0][a],M[0][b]])
    const K=[1,1,1,1,1,mod(b*inv[b-a]),mod(-a*inv[b-a])]
    {
      const S=basis(axes.flatMap(z=>z.v),8)
      assert.equal(rank(S),15)
      const T=basis(axes.flatMap(z=>z.u),8,S)
      assert.equal(rank(T),27)
      for(let t=0;t<2;t++){
        const sum=axes.reduce((r,z,i)=>add(r,z.u[t],K[i]),blank)
        assert(!span(S.piv).push(cut(sum,8)))
      }
    }
    const Q10=basis([...zRows,...axes.flatMap(t=>t.cool)],10)
    const Q11=basis([...zRows,...axes.flatMap(t=>t.cool)],11)
    for(let j=0;j<25;j++){
      const [x,y]=indices(j,2)
      const changes=axes.map((t,i)=>t.delta(K[i]*x,K[i]*y))
      const residual=changes.reduce((r,z)=>sub(r,z.offset),goal)
      const rows=changes.flatMap(z=>z.rows)
      const R10=basis(rows,10,Q10)
      let R11
      for(const idx of choices(7,2)){
        const T=basis(idx.flatMap(pos=>axes[pos].quadr10),10,R10)
        count('tests')
        if(T.push(cut(residual,10)))continue
        count('pass10')
        if(!R11)R11=basis(rows,11,Q11)
        const S=basis(idx.flatMap(pos=>axes[pos].quadr11),11,R11)
        if(S.push(residual))continue
        count('pass11')
        assert.equal(j,0)
      }
    }
    batch(axes,'special')
  }
  console.log('Special lists',tally)
  function sweep(doubled){
    const others=ids.filter(i=>i!==doubled), m=others.length
    const lines=doubled<0?others:others.concat([doubled,doubled])
    const label=doubled<0?'plain':'split'
    function search(labels,old){
      const i=labels.length
      if(i<lines.length){
        for(const a of i<2?[0]:digits){
          if(i===m+1&&labels[m]>=a)continue
          search([...labels,a],addC(old,M[lines[i]][a].hot))
        }
        return
      }
      count(label+'.all')
      if(span(old.piv).push(cut(goal,10)))return
      count(label+'.hit')
      const axes=labels.map((a,j)=>M[lines[j]][a])
      const S=basis(axes.flatMap(t=>t.v),8)
      assert.equal(rank(S),15)
      const n=rank(basis(axes.flatMap(t=>t.u),8,S))
      count(label+'.rank'+n)
      if(n!==15+2*axes.length){
        assert(doubled===0&&labels.slice(0,5).every(x=>x===0))
        return
      }
      if(doubled<=0)batch(axes,doubled===0?'regular':'plain')
      else{
        const q=basis([...zRows,...axes.flatMap(t=>t.cool)],10)
        for(const exceptional of choices(7,2)){
          count('other.double')
          assert(basis(exceptional.flatMap(j=>axes[j].quadr10),10,q).push(cut(goal,10)))
        }
      }
    }
    search([],basis(zRows,10))
  }
  for(const d of [-1,0,1,2,3,4,5]){
    sweep(d)
    console.log('Completed',d)
  }
  assert.deepEqual(tally,{
    tests:5250,pass10:1134,pass11:150,
    'special.u0':6,'special.u1':500,'special.u2':24,
    'special.mix0':12,'special.mix1':16,'special.mix2':20,
    'special.sol0':12,'special.sol1':36,'special.free':300,
    'special.freeFine':10,'special.both':600,
    'plain.all':625,'plain.hit':4,'plain.rank27':4,'plain.u4':20,
    'plain.mix4':20,'plain.last':20,'split.all':7500,'split.hit':1290,
    'split.rank27':10,'split.rank29':1280,'regular.u1':2080,
    'regular.u2':3120,'other.double':1680
  })
  console.log(tally)
  console.log('PASS for six occupied directions and six or seven zero-weight slots')
}
