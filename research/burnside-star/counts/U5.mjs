// research/burnside-star/counts/U5.mjs
// codex-2127 · task #208 · upper bounds on graded layers, as in ../lifts/LiftDepth.mjs
import assert from 'node:assert/strict'
const k=x=>(x%5+5)%5
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const unit=(n,i)=>seq(n,j=>+(i===j))
const add=(x,y,n=1)=>x.map((a,i)=>k(a+n*y[i]))
class Span{
  piv=[]
  reduce(a){
    for(let i=0;i<a.length;i++)if(a[i]&&this.piv[i])a=add(a,this.piv[i],-a[i])
    return a
  }
  insert(row){
    const a=this.reduce(row),i=a.findIndex(Boolean)
    if(i!==-1)this.piv[i]=a.map(x=>k(x*[0,1,3,2,4][a[i]]))
  }
  get rank(){return this.piv.filter(Boolean).length}
}
const pair=(u,w)=>u.word+':'+w.word
const plus=(u,v,n=1)=>{
  assert.equal(u.d,v.d)
  return {d:u.d,row:add(u.row,v.row,n)}
}
function bound(j,q,small){
  const L=[[],['x','y'].map((word,i)=>({word,d:1,row:unit(2,i)}))]
  const [x,y]=L[1],X=plus(x,y,j),table=new Map(),C=[[],[],[]]
  let r
  const dims=[],cok=[]
  for(let n=2;n<=13;n++){
    const prev=L[n-1],raw=2*prev.length,I=new Span()
    // Coordinates at the new degree are [x,prev] followed by [y,prev].
    function br(a,b){
      const d=a.d+b.d
      if(a.word&&b.word){
        const id=pair(a,b)
        if(!table.has(id)){
          assert.equal(d,n)
          const z=a.d===1
            ? {d,row:unit(raw,(a===x?0:prev.length)+prev.indexOf(b))}
            : plus(br(a.first,br(a.rest,b)),br(a.rest,br(a.first,b)),-1)
          table.set(id,z)
        }
        return table.get(id)
      }
      let z={d,row:unit(d===n?raw:L[d].length,-1)}
      for(const [i,p] of a.row.entries())if(p)
        for(const [l,q] of b.row.entries())if(q)z=plus(z,br(L[a.d][i],L[b.d][l]),p*q)
      return z
    }
    const nest=(...v)=>v.reduceRight((b,a)=>br(a,b))
    const rel=a=>{assert.equal(a.d,n);I.insert(a.row)}
    const pairs=[]
    for(let a=1;a<n;a++)for(const u of L[a])for(const v of L[n-a]){
      pairs.push([u,v])
      rel(plus(br(u,v),br(v,u)))
    }
    for(let a=1;3*a<=n;a++)for(let b=a;2*b<=n-a;b++)
      for(const u of L[a])for(const v of L[b])for(const w of L[n-a-b])
        rel(plus(plus(nest(u,v,w),nest(v,w,u)),nest(w,u,v)))
    if(n>=6){
      for(const z of [y,...seq(5,i=>plus(x,y,i))])
        for(const w of L[n-5])rel(nest(z,z,z,z,z,w))
      for(const w of L[n-4])rel(nest(x,x,x,x,w))
    }
    if(n===6&&small){
      const sum=plus(nest(r,y,y,r),nest(r,x,y,r),2)
      rel(plus(plus(sum,nest(r,x,x,r),-1),br(br(y,r),br(x,r)),-1))
    }
    for(let a=3;2*a<=n;a++)for(const u of C[a])for(const v of C[n-a])rel(br(u,v))
    const free=seq(raw,i=>i).filter(i=>!I.piv[i])
    L[n]=free.map((col,i)=>{
      const first=col<prev.length?x:y,rest=prev[col%prev.length]
      return {word:first.word+rest.word,first,rest,d:n,row:unit(free.length,i)}
    })
    for(const [u,v] of pairs){
      const id=pair(u,v),row=I.reduce(table.get(id).row)
      table.set(id,{d:n,row:free.map(i=>row[i])})
    }
    if(n===2)r=br(y,x)
    if(n===3)C[n]=q>=1?[br(X,r)]:L[n]
    if(n===4)C[n]=q>=2?[nest(x,X,r),nest(y,X,r)]:L[n]
    if(n>=5)C[n]=L[n]
    if(n>=7){
      const J=new Span(),D=i=>i===q+2?C[i]:L[i]
      for(const a of D(n-1))J.insert(br(X,a).row)
      for(let d=2;d<n-1;d++)for(const a of D(d))for(const b of D(n-d))J.insert(br(a,b).row)
      dims.push(free.length)
      cok.push(free.length-J.rank)
      if(n===7){
        const b=br(x,r)
        J.insert(nest(b,b,X).row)
      }
      assert.equal(J.rank,free.length)
    }
    if(!free.length)break
  }
  const expected=small?[[0],[2,0],[3,j===2?1:2,0]]:[[2,2,1,1,0],[4,3,3,2,0],[5,5,5,5,2,1,0]]
  assert.deepEqual(dims,expected[q])
  assert.deepEqual(cok,dims.map((_,i)=>+(!i&&!small&&q===1)))
  console.log({j,q,small,dims,cok})
}
for(const j of [2,3])for(const q of [0,1,2])for(const small of [false,true])bound(j,q,small)
