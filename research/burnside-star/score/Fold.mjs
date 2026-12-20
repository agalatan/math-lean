// codex-2f29. Exact unit-phase tests for both markings on F(a,b).
// No HWW input. Run with Node 20. The default checks radii 0 through 7.
import assert from 'node:assert/strict'
const inv=w=>[...w].reverse().map(c=>'ABab'['abAB'.indexOf(c)]).join('')
const ab='abAB'
const v=Array.from({length:5},(_,i)=>
  inv('Aba').repeat(i)+'B'.repeat(i)+'abA'+'b'.repeat(i)+'B'+'Aba'.repeat(i+1))
const letters=[]
for(let j=0;j<3;j++)for(let i=0;i<5;i++)
  letters.push([v[0].repeat(i)+v[j+1]+inv(v[0]).repeat(i), i*[1,0,-1][j],i*[0,1,-1][j]])
// The 2-digit potentials are exponents of zeta for the two markings.
// Each vertex represents a vector, with value zeta^offset times its parent.
const add=(a,b)=>((a%5+b%5)%5)+5*((Math.floor(a/5)+Math.floor(b/5))%5)
const neg=a=>(5-a%5)%5+5*((5-Math.floor(a/5))%5)
const pair=(u,w)=>(u+5)%5+5*((w+5)%5)
class Fold {
  constructor(){
    this.parent=[]
    this.offset=[]
    this.size=[]
    this.edge=[]
    this.vertex()
    this.classes=1
  }
  vertex(){
    const n=this.parent.length
    this.parent.push(n)
    this.size.push(1)
    this.offset.push(0)
    this.edge.push([-1,-1,-1,-1])
    return n
  }
  find(i){
    const j=this.parent[i]
    if(j===i)return i
    this.parent[i]=this.find(j)
    this.offset[i]=add(this.offset[i],this.offset[j])
    return this.parent[i]
  }
  // An edge entry 25*j+u represents zeta^u times the vector at j.
  // Force vertex i = zeta^delta * vertex j. Propagate both labels and inverses.
  join(i,j,delta){
    const work=[[i,j,delta]]
    while(work.length){
      const [x,y,a]=work.pop()
      let s=this.find(x),t=this.find(y)
      let b=add(add(a,this.offset[y]),neg(this.offset[x]))
      if(s===t){
        assert.equal(b,0,'incompatible phases')
        continue
      }
      if(this.size[s]>this.size[t]){[s,t]=[t,s]; b=neg(b)}
      this.parent[s]=t
      this.offset[s]=b
      this.size[t]+=this.size[s]
      this.classes--
      for(let k=0;k<4;k++){
        const left=this.edge[s][k],right=this.edge[t][k]
        if(left===-1)continue
        const base=Math.floor(left/25)
        if(right===-1)this.edge[t][k]=25*base+add(left%25,neg(b))
        else work.push([base,Math.floor(right/25),add(add(b,right%25),neg(left%25))])
      }
    }
  }
  walk(w,create){
    let x=0,a=0
    for(let i=w.length-1;i>=0;i--){
      const k=ab.indexOf(w[i])
      const s=this.find(x)
      a=add(a,this.offset[x])
      let edge=this.edge[s][k]
      if(edge===-1){
        assert(create)
        const y=this.vertex()
        this.classes++
        this.edge[s][k]=edge=25*y
        this.edge[y][(k+2)%4]=25*s
      }
      x=Math.floor(edge/25)
      a=add(a,edge%25)
    }
    const s=this.find(x)
    return [s,add(a,this.offset[x])]
  }
  impose(w,a){
    const [s,b]=this.walk(w,true)
    this.join(s,0,add(a,neg(b)))
  }
  verify(w,a){
    const [s,b]=this.walk(w,false)
    assert.equal(s,this.find(0))
    assert.equal(b,add(a,this.offset[0]))
  }
}
function* words(n,w=''){
  if(!n){yield w;return}
  for(const a of ab)if(w.at(-1)!==inv(a))yield* words(n-1,w+a)
}
function checkGraph(F){
  let count=0
  for(let i=0;i<F.parent.length;i++){
    if(F.find(i)!==i)continue
    count++
    for(let k=0;k<4;k++){
      const e=F.edge[i][k]
      if(e===-1)continue
      const x=Math.floor(e/25),t=F.find(x)
      const r=F.edge[t][(k+2)%4]
      assert(r>=0)
      const y=Math.floor(r/25)
      assert.equal(F.find(y),i)
      assert.equal(add(add(e%25,r%25),add(F.offset[x],F.offset[y])),0)
    }
  }
  assert.equal(count,F.classes)
}
const stop=Number(process.argv[2]??7)
assert(Number.isInteger(stop)&&stop>=0)
const G=new Fold()
for(const [w,u,t] of letters)G.impose(w,pair(u,t))
let roots=0
for(let n=0;n<=stop;n++){
  for(const w of words(n)){
    G.impose(w.repeat(5),0)
    roots++
  }
  assert.equal(roots,2*3**n-1)
  checkGraph(G)
  for(const [w,u,t] of letters)G.verify(w,pair(u,t))
  let verified=0
  for(let j=0;j<=n;j++)for(const w of words(j)){
    G.verify(w.repeat(5),0)
    verified++
  }
  assert.equal(roots,verified)
  console.log({n,roots,dimension:G.classes})
}
console.log('Both exact markings verified at the stated finite stages.')
