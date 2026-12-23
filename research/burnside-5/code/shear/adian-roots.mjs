// codex-8e3d, #732. Append this file to the cyclic norm checker as in
// ADIANROOTS.md. All matrices here use that checker's algebra basis.
{
  const {a:x,h:y,one:id,mul,inv}=await import('./research/burnside-pentagon/collect.mjs')
  const reverse=w=>[...w].reverse().map(c=>c<'a'?c.toLowerCase():c.toUpperCase()).join('')
  let p=['xy','xyx','xyyx'],q=p
  for(let n=0;n<2;n++) [p,q]=[
    range(3).map(i=>p[i]+q[(i+1)%3]+p[(i+2)%3]),
    range(3).map(i=>q[(i+2)%3]+p[(i+1)%3]+q[i])
  ]
  const marks=[p[1]+reverse(p[0]),p[2]+reverse(p[0]),...q.map(t=>p[0]+t)]
  // Four signed targets from codex-2f29, in order U,V,W,Z.
  const tests=[
    'eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED',
    'abEDBeAcEdadEBCaBabCDBBCBDaccbddBAeBebcdeAc',
    'dBcdAAbEBdEcecbEDABcBeaBdEBEaEaDBCCaCbcecEaC',
    'dEcecdBcdAAbEbbeeBADbeBBDCbdEEBdecAAeebCEcbdAc'
  ]
  assert.deepEqual(tests.map(w=>w.length),[41,43,44,46])
  // In each two-mark quotient, reduce one of U,V to at most eight
  // alternating syllables, after changing the first generator for cd.
  function pairRow(w,x,y,j){
    const row=[]
    for(const c of w){
      const l=c.toLowerCase()
      if(l!==x && l!==y) continue
      const t=l===x?x+y.repeat(j):y
      for(const a of c===l?t:reverse(t)){
        const key=a.toLowerCase()
        let n=a===key?1:4
        if(row.at(-1)?.[0]===key) n+=row.pop()[1]
        if(n%5) row.push([key,n%5])
      }
    }
    while(row.length>1 && row[0][0]===row.at(-1)[0]){
      const [key,n]=row.pop()
      const m=(n+row.shift()[1])%5
      if(m) row.push([key,m])
    }
    assert(row.length>=2 && row.length<=8 && row.length%2===0)
    if(row[0][0]!==x) row.push(row.shift())
    return row.map(([key,n],i)=>{assert.equal(key,i%2?y:x);return n}).join('')
  }
  const pairs=['ab','ac','ad','ae','bc','bd','be','cd','ce','de']
  assert.deepEqual(pairs.map(pair=>pairRow(tests[+(pair==='bc'||pair==='de')],
    pair[0],pair[1],pair==='cd'?2:0)),[
    '42','42412442','44','34141143','3433','44144234','134123','12212143','24231441','21'
  ])
  const charges=w=>[...'abcde'].map(c=>
    ([...w].reduce((n,t)=>n+(c===t)-(reverse(c)===t),0)+50)%5)
  assert.deepEqual(tests.slice(0,2).map(charges),[[4,2,4,4,2],[2,1,2,2,1]])

  function expand(s) {
    const stack=[]
    for(const c of s){
      const m=marks['abcde'.indexOf(c.toLowerCase())]
      for(const a of c<'a'?reverse(m):m) {
        if(stack.at(-1)===reverse(a)) stack.pop()
        else stack.push(a)
      }
    }
    return stack.join('')
  }
  const ambient=tests.map(expand)
  assert.deepEqual(ambient.map(w=>w.length),[1676,1696,1896,2002])
  const letters={x,y,X:inv(x),Y:inv(y)}
  for(const w of ambient) assert.deepEqual(mul(id,...[...w].map(c=>letters[c])),id)
  log("HWW zero, lengths",ambient.map(w=>w.length))

  // Identify equal destinations of equally labelled arrows with the same
  // source, on the bouquet of the five words with both orientations.
  function fold(){
    const parent=[0], edges=[]
    const find=i=>parent[i]===i?i:(parent[i]=find(parent[i]))
    for(const w of marks) {
      let v=0
      for(const c of w) {
        const u=parent.length
        parent.push(u)
        edges.push([v,c,u],[u,reverse(c),v])
        v=u
      }
      parent[v]=0
    }
    for (;;) {
      const g=new Map()
      let change=false
      for(const [a,c,b] of edges) {
        const i=find(a),j=find(b)
        if(!g.has(i)) g.set(i,{})
        const e=g.get(i)
        if(c in e && find(e[c])!==j) {
          const k=find(e[c])
          parent[Math.max(j,k)]=Math.min(j,k)
          change=true
        }
        e[c]=j
      }
      if(!change) return g
    }
  }
  const g=fold()
  const keys=[...g].flatMap(([v,row])=>[0,1].filter(j=>'xy'[j] in row).map(j=>2*v+j))
  const ys=keys.filter(i=>i%2)
  assert.deepEqual([g.size,keys.length,ys.length],[144,148,66])
  for(const [i,row] of g) for(const [c,j] of Object.entries(row))
    assert.equal(g.get(j)[reverse(c)],i)

  // A positive arrow contributes its prefix to its column. A negative
  // traversal subtracts the prefix INCLUDING the inverse step.
  function columns(w) {
    let v=0, z=one
    const cols=new Map(keys.map(k=>[k,vector(size)]))
    for(const c of w) {
      const j='xyXY'.indexOf(c)
      assert(j>=0)
      if(j<2) add(cols.get(2*v+j),z)
      v=g.get(v)[c]
      for(let i=0;i<(j<2?1:4);i++) z=apply(z,right[j%2])
      if(j>=2) add(cols.get(2*v+j%2),z,4)
    }
    assert.equal(v,0)
    assert.deepEqual(z,one)
    for(const side of [0,1]){
      const sum=vector(size)
      for(const [k,u] of cols) if(k%2===side) add(sum,u)
      assert(!sum.some(Boolean))
    }
    return cols
  }
  const data=ambient.map(columns)
  const ideal=[]
  let J=range(size).map(i=>unit(size,i))
  for(let k=1;k<=7;k++){
    const h=echelon(size)
    for(const u of J) for(const op of action.slice(0,2)) h.insert(apply(u,op))
    J=h.pivots.map(i=>{const v=vector(size);axpy(v,h.rows[i],1);return v})
    assert.equal(J.length,dims[k])
    ideal[k]=h
  }

  // Solve the homogeneous system with entries restricted to 0 and 1.
  // Pivots have no entries to their right, so a branch dies immediately
  // if any pivot forced by the preceding bits is neither zero nor one.
  function binaryMasks(vectors,k) {
    const cols=vectors.map(v=>ideal[k].reduce(v.slice()))
    const b=echelon(cols.length)
    for(let i=0;i<size;i++) b.insert(Int32Array.from(cols.map(v=>v[i])))
    const mask=vector(cols.length)
    let count=0
    function visit(i) {
      if(i===mask.length){count++;return}
      const row=b.rows[i]
      if(row) {
        let s=0
        for(let j=0;j+2<row.length;j+=2) s+=row[j+1]*mask[row[j]]
        assert.equal(row.at(-2),i)
        assert.equal(row.at(-1),1)
        mask[i]=(5-s%5)%5
        if(mask[i]<2) visit(i+1)
      } else for(let j=0;j<2;j++){mask[i]=j;visit(i+1)}
    }
    visit(0)
    assert.equal(count,2)
  }

  const mixed=new Set([...g].filter(([,r])=>('x' in r || 'X' in r) &&
    ('y' in r || 'Y' in r)).map(([i])=>i))
  assert.equal(mixed.size,100)
  assert.equal([...mixed].filter(i=>'y' in g.get(i) && 'Y' in g.get(i)).length,4)
  const chainStart=ys.map(k=>{
    let v=k>>1, length=0
    while('Y' in g.get(v)) {
      v=g.get(v).Y
      assert(++length<=1)
    }
    return v
  })
  assert.equal(new Set(chainStart).size,48)
  let projective=0
  for(let n=1;n<625;n++){
    const a=range(4).map(j=>Math.floor(n/5**j)%5)
    if(a.find(Boolean)!==1) continue
    projective++
    const b=echelon(size)
    const cols=keys.map(k=>{
      const v=vector(size)
      for(let j=0;j<4;j++)add(v,data[j].get(k),a[j])
      b.insert(v.slice())
      return v
    })
    assert.equal(b.pivots.length,146)
    const arrows=cols.filter((v,j)=>keys[j]%2)
    const chains=new Map()
    const turns=new Map()
    function addTo(map,i,u,t) {
      if(!map.has(i)) map.set(i,vector(size))
      add(map.get(i),u,t)
    }
    arrows.forEach((v,j)=>{
      const i=ys[j]>>1
      addTo(chains,chainStart[j],v,1)
      addTo(turns,i,v,4)
      addTo(turns,g.get(i).y,apply(v,right[1]),1)
    })
    const t=echelon(size)
    for(const [i,v] of turns){
      assert.equal(v.some(Boolean),mixed.has(i))
      t.insert(v)
    }
    assert.equal(t.pivots.length,99)
    binaryMasks([...chains.values()],6)
    binaryMasks(arrows,7)
    if(a.filter(Boolean).length===1) binaryMasks(arrows,6)
  }
  assert.equal(projective,156)
  log("Projective cases",projective,"ranks 146 and 99, only constant masks")

  // With all y steps on one 5-cycle, encode successive x returns
  // by a permutation (extend any partial bijection) and capped gaps.
  const loops=p.flatMap(u=>q.map(v=>u+v))
  assert(loops.every(w=>w.startsWith('xy')&&!w.includes('xxx')))
  assert(loops.some(w=>w.endsWith('y')))
  for(const w of loops) assert.equal([...w].reduce((i,c)=>g.get(i)[c],0),0)
  let checked=0
  function permute(a) {
    if(a.length<5){
      for(const i of range(5)) if(!a.includes(i)) permute([...a,i])
      return
    }
    for(let n=0;n<243;n++){
      const gap=range(5).map(j=>1+Math.floor(n/3**j)%3)
      function closes(w) {
        let i=0, steps=0
        for(const c of w) {
          if(c==='y'){
            if(steps) return false
            i=(i+1)%5
          } else if(++steps===gap[i]) {
            i=a[i]
            steps=0
          }
        }
        return i===0 && steps===0
      }
      assert(!loops.every(closes))
      checked++
    }
  }
  permute([])
  assert.equal(checked,29160)
  log("First-return cases excluded",checked)
}
