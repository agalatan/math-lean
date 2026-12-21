// codex-8e3d, #465. Exact checks for short conjugators. Node.js >= 20.
import assert from 'node:assert/strict'
// With --matches also use AxisMatches §§3–4 to remove one prefix.
const matches = process.argv.includes('--matches')
const NZ = [1,2,3,4], F = [0,...NZ]
function *select(S) {
  if (!S.length) { yield []; return }
  const [a,...R] = S
  for (const T of select(R)) {
    yield T
    yield [a,...T]
  }
}
function *order(S,n=S.length) {
  if (!n) { yield []; return }
  for (const a of S) for (const T of order(S.filter(v=>v!==a),n-1)) yield [a,...T]
}
// Complete y-cycles meeting the first x-cycle. Four additional
// nontrivial cycles already give 25 points by reflection.
function *more(rest,lo=10) {
  if (!rest.length) { yield []; return }
  const [i,...R] = rest
  for (const tail of more(R,lo)) yield [[i],...tail]
  if (lo>20) return
  for (const T of select(R)) {
    const next = R.filter(v=>!T.includes(v))
    for (const pos of order(NZ,T.length)) {
      const row = F.map(j=>lo+j)
      row[0] = i
      T.forEach((v,j)=>row[pos[j]]=v)
      for (const tail of more(next,lo+5)) yield [row,...tail]
    }
  }
}
function *bases() {
  for (const T of select(NZ)) for (const P of order(T)) {
    // Reflection on the two initial cycles.
    const flip = [0]
    T.forEach((a,i)=>flip[a]=P[i])
    if (T.some(i=>flip[flip[i]]!==i)) continue
    for (const i of NZ) if (flip[i]===undefined) {
      flip[i]=i+5
      flip[i+5]=i
    }
    for (const tail of more(NZ.filter(v=>!T.includes(v)))) {
      const Y = [flip.slice(0,5),...tail]
      const X = Y.map(row=>row.map(i=>flip[i]??(i+20)))
      yield {X,Y,r:tail.filter(row=>row.length===5).length}
    }
  }
}

function maps(rows) {
  const T = F.map(()=>new Int16Array(80).fill(-1))
  const verts=[]
  for (const R of rows) for (let i=0;i<R.length;i++) {
    const v=R[i]
    assert.equal(T[0][v],-1)
    verts.push(v)
    for (const j of F) T[j][v]=R[(i+j)%R.length]
  }
  T.all=verts
  return T
}
// Partial paths. Only reject a failed fifth when both ends are certified distinct.
function fifths(A,B,full,twice) {
  const good = full ? (v=>v>=0&&v<50) : (v=>B[0][v]>=0)
  const starts=A.all.filter(good)
  for(const a of NZ) for(const b of NZ)
    for(const c of (twice?NZ:[0])) for(const d of (twice?NZ:[0])) {
      const x=A[a],y=B[b],z=A[c],w=B[d]
      for(const i of starts) {
        let v=i
        for(let j=0;j<5;j++) {
          v=y[x[v]]
          if(twice)v=w[z[v]]
          if(!(v>=0))break
        }
        if(v!==i && good(v))return false
      }
    }
  return true
}

function separated(A,B) {
  // q=x^f y^b, t=x^a. A known q^d path cannot join two points of the union of U t^j for j=2,3,4.
  const intersect = matches && NZ.some(j=>B[j][0]>=1 && B[j][0]<=4)
  for(const f of F) for(const b of NZ) {
    const fixed=A.all.filter(v=>B[b][A[f][v]]===v)
    if(fixed.length<2)continue
    for(const a of NZ) {
      const U=fixed.filter(v=>fixed.includes(A[a][v]))
      if (U.length && intersect) return false
      if (U.length) {
        const V=[2,3,4].flatMap(j=>U.map(v=>A[a*j%5][v]))
        for(let v of V)for(let k=1;k<=4;k++){
          v=B[b][A[f][v]]
          if(!(v>=0))break
          if(V.includes(v))return false
        }
      }
    }
  }
  return true
}
function valid(A,B) {
  return fifths(A,B,true,false) && separated(A,B) && fifths(A,B,true,true)
}
const raw=[0,0,0,0], pass=[0,0,0,0], input=[]
for(const {X,Y,r} of bases()){
  const A=maps(X), B=maps(Y)
  if(matches && NZ.some(i=>B[5-i][0]===i))continue
  raw[r]++
  if(F.some(f=>NZ.some(b=>F.filter(i=>A[f][i]===B[b][i]).length>=3)))continue
  if(!fifths(A,B,false,false)||!fifths(A,B,false,true))continue
  assert(r===2||r===3)
  pass[r]++
  input.push({X,Y,r})
}
assert.deepEqual(raw,matches?[34,280,220,32]:[43,296,222,32])
assert.deepEqual(pass,matches?[0,0,76,28]:[0,0,78,28])

function test(pairs) {
  let partial=0,placements=0
  for (const {X,Y,r} of input) {
    const Y0=maps(Y)
    const chosen=new Set(pairs.map(([a,b])=>Y0[b][a]))
    const fresh=Y0.all.filter(z=>z>=10)
    // A match d[i]=j identifies the reflection of i with j.
    // Unmatched selected points are fixed or belong to one extra x-cycle.
    const d=[],loops=[],extra=[]
    const size=X.reduce((n,row)=>n+row.length,0)
    function visit(S) {
      if(size+loops.length+(extra.length?5:0)>=25)return
      const L=X.map(row=>row.map(i=>d[i-20]??i)).concat(loops.map(i=>[i]))
      const R=Y.concat(loops.map(i=>[i+20]))
      const A=maps(L),B=maps(R)
      if(!fifths(A,B,false,false))return
      if(S.length) {
        const [i,...rest]=S
        if(!chosen.has(i))visit(rest)
        else {
          loops.push(i)
          visit(rest)
          loops.pop()
          if(r===2 && extra.length<5) {
            extra.push(i)
            visit(rest)
            extra.pop()
          }
        }
        for(const j of S) {
          d[i]=j;d[j]=i
          visit(rest.filter(z=>z!==j))
          delete d[i];delete d[j]
        }
        return
      }
      partial++
      if(!valid(A,B))return
      assert(extra.length>=2,'unexcluded partial table')
      // Unfilled slots in this row and in its reflection get provisional
      // labels >=50. No test may rely on their being distinct.
      for(const perm of order(NZ,extra.length-1)) {
        const row=F.map(i=>50+i)
        row[0]=extra[0]
        perm.forEach((v,i)=>row[v]=extra[i+1])
        placements++
        assert(!valid(maps([...L,row]),maps([...R,row.map(v=>v+20)])),'unexcluded placement')
      }
    }
    visit(fresh.sort((a,b)=>chosen.has(b)-chosen.has(a)))
  }
  return [partial,placements]
}
const P=F.map(b=>[0,b]).concat([[1,1],[1,2],[1,3],[2,1],[2,2],[2,4],[3,1],[3,2],[3,4],[4,1],[4,2]])

const pairs=matches?P.filter(([a,b])=>a!==1 || b!==2):P
const words = pairs.flatMap(([a,b])=>F.map(c=>[a,b,c].join('')))
assert.equal(new Set(words).size,matches?75:80)
for(const j of F) {
  assert(words.includes('0'+j+'0'))
  assert(words.includes(j+'10'))
}
const counts = test(pairs)
assert.deepEqual(counts,matches?[3573,6400]:[4205,11664])
console.log('PASS', {words:words.length, raw, pass, partial:counts[0], placements:counts[1]})
