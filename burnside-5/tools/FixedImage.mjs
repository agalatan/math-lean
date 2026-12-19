// burnside-5/tools/FixedImage.mjs
import assert from "node:assert/strict"
import { rows } from "./hww.mjs"
const table=Array.from({length:35},()=>Array(35).fill([]))
for(const [[j,i],w] of rows)table[j][i]=w
function append(v,i){
  v[i]=(v[i]+1)%5
  let j=i+1
  while(j<=34&&(!v[j]||!table[j][i].length))j++
  if(j>34)return
  const t=v.slice()
  v.fill(0,j)
  for(;j<=34;j++)for(let r=0;r<t[j];r++){
    append(v,j)
    for(const z of table[j][i])append(v,z)
  }
}
function mul(...vs){
  const u=new Uint8Array(35),w=[]
  for(const v of vs)for(const i of v)append(u,i)
  for(let j=1;j<=34;j++)for(let i=0;i<u[j];i++)w.push(j)
  return w
}
const pow=(u,n)=>mul(...Array(n).fill(u)),inv=u=>pow(u,4)
const comm=(u,v)=>mul(inv(u),inv(v),u,v)

// Each generator past the first two is a bracket of earlier ones. This
// gives the substitution matrices without any search through the group.
function sub(y,x){
  const arr=[[],y,x]
  for(let j=3;j<=34;j++){
    const [[p,q]]=rows.find(([,w])=>w.length===1&&w[0]===j)
    assert(p<j&&q<j)
    arr.push(comm(arr[p],arr[q]))
  }
  return w=>mul(...w.map(i=>arr[i]))
}
const x=[2],y=[1],coord=(w,j)=>w.filter(k=>j===k).length
const C=[[11,24,24,24,24,30,30,30,30],[16,33,33,33],[23],[25],
  [26,31,31,31,33,33,33,33],[29],[32],[34]]
const combination=(vectors,coeff)=>mul(...vectors.map((v,i)=>pow(v,+coeff[i])))
const echelon=["14030303","01040413","00100323","00010140",
  "00001002","00000132","00000012","00000001"]
for(let i=0;i<8;i++){
  assert.equal(echelon[i].indexOf("1"),i)
  assert(echelon[i].startsWith("0".repeat(i)))
}
// Reorder the eigenvectors as in FixedImage.lean.
const V=[0,1,4,2,3,5,6,7].map(i=>combination(C,echelon[i]))
for(const w of V) assert.deepEqual(comm(w,y),[])
const D=sub(y,pow(x,2)), U=sub(y,mul(x,y)), P=sub(y,mul(x,[5]))
const shear=["00000000","00011010","00022020","00000000",
             "00020020","00000000","00000000","00000000"]
const change=["00011211","00003030","00000003","00000000",
              "00000012","00000000","00000000","00000000"]
for(const [i,v] of V.entries()){
  assert.deepEqual(D(v),pow(v,[4,3,2,3,1,1,2,4][i]))
  assert.deepEqual(mul(inv(v),U(v)),combination(V,shear[i]))
  assert.deepEqual(mul(inv(v),P(v)),combination(V,change[i]))
}

// On the abelian tail, normal generation is linear closure under the two
// commutator operators. Pivot reduction has no interactions with earlier rows.
function remainder(w,pivots){
  for(const p of pivots) if(p) {
    for(let i=0;i<4&&coord(w,p[0]);i++) w=mul(w,p)
    assert.equal(coord(w,p[0]),0)
  }
  return w
}
function span(seeds){
  const pivots=Array(35).fill(null), queue=seeds.slice()
  while(queue.length){
    const w=remainder(queue.pop(),pivots)
    if(!w.length)continue
    assert(w[0]>=11)
    pivots[w[0]]=w
    queue.push(comm(w,x),comm(w,y))
  }
  return pivots.filter(Boolean)
}
const small=span([V[0],V[3],V[4],V[5],V[6],V[7]])
for(const w of small) assert.equal(coord(w,26),0)
for(let i=9;i<=34;i++)assert.equal(coord(comm([i],y),26),0)
const z=comm([6],y)
assert.equal(coord(z,26),2)
const normal=span([z])
assert.equal(normal.length,13)
const derived=span([comm(z,x),comm(z,y)])
assert.equal(derived.length,12)
for(const v of V.slice(3))assert.deepEqual(remainder(v,derived),[])
const d=comm([6],mul(inv(y),[4]))
assert.deepEqual(mul(d,[3,4],z),[3,4])
assert.deepEqual([11,16,26].map(j=>coord(d,j)),[2,2,3])

// The inverse image of the normal closure of the finite fixed space.
const J=[11,15,16,19,20,21,23,24,25,26,27,29,30,31,32,33,34]
const star=sub(y,inv(x))
const basis=span([z,star(z)])
assert.deepEqual(basis.map(v=>v[0]),J)
assert(basis.every(v=>v.every(i=>J.includes(i))))
for(const w of V)assert.deepEqual(remainder(w,basis),[])
function lambda(w){
  assert(w.every(i=>J.includes(i)))
  return [coord(w,11),(coord(w,16)+2*coord(w,15))%5]
}
const brackets=J.flatMap(j=>[table[j][1],table[j][2]])
for(const w of brackets)assert.deepEqual(lambda(w),[0,0])
assert.equal(span(brackets).length,15)
assert.deepEqual([C[0],C[1]].map(lambda),[[1,0],[0,1]])
assert.deepEqual([z,star(z)].map(lambda),[[3,3],[3,1]])
console.log("Fixed space, substitutions and normal closures verified.")
