// research/burnside-star/moments/Edges.mjs
// codex-2127 · #223. Recoloring signed traversals in arbitrary Schreier graphs.
import assert from 'node:assert/strict'
const w='aabABABaBBabAbABababABBABaBabAABabbabAbbAB'
const mod=x=>(x%5+5)%5
// Use ordinary Magnus generators 1+X, 1+Y. Lowercase strings index monomials.
function magnus(word){
 const f=new Map([['',1]])
 for(const c of word){
  const inv=c<'a', x=c.toLowerCase()
  for (const [s,r] of [...f]) for(let d=1;s.length+d<=5&&(inv||d===1);d++){
   const k=s+x.repeat(d)
   f.set(k,mod((f.get(k)??0)+(inv&&d%2?-1:1)*r))
  }
 }
 return k=>f.get(k)??0
}
const words=['']
for(const s of words)if(s.length<5)words.push(s+'a',s+'b')
function tests(word){
 const f=magnus(word)
 return words.slice(1).map(s=>s.length<5?f(s):mod(f(s)-f([...s].sort().join(''))))
}
// A mask marks a positive a-edge and its inverse traversals, or an entire a-orbit.
// For each c replace the positive label a by c^t a, and A by A c^(-t).
const pos=[...w].flatMap((c,j)=>c.toLowerCase()==='a'?[j]:[])
assert.equal(pos.length,20)
function column(j,c){
 const values=[1,2,3,4].map(t=>{
  const u=w[j]==='a'?c.repeat(t)+'a':'A'+c.toUpperCase().repeat(t)
  return tests(w.slice(0,j)+u+w.slice(j+1))
 })
 // Linear coefficient of a polynomial f of degree <=4 is -sum t^3 f(t).
 return values[0].map((_,i)=>mod(-values.reduce((a,f,t)=>a+(t+1)**3*f[i],0)))
}
const cols=pos.map(j=>[...column(j,'a'),...column(j,'b')])
const piv=[]
function insert(row){
 const v=row.slice()
 for(let j=0;j<v.length;j++)if(v[j]){
  if(!piv[j]){
   piv[j]=v.map(x=>mod(x*[0,1,3,2,4][v[j]]))
   return true
  }
  const b=v[j]
  for(let i=j;i<v.length;i++)v[i]=mod(v[i]-b*piv[j][i])
 }
 return false
}
for(let i=0;i<cols[0].length;i++)insert(cols.map(c=>c[i]))
const rank=()=>piv.filter(Boolean).length
const delta=(x,y)=>pos.map(j=>mod(+(x===j)- +(y===j)))
function replace(word,I,z){
 const inv=[...z].reverse().join('').toUpperCase()
 return [...word].map((c,j)=>I.includes(j)?(c<'a'?inv:z):c).join('')
}
const classes=[
 [0,7,16,25,32],
 [1,10,18,27,35],
 [3,12,20,29,37],
 [5,14,23,30,40],
]
assert.deepEqual(classes.flat().sort((x,y)=>x-y),pos)
function masks(){
 const slots=pos.map((_,i)=>i).filter(i=>!piv[i])
 let binary=0,passed=0
 for(let mask=0;mask<2**slots.length;mask++){
  const v=Array(pos.length).fill(0)
  slots.forEach((s,i)=>v[s]=mask>>i&1)
  for(let i=pos.length-1;i>=0;i--)if(piv[i])
   v[i]=mod(-piv[i].reduce((s,c,j)=>s+c*v[j],0))
  if(v.some(x=>x>1))continue
  binary++
  const I=pos.filter((_,i)=>v[i])
  for(const row of classes)assert(row.every(j=>I.includes(j)===I.includes(row[0])))
  if(!tests(replace(w,I,'')).some(Boolean)){
   passed++
   if(rank()===14)assert(I.length===0||I.length===20)
  }
 }
 return [rank(),binary,passed]
}
const edge=masks()
for(const j of pos)if(pos.includes(j+1))insert(delta(j,j+1))
const orbit=masks()
console.log('Edge and orbit masks: rank, binary, after deletion',edge,orbit)
assert.deepEqual(edge,[12,16,12])
assert.deepEqual(orbit,[14,4,2])
const plus=[8,9,17,26,33,34],minus=[4,13,21,22,38,39]
assert.equal(magnus(replace(w,plus,'a'))('baa'),1)
const middle=magnus(replace(w,plus.concat(minus),'a'))
assert.deepEqual([middle('aaabb'),middle('baaab')],[0,2])

// If a has order five and its traversals are on a five-cycle, enumerate
// b permutations on visited states, naming extra vertices in order of discovery.
const partial=[]
function walk(j,x,b,B){
 if(j===w.length){
  if(x===0)partial.push(b)
  return
 }
 const s=w[j]
 if(s==='a'||s==='A'){
  if(x<5) walk(j+1,(x+(s==='a'?1:4))%5,b,B)
  return
 }
 if(s==='B')[b,B]=[B,b]
 const step=(y,f,h)=>s==='b'?walk(j+1,y,f,h):walk(j+1,y,h,f)
 if(b[x]!==undefined){
  step(b[x],b,B)
  return
 }
 for(let y=0;y<=Math.max(5,b.length,B.length);y++){
  if(B[y]!==undefined)continue
  const f=b.slice(), h=B.slice()
  f[x]=y
  h[y]=x
  step(y,f,h)
 }
}
walk(0,0,[],[])
assert.equal(partial.length,30)
function recolor(b,i){
 let x=0,out=''
 for(const s of w){
  if(s==='a'||s==='A'){
   x=(x+(s==='a'?1:4))%5
   out+=s
  }else{
   if(x===i)out+='A'
   out+=s
   x=s==='b'?b[x]:b.indexOf(x)
   assert(x>=0)
   if(x===i)out+='a'
  }
 }
 assert.equal(x,0)
 return out
}
const survivors=partial.filter(b=>[0,1].every(i=>!tests(recolor(b,i)).some(Boolean)))
assert.deepEqual(survivors,[[0,1,2]])
console.log('Five-cycle partial actions',partial.length,'after conjugations',survivors.length)

// Sharpness in all four groups. Rewrite in the index-five kernel of the a sum.
// There are no a-wraps since each prefix stays within 0..2.
let h=0,u=''
for(const c of w){
 if(c==='a'||c==='A')h+=c==='a'?1:-1
 else u+=c==='b'?'abc'[h]:'ABC'[h]
 assert(h>=0&&h<=2)
}
assert.equal(h,0)
assert.equal(u,'cBABBcbAbcBBABcAbbcbbA')
const f=magnus(u),ternary=['']
for(const s of ternary)if(s.length<4)ternary.push(s+'a',s+'b',s+'c')
assert(ternary.slice(1).every(s=>!f(s)))
console.log('Index-five test vanishes through degree four in three letters.')

// Diagonal test inside D_a. Letters a,b now stand for the two target generators.
const vi=i=>'A'.repeat(i)+'B'.repeat(i)+'A'+'b'.repeat(i)+'a'.repeat(i+1)
const jword=[0,2,4,1,3].map(vi).join('')
const coeff=magnus(jword)
assert(words.slice(1).filter(t=>t.length<5).every(t=>!coeff(t)))
assert.deepEqual([coeff('abbaa'),coeff('aaabb')],[0,4])
console.log('Diagonal word at class five, XYYXX minus XXXYY',mod(coeff('abbaa')-coeff('aaabb')))
