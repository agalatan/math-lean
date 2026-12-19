// checks/InnerTransport.mjs
import assert from 'node:assert/strict';
import {readFileSync} from "node:fs";const table=JSON.parse(readFileSync(new URL("./HWW.json",import.meta.url)))
const rel = Array.from({length: 35}, () => Array(35));
for (const [[i, j], tail] of table) rel[i][j] = tail;
const zero = () => Array(35).fill(0);
const e = i => { const v = zero(); v[i] = 1; return v; };
const all = Array.from({length: 35}, (_, i) => i);

function append(a, i) {
  a[i] = (a[i] + 1) % 5;
  let j = i + 1;
  while (j <= 34 && (!a[j] || !rel[j][i])) ++j;
  if (j === 35) return;
  const tail = a.slice(j);
  a.fill(0, j);
  for (let k = j; k <= 34; ++k)
    for (let n = tail[k-j]; n > 0; --n) {
      append(a, k);
      if (rel[k][i]) for (const t of rel[k][i]) append(a, t);
    }
}
function mul(a, b) {
  const v = a.slice();
  for (let i = 1; i <= 34; ++i)
    for (let k = b[i]; k > 0; --k) append(v, i);
  return v;
}
const inv = a => { const v = mul(a, a); return mul(v, v); };
const comm = (a, b) => mul(inv(mul(b, a)), mul(a, b));
const conj = (a, b) => mul(inv(b), mul(a, b));
// Insert a word using its first nonzero coordinate. Closing all row
// commutators gives a subgroup with unique ordered row expressions.
function closure(words,normalizers=[]){
  const pivots=new Map();
  function insert(v){
    for(let i=1;i<=34;i++) if(v[i]){
      if(!pivots.has(i)){
        pivots.set(i,v);
        return;
      }
      while(v[i]) v=mul(v,pivots.get(i));
    }
  }
  words.forEach(insert);
  for(;;){
    const rows=[...pivots.values()];
    for(const x of rows)for(const y of [...rows,...normalizers])insert(comm(x,y));
    if(pivots.size===rows.length)return rows;
  }
}
function ranks(gens){
  const ranks=[];
  let rows=closure(gens);
  while(rows.length){
    const next=closure(rows.flatMap(x=>gens.map(y=>comm(x,y))),gens);
    ranks.push(rows.length-next.length);
    rows=next;
  }
  return ranks;
}
const I=[0,1,2,3,4],mult=(...words)=>words.reduce(mul,zero())
const power=(w,n)=>Array.from({length:(n%5+5)%5}).reduce(z=>mul(z,w),zero())
const [b,c,d,t,a]=I.map(i=>conj(e(2),power(e(1),i)))
const v=I.map(i=>mult(power(c,-i),power(b,-i),a,power(b,i-1),power(c,i+1)))
// t denotes the last letter of the row a,b,c,d,e.
const q=inv(mult(b,d,b,t))
const k=inv(t)
assert.deepEqual(q,conj(v[0],inv(c)))
assert.deepEqual(conj(q,k),conj(v[1],inv(c)))
const image=I.map(i=>conj(q,power(k,i)))
assert.deepEqual(ranks(image),[4,4,3,1])
assert.deepEqual(ranks(v),[4,3,4,1])
const words=['aBAAcdCEADCaD','aBBCBBdcEBAeD','aBcAeedeeCDbe','aBcaDCaECCDcda','aCBEaaDEDeCdca','aCBaCEaCDcEcae','aBBeeBCAeBceeB','aBCecBEbEAbAea']
const delta=[1,2,2,4,1,2,3,4]
function values(row){
  const u=[...row,...row.map(inv)]
  return words.map(w=>[...w].reduce((z,x)=>mul(z,u['abcdeABCDE'.indexOf(x)]),zero()))
}
for(const w of values(v)) assert.deepEqual(w,zero())
// C_R(q) in weight >=6, obtained by elimination on [h,q].
const ker=[], piv=[]
for(let i=34;i>=11;--i){
  let h=e(i),r=comm(h,q)
  while(r.some(Boolean)){
    const j=r.findIndex(x=>x)
    if(!piv[j]){piv[j]=h;break}
    h=mul(h,piv[j]);r=comm(h,q)
  }
  if(!r.some(Boolean))ker.push(h)
}
assert.equal(ker.length,8)
assert.equal(closure(ker).length,8)
console.log('centralizer pivots',ker.map(h=>h.findIndex(x=>x)))
const vectors=[[2,3,0],[3,0,4],[1,1,1],[1,1,1],[3,0,4]]
for(const j of I){
  const z=mult(...[28,33,34].map((t,i)=>power(e(t),vectors[j][i])))
  const expected=delta.map(a=>power(z,a))
  assert.deepEqual(comm(z,q),zero())
  assert.deepEqual(comm(z,t),zero())
  for(const h of [zero(),...ker]){
    const transport=mult(power(q,j),h,k)
    const row=[q]
    for(let i=1;i<5;i++) row.push(conj(row[i-1],transport))
    assert.deepEqual(row[1],image[1])
    assert.deepEqual(values(row),expected)
  }
  console.log('transport',j,'defect',vectors[j])
}
// The two normal subgroups have equal orders and one contains the other.
const ambient=[e(1),e(2)]
const n1=closure([comm(v[0],v[1])],ambient)
const n2=closure(v.flatMap(a=>v.map(b=>comm(a,b))),ambient)
assert.equal(n1.length,21)
assert.equal(n2.length,21)
assert.equal(closure([...n2,...v]).length,24)
console.log('quotient log-order',34-n2.length,'orbit log-order',24-n2.length)
// Descending cancellation in the full coordinate series bounds the centralizer.
const P=[],C=[];
for(let i=34;i>=1;--i){
  let h=e(i),r=comm(h,q);
  while(r.some(Boolean)){
    const j=r.findIndex(x=>x);
    if(!P[j]){P[j]=h;break}
    h=mul(h,P[j]);r=comm(h,q)
  }
  if(!r.some(Boolean))C.push(h)
}
assert.equal(C.length,9)
assert.equal(closure([...ker,q]).length,9);
for(const a of C)for(const b of C)assert.deepEqual(comm(a,b),zero());
console.log('centralizer log order',C.length)
