// codex-8e3d, #131. Free reduction, capitals denote inverses.
import assert from 'node:assert/strict';
const flip={a:'A',A:'a',b:'B',B:'b'};
const iv=s=>[...s].reverse().map(c=>flip[c]).join('');
function prod(...args){
  const out=[];
  for(const s of args) for(const c of s){
    if(flip[c]===out.at(-1))out.pop();else out.push(c);
  }
  return out.join('');
}
function cyclic(s){
  while(s.length&&s[0]===flip[s.at(-1)])s=s.slice(1,-1);
  return s;
}
const by=(a,b)=>prod(iv(b),a,b);
const cm=(a,b)=>prod(iv(a),by(a,b));
const W=(m,n)=>cyclic(cm(cm(m,by(m,n)),n));
const a='a', b='b', t=by(a,b), p=prod(iv(t),a);

// The triangular collector is adapted from tools/EdgeTree.mjs.
// These products have no dependence on the coset scan.
import { rows } from '../../tools/hww.mjs'
// Collect g_j g_i = g_i g_j [g_j,g_i] as in EtaCollect.mjs.
// Memoize conjugation on the suffix through g10. The remaining tail is abelian.
const tab = Array.from({length: 35}, () => Array(35).fill([]))
for (const [[j, i], w] of rows) {
  assert(0 < i && i < j && j <= 34 && i <= 10 && w.every(h => j < h && h <= 34))
  tab[j][i] = w
}
const memo = Array.from({length: 11}, () => new Map())
const unit = () => new Uint8Array(35)
function append(v, i) {
  v[i] = (v[i] + 1) % 5
  if (i > 10) return
  let key = 0
  for (let j = i + 1; j <= 10; j++) key = 5 * key + v[j]
  let head = memo[i].get(key)
  if (!head) {
    head = unit()
    for (let j = i + 1; j <= 10; j++) {
      for (let r = 0; r < v[j]; r++) {
        append(head, j)
        for (const h of tab[j][i]) append(head, h)
      }
    }
    memo[i].set(key, head)
  }
  for (let j = 34; j >= 11; j--) {
    for (const h of tab[j][i]) v[h] = (v[h] + v[j]) % 5
    v[j] = (v[j] + head[j]) % 5
  }
  v.set(head.subarray(i+1, 11), i+1)
}
function mul(v, w) {
  const u = v.slice()
  for (let i = 1; i <= 34; i++)
    for (let r = 0; r < w[i]; r++) append(u, i)
  return u
}
const gen = i => { const v = unit(); v[i] = 1; return v }
const inv = v => { const sq = mul(v, v); return mul(sq, sq) }
const conj = (v, t) => mul(mul(inv(t), v), t)
const key = v => v.slice(1).join("")

for (let j = 2; j <= 34; j++) for (let i = 1; i < j; i++) {
  const rhs = mul(gen(i), gen(j))
  for (const h of tab[j][i]) append(rhs, h)
  assert.deepEqual(mul(gen(j), gen(i)), rhs)
}


const value={a:gen(1),b:gen(2),A:inv(gen(1)),B:inv(gen(2))};
const ev=s=>[...s].reduce((u,l)=>mul(u,value[l]),unit());
const power=(v,n)=>Array(n).fill(v).reduce(mul,unit());
const comm=(v,w)=>mul(inv(v),conj(v,w));

// Insert and close the triangular rows under pair commutators.
function pivots(gens){
  const piv=[];
  function insert(v){
    for(let i=1;i<=34;i++)if(v[i]){
      if(!piv[i]){piv[i]=power(v,[0,1,3,2,4][v[i]]);return}
      v=mul(v,power(piv[i],5-v[i]));
    }
    assert.deepEqual(v,unit());
  }
  for(const g of gens)insert(g);
  for(;;){
    const l=piv.filter(Boolean);
    for(let j=1;j<l.length;j++)for(let i=0;i<j;i++)insert(comm(l[j],l[i]));
    if(piv.filter(Boolean).length===l.length)return l;
  }
}

const flag=l=>l.map(v=>v.findIndex(x=>x));

const M=gen(1),N=gen(2);

function normal(gens){
 for(let H=pivots(gens);;){
  const A=pivots([...H,...H.flatMap(x=>[comm(x,M),comm(x,N)])]);
  if(H.length==A.length)return H;H=A;
 }
}

const w=(m,z)=>{let n=conj(m,z);return comm(comm(m,conj(m,n)),n)};
// Use the literal FortyTwo.r(m,m^z) rather than its commutator conjugate.
const r=(m,z)=>{
  const n=conj(m,z), u=inv(m), v=inv(n);
  return [m,v,u,v,u,n,u,n,m,n,m,v].reduce(mul,unit());
};
const terms=(m,z)=>[w(m,z),w(z,m),r(m,z),r(z,m)];
const four=terms(M,N);
// Each lower central subgroup in this range is a full coordinate tail.
const tail=i=>Array.from({length:35-i},(_,j)=>i+j);
let lower=normal([M,N]);
for(const first of [1,3,4,6,9,11,15,19]){
  assert.deepEqual(flag(lower),tail(first));
  lower=normal(lower.flatMap(v=>[comm(v,M),comm(v,N)]));
}
const slice=v=>key(v).slice(14,18);
assert(four.every(v=>key(v).startsWith('0'.repeat(14))));
assert.deepEqual(four.map(slice),['4400','0031','2400','0021']);
assert.deepEqual(flag(normal(four)),tail(15));
console.log('coordinates 15 to 18',four.map(slice));

// Greedily take conjugates, with letter a standing for g1 and b for g2.
const queue=four.map((v,i)=>[v,String(i+1)]);
let basis=[], names=[];
for (const [v,name] of queue){
  const next=pivots([...basis,v]);
  if(next.length===basis.length)continue;
  basis=next;
  names.push(name);
  queue.push([conj(v,M),name+'a'],[conj(v,N),name+'b']);
}
assert.deepEqual(names,'1 2 3 4 1a 1b 2a 2b 3a 3b 4a 4b 1aa 1ab 1ba 1bb 2aa 2ba 2bb 3aa'.split(' '));
assert.deepEqual(flag(basis),tail(15));
console.log('basis',names.join(' '));

// Three adjacent markings. The direct computation of W uses the full
// word, the spelling check uses its cyclic reduction.
for (const [m,z,len] of [[a,t,[64,48]],[p,a,[56,42]],[prod(a,t),a,[56,42]]]){
  const n=by(m,z);
  const u=W(m,n), v=cyclic(prod(m,iv(n),iv(m),iv(n),iv(m),n,iv(m),n,m,n,m,iv(n)));
  assert.deepEqual([u.length,v.length],len);
  assert.deepEqual(w(ev(m),ev(z)),unit());
  assert.deepEqual(r(ev(m),ev(z)),unit());
  assert.deepEqual(ev(u),unit());
  assert.deepEqual(ev(v),unit());
  const x=ev(n), y=mul(x,ev(m)), x1=conj(x,y), x2=conj(x,mul(y,y));
  const matches=[];
  for(let i=1;i<=4;i++)for(let j=1;j<=4;j++)
    if(!comm(x,mul(power(x1,i),power(x2,j))).some(Boolean))matches.push([i,j]);
  assert.deepEqual(matches,[[2,4]]);
  console.log({m,z,len,w:u,r:v,matches});
}

// Shared by the first-edge calculation in edgeLaw.mjs (codex-8e3d, #133).
export {M,N,gen,comm,conj,mul,inv,power,w,r,normal,flag,key,tail};
