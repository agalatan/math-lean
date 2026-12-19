// Burnside-Collision/Pair.mjs
// Finite checks relative to the Havas–Wall–Wamsley presentation, g1=x, g2=y.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';

const rules = JSON.parse(readFileSync(new URL('HWW.json', import.meta.url), 'utf8'));
const comm = Array.from({length:35}, () => Array(35).fill([]));
for (const [[j,i],w] of rules) comm[j][i] = w;

function append(v,i) {
  v[i]=(v[i]+1)%5;
  let j=i+1;
  while (j<=34 && (!v[j] || !comm[j][i].length)) j++;
  if (j>34) return;
  const old=v.slice();
  v.fill(0,j);
  for (;j<=34;j++) for(let n=0;n<old[j];n++) {
    append(v,j);
    for(const k of comm[j][i]) append(v,k);
  }
}
function mul(...words) {
  const v=new Uint8Array(35),w=[];
  for(const a of words) for(const i of a) append(v,i);
  for(let i=1;i<=34;i++) for(let k=0;k<v[i];k++) w.push(i);
  return w;
}
const sq=a=>mul(a,a), cube=a=>mul(a,a,a), inv=a=>sq(sq(a));
const x=[1],y=[2], bracket=(a,b)=>mul(inv(a),inv(b),a,b);
const power=(a,n)=>mul(...Array(n).fill(a)), conj=(a,n)=>mul(power(x,(5-n)%5),a,power(x,n))
const q=bracket(bracket(y,x),x), r=bracket(q,x)
assert.deepEqual(q,[4]); assert.deepEqual(r,[6])
function checkPair(base,expected){
  const a=conj(base,2),b=conj(base,3), c=bracket(a,b)
  assert.deepEqual(bracket(c,a),[])
  assert.deepEqual(bracket(c,b),[])
  const J=new Set([23,29,32,34])
  const s=new Set()
  for(let i=0;i<5;i++)for(let j=0;j<5;j++)for(let k=0;k<5;k++){
    const g=mul(power(a,i),power(b,j),power(c,k))
    assert(!g.length||!g.every(l=>J.has(l)))
    s.add(g.join(','))
  }
  assert.equal(s.size,expected)
  const hist=new Map()
  function rec(w,side,n){
    const t=w.join(',')
    hist.set(t,(hist.get(t)??0)+1)
    if(!n)return
    for(const i of [1,2,3,4])rec(mul(w,power(side?a:b,i)),1-side,n-1)
  }
  rec([],0,4);rec([],1,4);hist.set('',hist.get('')-1)
  const dist={}
  let pairs=0,count=0
  for(const z of hist.values()){dist[z]=(dist[z]??0)+1;pairs+=z*(z-1)/2;count+=z}
  assert.equal(count,681);assert.equal(hist.size,expected)
  console.log({expected,dist,pairs})
}
checkPair(q,125);checkPair(r,25)
export {mul, power, conj, inv, q, y, bracket}
