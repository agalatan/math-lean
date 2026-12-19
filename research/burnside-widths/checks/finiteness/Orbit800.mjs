// Orbit800.mjs
// Run with Node.js. Uses only exact small integers and string comparisons.
import assert from 'node:assert/strict';
const mod = n => (n % 5 + 5) % 5;
const inv = [0,1,3,2,4];
const F = [0,1,2,3,4], U = F.slice(1);
const sameSign = (a,b) => mod(a-b) === 0;
const det = ([a,b],[c,d]) => mod(a*d-b*c);
const step = ([a,b],[c,d],t) => [mod(a+t*c),mod(b+t*d)];
const neg = ([a,b]) => [mod(-a),mod(-b)];
const V = [];
for (const start of [[1,0],[2,0],[2,1],[4,2]]) {
  let [x,y] = start;
  for (let i=0;i<3;i++) {
    V.push([x,y]);
    [x,y] = [mod(-y),mod(x-y)];
  }
  assert.deepEqual([x,y],start);
}
function index(v) {
  const pos = V.findIndex(w => w.every((x,j)=>x===v[j]));
  if (pos>=0) return [pos,1];
  const minus = V.findIndex(w => w.every((x,j)=>sameSign(x,-v[j])));
  assert.ok(minus>=0);
  return [minus,4];
}
const R = V.map((v,i)=>Math.floor(i/3)*3+(i+1)%3);
const N = V.map((v,i)=>{
  assert.deepEqual(index(v),[i,1]);
  const u = V.find(w=>det(w,v)===1 || det(w,v)===4);
  return F.map(k=>index(step(u,v,k))[0]);
});
const D = V.map(v=>V.map(w=>Math.min(det(v,w),5-det(v,w))));
function pattern(C,center,b) {
  let best='~';
  for (const j of F) for (const sign of [-1,1]) {
    const labels = new Map([[C[center],0]]);
    let word='';
    for (const k of F) {
      const col=C[N[center][mod(j+sign*b*k)]];
      if (!labels.has(col)) labels.set(col,labels.size);
      word+=labels.get(col);
    }
    if (word<best) best=word;
  }
  return best;
}
const partitions = new Map();
const C = Array(12).fill(0);
let checked=0;
function add(w,d,e) {
  const delta={};
  const parity={},types=new Set();
  for(let i=0;i<12;i++){
    const a=pattern(C,i,1),b=pattern(C,i,2);
    types.add(a<=b?a:b);
    if(a===b){parity[a]=(parity[a]||0)+w;continue;}
    const k=a<b?a:b;
    delta[k]=(delta[k]||0)+(a<b?w:-w);
  }
  const sizes=[...new Set(C)].map(t=>C.filter(x=>x===t).length).sort((a,b)=>a-b);
  const x={w,d:w*d,e:w*e,sizes,delta,parity,types:[...types].sort()};
  partitions.set(JSON.stringify(x),x);
}
function visit(i,k) {
  if(i<12){
    for(let j=0;j<=k;j++){
      C[i]=j;
      visit(i+1,Math.max(k,j+1));
    }
    return;
  }
  checked++;
  let d=0,e=0,invariant=true;
  for (let a=0;a<12;a++) for (let b=0;b<a;b++) {
    const diff=C[a]!==C[b];
    if (diff!==(C[R[a]]!==C[R[b]])) invariant=false;
    if(diff && D[a][b]===1)d++;
    if(diff && D[a][b]===2)e++;
  }
  if(!d)return;
  if(invariant)add(1,d,e);
  if(d<=16 && e<=16)add(3,d,e);
}
visit(0,0);
assert.equal(checked,4213597);
const all=[...partitions.values()];
let feasible=0, survivors=0;
function combine(w=0,d=0,e=0,i=0,chosen=[]){
  if(d===48 && e===48){
    const delta={};
    for (const p of chosen) for(const [k,v] of Object.entries(p.delta)) delta[k]=(delta[k]||0)+v;
    if(Object.values(delta).some(x=>x))return;
    const parity={};
    for (const p of chosen) for(const [k,v] of Object.entries(p.parity)) parity[k]=(parity[k]||0)+v;
    if(Object.values(parity).some(x=>x%6))return;
    feasible++;
    // One elementary orbit isolated by its closed stars would have
    // cardinality divisible by 32, impossible for 80 or 240.
    if(chosen.some((p,i)=>p.types.every(t=>t!=='00000' && !chosen.some((q,j)=>i!==j && q.types.includes(t))))) return;
    survivors++;assert.equal(chosen.length,2);
    for(const p of chosen){
      assert.deepEqual([p.w,p.d,p.e],[1,24,24]);
      assert.ok(Math.max(...p.sizes)<=6);
      assert.ok(!p.types.includes('00000'));
    }
    return;
  }
  for(let j=i;j<all.length;j++){
    const p=all[j];
    if(w+p.w<=8 && d+p.d<=48 && e+p.e<=48) {
      combine(w+p.w,d+p.d,e+p.e,j,[...chosen,p]);
    }
  }
}
combine();
assert.ok(feasible);assert.ok(survivors);
console.log('Checked',checked,'partitions. All non-isolated survivors have two weight-one orbits, d=e=24, maximum color size at most six, and no constant star.');
