// Orbit640.mjs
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
  for(let i=0;i<12;i++){
    const a=pattern(C,i,1),b=pattern(C,i,2);
    if(a===b)continue;
    const k=a<b?a:b;
    delta[k]=(delta[k]||0)+(a<b?w:-w);
  }
  const sizes=[...new Set(C)].map(t=>C.filter(x=>x===t).length).sort((a,b)=>a-b);
  const x={w,d:w*d,e:w*e,sizes,delta};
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
  if(d<=12 && e<=12)add(3,d,e);
}
visit(0,0);
assert.equal(checked,4213597);
const all=[...partitions.values()];
let feasible=0;
function combine(w=0,d=0,e=0,i=0,chosen=[]){
  if(d===36 && e===36){
    const delta={};
    for (const p of chosen) for(const [k,v] of Object.entries(p.delta)) delta[k]=(delta[k]||0)+v;
    if(Object.values(delta).some(x=>x))return;
    feasible++;
    assert.equal(chosen.length,2);
    for(const p of chosen){
      assert.deepEqual([p.w,p.d,p.e,p.sizes],[1,18,18,[6,6]]);
    }
    return;
  }
  for(let j=i;j<all.length;j++){
    const p=all[j];
    if(w+p.w<=6 && d+p.d<=36 && e+p.e<=36) {
      combine(w+p.w,d+p.d,e+p.e,j,[...chosen,p]);
    }
  }
}
combine();
assert.ok(feasible);
console.log('All',checked,'partitions checked. Only two weight-one 6+6 partitions with d=e=18 remain.');

// The four triples are the first triangle, its double, the second triangle,
// and its double. On the first two the same-color neighbors are consecutive.
// The last two have separated same-color neighbors.
const color = i => Math.floor(i/6);
const generator = i => [1,2,1,2][Math.floor(i/3)];
for(let i=0;i<12;i++){
  const idx= N[i].filter(j=>color(j)===color(i));
  assert.equal(idx.length,2);
  assert.equal(D[idx[0]][idx[1]],i<6?1:2);
}
for (const v of [...V,...V.map(neg)]) for (const u of [...V,...V.map(neg)]) {
  if (![1,4].includes(det(u,v))) continue;
  const [i,sign]=index(v), yPower=sign*generator(i);
  const row=F.map(k=>index(step(u,v,k)));
  const matches=F.filter(k=>color(row[k][0])===color(i));
  assert.equal(matches.length,2);
  const p=mod(3*(matches[0]+matches[1]));
  const [h,t]=row[p];
  for (const k of F) {
    const [j,s]=row[k];
    const expected=matches.includes(k)?-2*(k-p)*yPower:(k===p?1:3)*generator(h)*t;
    assert.ok(sameSign(s*generator(j),expected));
  }
}
console.log('All directed stars obey the midpoint formulas.');

// Mixed grids have two 1s per row and two 0s per column.
// A 1 denotes the class of y, a 0 the class of x.
const split = r => {
  const hits=U.filter(j=>r[j]);
  if(hits.length!==2)return null;
  const [a,b]=hits;
  return {mid:mod(3*(a+b)), gap:Math.min(Math.abs(a-b),5-Math.abs(a-b))};
};
const grids=[];
for(let bits=0;bits<256;bits++){
  const a=F.map(()=>Array(5).fill(0));
  for(let i=1;i<=2;i++) for(const j of U) {
    a[i][j]=a[5-i][5-j]=(bits>>((i-1)*4+j-1))&1;
  }
  const row=F.map(i=>split(a[i]));
  const col=F.map(j=>split(F.map(i=>1-a[i][j])));
  if(U.some(i=>!row[i]||!col[i]))continue;
  if(U.some(i=>U.some(j=>mod(i*row[i].gap)**2%5===mod(j*col[j].gap)**2%5)))continue;
  const value=F.map(i=>F.map(j=>i*j===0?0:mod(-2*(a[i][j]?j-row[i].mid:i-col[j].mid))));
  grids.push({a,value});
}
assert.equal(grids.length,6);
console.log('Mixed grids:',grids.length);

// Aligned grids have identical row and column rules off the diagonal.
const aligned=[];
for(const a of U)for(const b of U)for(const c of U)for(const d of U){
  const r=[0,a,b,c,d];
  const L=F.map(i=>F.map(j=>i*j===0||i===j?0:mod(r[i]*(i===mod(2*j)?1:3))));
  if (L[4][1]!==1)continue;
  if(U.some(j=>U.some(i=>i!==j && L[i][j]!==mod(L[mod(3*j)][j]*(mod(2*i)===j?1:3)))))continue;
  aligned.push(L);
}
assert.equal(aligned.length,1);
const L=aligned[0];
console.log('Aligned off-diagonal exponents, indexed from one:',L.slice(1).map(x=>x.slice(1)));
for (const {a,value} of grids) {
  const pairs=[];
  for(const i of U)for(const j of U)if(i!==j && a[i][4]!==a[j][1])pairs.push([i,j]);
  assert.ok(pairs.length);
  for(const k of U) {
    assert.ok(pairs.some(([i,j])=>{
      const yLabel=a[i][4]?value[i][4]:value[j][1];
      return mod(k*L[i][j]+yLabel)===0;
    }));
  }
}
console.log('All six grids contradict each of the four possible commutator labels.');
