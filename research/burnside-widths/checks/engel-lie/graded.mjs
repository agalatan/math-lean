// graded.mjs
// Upper bounds in bidegrees of the free 4-Engel Lie algebra over F_5.
// Uses only Jacobi and full multilinearization. Node.js 20+, no packages.
import assert from "node:assert/strict";
const basis = [{x: 1, y: 0}, {x: 0, y: 1}];
const names=["x","y"];
const brackets = new Map();
const key = (i,j) => i*256+j;
const mod = x => ((x%5)+5)%5;
const entries = a => [...a.entries()].filter(([,v]) => v);
const vec = n => new Int32Array(n);
function addBracket(v, i, j, c) {
  if (i===j) return;
  if (i>j) { [i,j] = [j,i]; c = -c; }
  for(const [k,a] of brackets.get(key(i,j))) v[k]+=a*c;
}
function addNested(v, [i,...rest], c=1) {
  if(rest.length===1) { addBracket(v,i,rest[0],c); return; }
  const u=vec(basis.length);
  addBracket(u,i,rest.shift(),c);
  for(const [j,t] of entries(u)) addNested(v,[j,...rest],t);
}
// Enumerate lists of homogeneous basis indices, of specified total bidegree.
function* lists(n,x,y,start=0) {
  if(x<0 || y<0 || x+y<n) return;
  if(!n) { if(!x && !y) yield []; return; }
  for(let i=start;i<basis.length;i++) {
    const {x:a,y:b}=basis[i];
    if(a+b>x+y-n+1) break;
    for(const tail of lists(n-1,x-a,y-b,i)) yield [i,...tail];
  }
}
function* permutations(a) {
  if(a.length===0) { yield []; return; }
  for(let i=0;i<a.length;i++)
    for(const b of permutations(a.filter((_,k)=>k!==i))) yield [a[i],...b];
}
function build(x,y) {
  const columns = [...lists(2,x,y)].filter(([i,j])=>i<j);
  const m=columns.length;
  if(!m) return 0;
  columns.forEach(([i,j],k)=>brackets.set(key(i,j),[[k,1]]));
  const rows = new Map();
  function reduce(v,insert) {
    for(let i=0;i<m;i++) {
      const t=v[i]=mod(v[i]);
      if(!t) continue;
      if(rows.has(i)) {
        for(const [j,a] of rows.get(i)) v[j]-=a*t;
      } else if(insert) {
        rows.set(i,entries(v).map(([k,a])=>[k,mod(a*[0,1,3,2,4][t])]));
        return;
      }
    }
    return v;
  }
  for(const [i,j,k] of lists(3,x,y)) {
    const v=vec(m);
    for(const triple of [[i,j,k],[j,k,i],[k,i,j]]) addNested(v,triple);
    reduce(v,true);
  }
  for(let i=0;i<basis.length;i++) {
    const {x:a,y:b}=basis[i];
    for(const tail of lists(4,x-a,y-b)) {
      const v=vec(m);
      for(const perm of permutations(tail)) addNested(v,[i,...perm]);
      reduce(v,true);
    }
  }
  const ids=new Map();
  for(let k=0;k<m;k++) if(!rows.has(k)) {
    ids.set(k,basis.length);
    const [l,r]=columns[k];
    names.push("["+names[l]+","+names[r]+"]");
    basis.push({x,y});
  }
  columns.forEach(([i,j],k)=>{
    const unit=vec(m); unit[k]=1;
    const reduced=entries(reduce(unit,false)).map(([r,v])=>[ids.get(r),v]);
    assert(reduced.every(([r])=>Number.isInteger(r)));
    brackets.set(key(i,j),reduced);
  });
  return ids.size;
}
for(let n=2;n<=13;n++) {
  for(let x=1;x<n;x++) build(x,n-x);
}
const ranks = Array.from({length:13},(_,i)=>basis.filter(b=>b.x+b.y===i+1).length);
console.log("Ranks by degree",ranks);
console.log("Bidegrees",basis.map(b=>[b.x,b.y].join(",")).join("  "));
assert.deepEqual(ranks,[2,1,2,3,2,4,4,4,6,3,2,1,0]);
const fixed=basis.map((b,i)=>({i,...b})).filter(b=>!(b.x%2) && !(b.y%2));
console.log("Simultaneous fixed bidegrees",fixed);
assert.equal(fixed.length,8);
for(const a of fixed) console.log(a.i,names[a.i]);
const nonzero=[];
for(const a of fixed) for(const b of fixed) if(a.i<b.i && a.x+a.y+b.x+b.y<=12) {
  const br=brackets.get(key(a.i,b.i));
  if(br?.length) nonzero.push([a.i,b.i,br]);
}
console.log("Nonzero graded brackets",nonzero);
assert.deepEqual(nonzero,[[6,10,[[28,1]]],[6,13,[[30,3]]]]);

// Left 3-Engel obstruction on each of the first three graded pieces.
for (const [g,t,row] of [[1,0,[[7,4]]],[0,2,[[16,1]]],[1,4,[[30,2]]]]) {
  const v=vec(basis.length);
  addNested(v,[g,t,t,t]);
  const nonzero=entries(v).map(([k,a])=>[k,mod(a)]).filter(([,a])=>a!==0);
  assert.deepEqual(nonzero,row);
  console.log("Engel witness",names[g],names[t],nonzero);
}
// Append to graded.mjs for the normal closure calculation.
function yRank(r, power) {
  const pivots = new Map();
  for (const [i,a] of basis.entries()) {
    if (a.x !== r) continue;
    let v = vec(basis.length);
    v[i] = 1;
    for (let d=0; d<power; d++) {
      const result = vec(basis.length);
      for (const [j,t] of entries(v)) {
        if (basis[j].x + basis[j].y < 12) addBracket(result,j,1,t);
      }
      v = result.map(mod);
    }
    for (let j=0; j<v.length; j++) {
      if (!v[j]) continue;
      const t = v[j];
      if (!pivots.has(j)) {
        pivots.set(j, v.map(s => mod(s * [0,1,3,2,4][t])));
        break;
      }
      const u = pivots.get(j);
      v = v.map((s,k) => mod(s - t*u[k]));
    }
  }
  return pivots.size;
}
const yr = [1,2,3,4,5,6].map(r => [yRank(r,1),yRank(r,3)]);
assert.deepEqual(yr, [[3,1],[3,1],[6,2],[6,2],[3,1],[3,1]]);
console.log("Ranks of ad_y and its cube by x-degree",yr);
for(const [i,j,k,c] of [
  [6,7,21,1], [6,9,25,1], [8,7,26,4], [4,14,29,1], [4,18,31,1],
  [4,13,27,1], [7,9,27,1]
]) {
  const v=vec(basis.length);
  addBracket(v,i,j,1);
  assert.deepEqual(entries(v.map(mod)),[[k,c]]);
}
assert.equal(basis[27].x,6);
assert.equal(basis[27].y,3);

// Extra checks for the finite test, the abelian sixth term and the norm product.
const bracketOf = (v, j) => {
  const b=vec(basis.length);
  for (const [i,c] of entries(v)) {
    if (basis[i].x+basis[i].y+basis[j].x+basis[j].y<=12) addBracket(b,i,j,c);
  }
  return b.map(mod);
};
const leadingW = vec(basis.length);
addBracket(leadingW,9,3,1);
assert.deepEqual(entries(leadingW.map(mod)),[[19,1],[20,1]]);
assert.deepEqual(entries(bracketOf(bracketOf(leadingW,2),2)),[]);
for(let i=10;i<14;i++) for(let j=i+1;j<14;j++) {
  assert.deepEqual(brackets.get(key(i,j)),[]);
}
const wordPairs=[
  [2,0,1],[3,1,2],[4,0,2],[5,1,3],[6,1,4],[7,0,4],[8,2,3],
  [9,2,4],[10,2,5],[12,3,4],[13,2,7],[15,4,5],[16,2,9],
  [17,4,6],[19,4,8],[20,5,7],[21,6,7],[23,5,9],[24,6,8],
  [25,6,9],[26,7,8],[27,7,9],[28,6,10],[29,7,10],[30,7,12],
  [31,9,10],[32,9,12],[33,9,15]
];
for(const [k,i,j] of wordPairs) assert.equal(names[k],"["+names[i]+","+names[j]+"]");
assert.deepEqual(basis.flatMap((b,i)=>b.x>=4?[i]:[]),
  [13,16,17,19,20,21,23,24,25,26,27,28,29,30,31,32,33]);
console.log("Verified weight 12 brackets and cyclic norm word table.");

// Graded calculation of C_R(W), including the correction in degree twelve.
const wall = [[[25,2]],[[23,4],[24,3]],[[29,1]],[[31,1]],[],[],[],[]];
for(let i=0;i<8;i++) assert.deepEqual(entries(bracketOf(leadingW,i)),wall[i]);
const defect=vec(basis.length);
addBracket(defect,9,5,1);
assert.deepEqual(entries(bracketOf(defect,4)),[[33,4]]);
console.log("Centralizer table and degree 12 reflection correction verified.");
assert.deepEqual(entries(bracketOf(bracketOf(leadingW,3),1)),[]);
console.log("All degree-twelve checks for the 16 identities passed.");
