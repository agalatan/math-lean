// codex-8e3d. Run via verify_graphs.py, which checks all input digests.
const assert = require("node:assert/strict");
const buf = require("node:fs").readFileSync(0);
const n = Number(process.argv[3]);
assert(n === 5**8 || n === 5**9);
const ninth = n === 5**9;
assert.equal(buf.length, (ninth ? 12 : 4)*n);
assert.equal(require("node:os").endianness(), "LE");
const weight = new Int16Array(buf.buffer, buf.byteOffset, 2*n);
const charge = ninth ? new Int32Array(buf.buffer, buf.byteOffset+4*n, n) : new Int32Array(n);
const lengthCharge = ninth ? new Int32Array(buf.buffer, buf.byteOffset+8*n, n) : new Int32Array(n);
const [roots, target] = JSON.parse(process.argv[2]);
assert.equal(roots.length, 31);
assert.equal(target.length, 100);

// For an exact product we need only a permutation action, without using
// the group presentation. Take the action of Burnside-31Powers, section 1,
// with an optional ninth coordinate. In the first nine coordinates of the
// HWW table the new interchanges contributing to g9 are (4,2) with 2,
// (4,3) with 3, (6,2) with 3, and (7,1) with 1. This suggests adding
// 3*choose(c,2)+g on x and 2*d+3*f on y. Verify the permutations and
// every relator cycle directly, independently of this derivation.
const step = Array.from({length: 4}, () => new Int32Array(n).fill(-1));
function pack(a,b,c,d,e,f,g,h,t) {
  return a%5 + 5*(b%5) + 25*(c%5) + 125*(d%5) + 625*(e%5)
        + 3125*(f%5) + 15625*(g%5) + 78125*(h%5) + 390625*(ninth ? t%5 : 0);
}
for (let s=0; s<390625; ++s) {
  const [a,b,c,d,e,f,g,h] = s.toString(5).padStart(8,"0").split("").reverse().map(Number);
  for (let t=0; t<n/390625; ++t) {
    const v = s+t*390625;
    const nx = pack(a+1,b,c+b,d+c,e+b*(b-1)/2,f+d,g+e,h+b*(b-1)*(b-2)/6,t+3*c*(c-1)/2+g);
    const ny = pack(a,b+1,c,d,e+c,f,g+d,h+e,t+2*d+3*f);
    assert.equal(step[2][nx], -1);
    assert.equal(step[3][ny], -1);
    step[0][v]=nx;
    step[1][v]=ny;
    step[2][nx]=v;
    step[3][ny]=v;
  }
}

// Single-root costs and endpoints, with exact integer arithmetic.
// Each potential is bounded by 10^6 and each root has at most six letters.
const pos = new Int32Array(n), total = new Int32Array(n);
const c1 = new Int32Array(n), c2 = new Int32Array(n), seen = new Uint8Array(n);
for (let i=0; i<n; ++i) {
  assert(Math.abs(charge[i])<1000000 && Math.abs(lengthCharge[i])<1000000);
}
let worst=0, loops=0;
const mixed=[0,0,0], weighted=[0,0,0];
for (const [id,root] of roots.entries()) {
  assert(/^[xyXY]{1,6}$/.test(root));
  for (let v=0; v<n; ++v) pos[v]=v;
  total.fill(0);
  c1.fill(0);
  c2.fill(0);
  seen.fill(0);
  for (const letter of root) {
    const idx="xyXY".indexOf(letter), sh=step[idx], sign=idx<2?1:-1, k=idx%2;
    for (let v=0; v<n; ++v) {
      const u=pos[v], dest=sh[u];
      total[v]+=sign*weight[2*(sign>0 ? u : dest)+k];
      if (!k) {
        c1[v]+=charge[dest]-charge[u];
        c2[v]+=lengthCharge[dest]-lengthCharge[u];
      }
      pos[v]=dest;
    }
  }
  const bucket=id<2?0:id<10?1:2;
  for (let v=0; v<n; ++v) {
    if (seen[v]) continue;
    let h=0, u=v, q=0, r=0;
    for (let i=0; i<5; ++i) {
      assert(!seen[u], "short cycle");
      seen[u]=1;
      h+=total[u];
      q+=c1[u];
      r+=c2[u];
      u=pos[u];
    }
    assert.equal(u,v,"relator is not a loop");
    worst=Math.max(worst,Math.abs(h));
    mixed[bucket]=Math.max(mixed[bucket],Math.abs(q));
    weighted[bucket]=Math.max(weighted[bucket],Math.abs(r));
    loops++;
  }
}

// Evaluate the same actions at the literal Lean target.
let h=0, u=0, q=0, r=0;
for (const letter of target) {
  const i="xyXY".indexOf(letter);
  const v=step[i][u];
  h+=i<2 ? weight[2*u+i] : -weight[2*v+i-2];
  if (!(i%2)) {
    q+=charge[v]-charge[u];
    r+=lengthCharge[v]-lengthCharge[u];
  }
  u=v;
}
console.log({n,loops,worst,endpoint:u,targetHeight:h,mixed,weighted,q,r});
if (!ninth) {
  assert.deepEqual([loops,worst,u,h],[31*n/5,1480,0,194119]);
  assert(131*worst<h && 2*h<n);
  console.log("B13 pass.", 5*loops, "translated loops, total >= 132.");
} else {
  assert.deepEqual([loops,worst,u,h],[31*n/5,5507,0,871577]);
  assert.deepEqual([mixed,weighted,q,r],[[0,7803,7805],[0,4753,9505],956601,970218]);
  assert(158*worst<h && 122*Math.max(...mixed)<q && 204*Math.max(2*weighted[1],weighted[2])<2*r);
  console.log("Pass. Total >= 159, u+v >= 123, u+2v >= 205 for roots 3–10 (u) and 11–31 (v).");
}
