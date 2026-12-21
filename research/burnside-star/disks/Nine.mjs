// research/burnside-star/disks/Nine.mjs
// Test the eleven selected leading coefficient equations over F_5.
import { strict as assert } from "node:assert";

const mod = n => ((n % 5) + 5) % 5;
const t = [[1,0],[0,1],[-1,-1],[0,0],[0,0]];
const minus = a => a.map(x => -x);
const sum = (...args) => args[0].map((_, i) => args.reduce((s, a) => s+a[i],0));

// Homogeneous degree q, in ascending x-degree.
function derivative(a, [x, y]) {
  const q = a.length-1;
  return Array.from({length:q}, (_, i) => x*(i+1)*a[i+1]+y*(q-i)*a[i]);
}

function evaluate(column) {
  const u = column.slice(0,4);
  const v = column.slice(4,8);
  const c01 = column.slice(8);
  const c12 = sum(c01, minus(derivative(u,t[1])), minus(derivative(v,t[1])));
  const consecutive = [c01, c12, derivative(u,t[2]), [0,0,0], minus(derivative(v,t[0]))];
  return [[], [0], [1], [2], [0,0], [0,1]].flatMap(offsets =>
    sum(...consecutive.map((c,i) =>
      offsets.reduce((a,j) => derivative(a, t[(i+j)%5]), c)
    )).map(mod)
  );
}

const indices = Array.from({length:11}, (_,i) => i);
const columns = indices.map(i => evaluate(indices.map(j => Number(i===j))));
assert(columns.every(a => a.length===11));
const rows = indices.map(i => columns.map(c => c[i]));
let det = 1;
const swaps = [];
const pivots = [];
for (const i of indices) {
  const j = rows.findIndex((a,k) => k>=i && a[i]!==0);
  assert(j!==-1);
  if (i!==j) {
    [rows[i], rows[j]] = [rows[j], rows[i]];
    swaps.push([i,j]);
    det = -det;
  }
  const pivot = rows[i][i];
  pivots.push(pivot);
  det = mod(det*pivot);
  const inverse = mod(pivot**3);
  for (let k=i+1; k<rows.length; k++) {
    const scale = rows[k][i]*inverse;
    rows[k] = rows[k].map((v,r) => mod(v-scale*rows[i][r]));
  }
}
assert.equal(det,2);
console.log({swaps,pivots,det});
