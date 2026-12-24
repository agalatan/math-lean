// research/burnside-star/rank/PlacementFrameAreas.cjs
'use strict';

const fs = require('node:fs');
const path = require('node:path');

function frameAreaAudit() {
  const mod = (x, p) => (x % p + p) % p;
  const frames = Array.from({length: 125}, (_, n) =>
    [Math.floor(n / 25), Math.floor(n / 5) % 5, n % 5]);
  const representatives = frames.map(([i, j, k]) =>
    power('a', i) + power('b', j) + power(L('ab'), k));
  assert.equal(new Set(representatives.map(w => frameRank(w).join(','))).size, 125);
  const across = w => frames.map(f => area(w, ...f));
  const baseline = across(reduce(inverse(J) + product(cellsRank)));
  assert(baseline.every(([x, y]) => x === 0 && y === 0));
  const target = baseline.map(([, , z]) => -z);
  const gamma3 = ['aab', 'abb'].flatMap(s =>
    representatives.map(h => h + L(s) + inverse(h)));
  const motions = gamma3.map(across);
  const column = (t, d) => t.map(([x, y], i) => 2 * (x * d[i][1] - y * d[i][0]) || 0);
  const displacements = cellsRank.slice(7).map(c => across(product([c])));
  const columns = displacements.flatMap(d => motions.map(t => column(t, d)));
  assert.equal(columns.length, 19000);
  for (const word of gamma3) {
    const t = coRank(translation(word));
    for (const d of oldRank.slice(7)) assert.equal(Math.abs(2*pairRank(t,d) % 5), 0);
  }

  const [g, w, k] = cellsRank[7];
  const literal = across(product([[gamma3[37] + g, w, k]]));
  assert.deepEqual(literal.map((v, i) => v[2] - displacements[0][i][2]), columns[37]);
  if (process.argv.includes('--integer-matrix')) {
    console.log(JSON.stringify({columns, target, frames}));
    return;
  }

  function elimination(modulus, isUnit) {
    const basis = [];
    function remainder(values) {
      const a = values.map(x => mod(x, modulus));
      for (const [pivot, row] of basis) {
        const x = a[pivot];
        if (x === 0) continue;
        for (let j = 0; j < a.length; ++j) a[j] = mod(a[j] - x * row[j], modulus);
      }
      return a;
    }
    function extend(values) {
      const a = remainder(values);
      const pivot = a.findIndex(isUnit);
      if (pivot < 0) return;
      let n = 1;
      while (mod(n * a[pivot], modulus) !== 1) ++n;
      basis.push([pivot, a.map(x => mod(x * n, modulus))]);
    }
    return {basis, remainder, extend};
  }

  const units = elimination(25, x => x % 5 !== 0);
  columns.forEach(units.extend);
  const divided = x => {
    const r = units.remainder(x);
    if (r.some(y => y % 5 !== 0)) return null;
    return r.map(y => y / 5);
  };
  const torsion = elimination(5, Boolean);
  for (const col of columns) {
    const r = divided(col);
    assert(r);
    torsion.extend(r);
  }
  const lift = divided(target);
  console.log({prime: 5, unitPivots: units.basis.map(([i]) => i),
    torsionPivots: torsion.basis.map(([i]) => i),
    targetMod5Remainder: units.remainder(target).findIndex(x => x % 5 !== 0),
    targetMod25Remainder: lift && torsion.remainder(lift).findIndex(Boolean)});

  for (const prime of [2, 3, 7, 11, 13, 31, 101, 1009]) {
    const system = elimination(prime, Boolean);
    columns.forEach(system.extend);
    console.log({prime, rank: system.basis.length,
      targetRemainder: system.remainder(target).findIndex(Boolean)});
  }
}

const source = name => fs.readFileSync(path.join(__dirname, name + '.cjs'), 'utf8');
const joint = source('JointProduct'), heavy = source('HeavyRootLattice');
const jointEnd = joint.lastIndexOf('\nfreeAndAffine();');
const heavyStart = heavy.indexOf('const maxAtRank=');
const heavyEnd = heavy.indexOf("if (process.argv.includes('--reorder-tail'))");
require('node:assert/strict')(jointEnd >= 0 && heavyStart >= 0 && heavyEnd > heavyStart);
new Function('require', joint.slice(0, jointEnd) + heavy.slice(heavyStart, heavyEnd) +
  '\n(' + frameAreaAudit.toString() + ')();')(require);
