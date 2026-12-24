// research/burnside-star/rank/PlacementQuadratic.cjs
// codex-2127, task #819. Conjugator variations with the 83 factors fixed.
'use strict';

const fs = require('node:fs');
const path = require('node:path');
const assertSource = require('node:assert/strict');

function probe() {
  const mod = x => (x % 5 + 5) % 5;
  const q = magnus(15, 4), q14 = magnus(14, 4);
  const project = x => q.project(x);
  const checkInteger = process.argv.includes('--check-integer-witness');
  const allPhases = checkInteger || process.argv.includes('--all-phase-relaxation') ||
    process.argv.includes('--solve-phases');
  const phaseProjection = w => [0,1,2,3,4].map(k => area(w,0,0,k).slice(0,2));
  const phaseDisplacements = allPhases ? cellsRank.map(c => phaseProjection(product([c]))) : [];
  function phaseRows(determinants) {
    const [base, ...other] = determinants;
    return [mod(base), ...other.map(x => {
      assert.equal(Math.abs((x-base)%5), 0);
      return mod((x-base)/5);
    })];
  }
  const witness = [
    [7,'aab',2],[8,'aab',1],[9,'aab',1],[10,'aab',-1],[11,'aab',2],[12,'aab',2],
    [13,'aab',-2],[15,'aab',-1],[16,'aab',-2],[17,'aab',1],[18,'aab',1],[19,'aab',-1],
    [20,'aab',2],[21,'aab',-2],[25,'aab',1],[29,'aab',-1],[30,'aab',-2],[33,'aab',-2],
    [37,'aab',-2],[41,'aab',2],[43,'aab',2],[44,'aab',-1],[47,'aab',2],
    [7,'aaaab',-1],[7,'aabbb',1],[7,'ababb',1],[7,'abbbb',1],[7,'aaaabb',-2],
    [7,'aaabab',1],[10,'aaaab',1],[10,'aaabb',-2],[10,'ababb',1],[10,'abbbb',1],
    [14,'aaabb',1],[14,'aabbb',2],[25,'aaabb',2],
  ];
  const residueWitness = witness.flatMap(t => t[0] === 7 && t[1] === 'aaaabb' ?
    [[7,'aaaaab',-1],t] : t[0] === 7 && t[1] === 'aaabab' ? [t,[8,'aaaab',2]] : [t]);
  const integerCorrection = [
    [11,'aab',245],[17,'aab',25],[44,'aab',-55],[54,'aab',5],
    [56,'aab',5],[58,'aab',-5],[59,'aab',-5],[73,'aaab',5],
    [7,'aabb',-70],[11,'aabb',-10],[59,'aabb',5],
  ];
  assert(integerCorrection.every(([i,s,e]) => i >= 7 && s.length >= 3 && e%5 === 0));
  function replay(plan) {
    const words = new Map();
    for (const [i,s,e] of plan) words.set(i, (words.get(i) || '') + power(L(s), e));
    const updated = cellsRank.map(([g,w,k], i) => [(words.get(i) || '')+g,w,k]);
    const residual = reduce(inverse(J) + product(updated));
    const a = walkRank(residual);
    assert(coRank(translation(residual)).every(x => x === 0));
    assert(a.p.every(x => x === 0));
    assert.equal(a.z, 0);
    let total = q.expand(inverse(J));
    for (const [g,w,k] of updated) {
      const x = q.fifth(g + power(w,k) + inverse(g));
      const correction = q.dot(total, x);
      total = total.map((v,j) => mod(v + x[j] + correction[j]));
    }
    assert(project(q.log(total)).every(x => x === 0));
    if (!allPhases) assert.equal(residual.length, 250325);
    const phaseAreas = Array.from({length: 5}, (_, k) => {
      const [x,y,z] = area(residual,0,0,k);
      assert(x === 0 && y === 0);
      return z;
    });
    if (allPhases) {
      assert(phaseAreas.every(x => x%10 === 0 && (x-phaseAreas[0])%50 === 0));
    } else {
      assert.deepEqual(phaseAreas, [55730,24670,48580,-33990,-94990]);
    }
    // The difference between phases one and zero survives multiplication
    // of any heavy conjugator by any product of fifths from gamma_3.
    const projection = w => [0,1].map(k => area(w,0,0,k).slice(0,2));
    const displacements = cellsRank.slice(7).map(c => projection(product([c])));
    const representatives = [];
    for (let i=0; i<5; ++i) for (let j=0; j<5; ++j) for (let k=0; k<5; ++k)
      representatives.push(power('a',i) + power('b',j) + power(L('ab'),k));
    assert.equal(new Set(representatives.map(w => frameRank(w).join(','))).size, 125);
    let fifthCorrectionChecks = 0;
    for (const s of ['aab','abb']) for (const h of representatives) {
      const t = projection(h + L(s) + inverse(h));
      for (const d of displacements) {
        const det = t.map(([x,y], k) => x*d[k][1] - y*d[k][0]);
        assert.equal(mod(det[1] - det[0]), 0);
        ++fifthCorrectionChecks;
      }
    }
    assert.equal(fifthCorrectionChecks, 19000);
    const phaseDifferenceMod50 = ((phaseAreas[1]-phaseAreas[0])%50+50)%50;
    if (!allPhases) assert.equal(phaseDifferenceMod50, 40);
    let remainingIntegerFrames;
    if (checkInteger) {
      assert(phaseAreas.every(x => x === 0));
      assert.equal(residual.length, 259955);
      assert.equal(words.size, 29);
      remainingIntegerFrames = [];
      for (let i=0; i<5; ++i) for (let j=0; j<5; ++j) for (let k=0; k<5; ++k) {
        const [x,y,z] = area(residual,i,j,k);
        assert(x === 0 && y === 0);
        if (z) remainingIntegerFrames.push([i,j,k,z]);
      }
      assert.equal(remainingIntegerFrames.length, 100);
      assert.deepEqual(remainingIntegerFrames[0], [1,0,0,190420]);
    }
    console.log(JSON.stringify({freeResidualLength: residual.length, changedCells: words.size,
      phaseAreas, phaseDifferenceMod50, fifthCorrectionChecks,
      nonzeroIntegerFrames: remainingIntegerFrames?.length,
      firstNonzeroIntegerFrame: remainingIntegerFrames?.[0], plan}));
  }
  if (checkInteger) {
    replay([...residueWitness, ...integerCorrection]);
    return;
  }
  if (process.argv.includes('--check-witness')) {
    replay(witness);
    return;
  }
  const score14 = x => {
    const z = q14.project(x.subarray(0, q14.N));
    return mod(z[127] + z[128]);
  };
  const add = (a, b) => a.map((v, j) => mod(v + b[j]));
  const sub = (a, b) => a.map((v, j) => mod(v - b[j]));
  const scale = (a, k) => a.map(v => mod(k*v));
  const cache = new Map();
  function conjugate(x, u) {
    if (!cache.has(u)) cache.set(u, [q.expand(u, 1 << 11), q.expand(inverse(u), 1 << 11)]);
    const [l, r] = cache.get(u), lx = q.dot(l, x), xr = q.dot(x, r), lxr = q.dot(lx, r);
    return x.map((v, j) => mod(v + lx[j] + xr[j] + lxr[j]));
  }
  function data(i, x, u, base, baseScore) {
    const changed = conjugate(x, u);
    const v = coRank(translation(u));
    const a = (2 * pairRank(v, oldRank[i]) % 25 + 25) % 25;
    assert.equal(a % 5, 0);
    const additional = allPhases ? phaseRows(phaseProjection(u).map(([x,y], k) => {
      const [p,r] = phaseDisplacements[i][k];
      return x*r - y*p;
    })) : [];
    return {col: [...sub(project(changed), base), ...additional,
      mod(a/5 + score14(changed) - baseScore)],
      changed};
  }
  class Span {
    constructor() { this.pivots = new Map(); }
    reduce(v, trace = new Map()) {
      v = v.slice();
      for (let j = 0; j < v.length; ++j) {
        const c = v[j], p = this.pivots.get(j);
        if (!c || !p) continue;
        for (let k = j; k < v.length; ++k) v[k] = mod(v[k] - c*p.v[k]);
        for (const [k, x] of p.trace) {
          const value = mod((trace.get(k) || 0) - c*x);
          if (value) trace.set(k, value); else trace.delete(k);
        }
      }
      return {v, trace};
    }
    insert(v, id) {
      const row = this.reduce(v, new Map([[id, 1]]));
      const j = row.v.findIndex(Boolean);
      if (j === -1) return false;
      const t = [0,1,3,2,4][row.v[j]];
      row.v = scale(row.v, t);
      row.trace = new Map([...row.trace].map(([k, x]) => [k, mod(t*x)]));
      this.pivots.set(j, row);
      return true;
    }
  }
  const symbols = Array.from({length: 4}, (_, j) => {
    const n = 4 + j;
    return Array.from({length: 2**n}, (_, i) =>
      (2**n + i).toString(2).slice(1).replaceAll('0', 'a').replaceAll('1', 'b'))
      .filter(lyndon);
  }).flat();
  const shape = ['aab', 'abb'];
  const deep = [], linear = [], square = [], mixed = [], mixed34 = [];
  let samples = 0;
  for (let i = 7; i < cellsRank.length; ++i) {
    const [g, w, k] = cellsRank[i], cellRoot = g + power(w, k) + inverse(g);
    const x = q.log(q.fifth(cellRoot));
    const base = project(x), baseScore = score14(x), colCache = new Map();
    const col = u => {
      if (!colCache.has(u)) colCache.set(u, data(i, x, u, base, baseScore).col);
      return colCache.get(u);
    };
    for (const s of symbols) deep.push({i, s, col: col(L(s))});
    for (const s of shape) {
      const u = L(s), p = col(u), n = col(inverse(u));
      linear.push({i, s, col: scale(sub(p, n), 3)});
      square.push({i, s, col: scale(add(p, n), 3)});
    }
    const left = col(L(shape[0])), right = col(L(shape[1]));
    mixed.push({i, col: sub(sub(col(L(shape[0])+L(shape[1])), left), right)});
    if (allPhases) for (const s of shape) for (const t of ['aaab','aabb','abbb']) {
      mixed34.push({col: sub(sub(col(L(s)+L(t)), col(L(s))), col(L(t)))});
    }
    for (let e = 0; e < 5; ++e) for (let f = 0; f < 5; ++f) {
      const expected = [scale(linear.at(-2).col, e), scale(linear.at(-1).col, f),
        scale(square.at(-2).col, e*e), scale(square.at(-1).col, f*f),
        scale(mixed.at(-1).col, e*f)].reduce(add);
      const u = power(L(shape[0]), e > 2 ? e - 5 : e) + power(L(shape[1]), f > 2 ? f - 5 : f);
      assert.deepEqual(col(u), expected);
      if (i === 7 && (e === 4 || f === 4)) {
        const v = u + cellRoot + inverse(u);
        assert.deepEqual(data(i, x, u, base, baseScore).changed, q.log(q.fifth(v)));
        const orig = walkRank(product([[g,w,k]])), next = walkRank(product([[u+g,w,k]]));
        assert.deepEqual(next.p, orig.p);
        const area = (next.z-orig.z+25)%25;
        assert.equal(mod(area/5 + score14(q.log(q.fifth(v))) - score14(x)), expected.at(-1));
      }
      ++samples;
    }
    if ((i - 7) % 19 === 18) console.log({placementCells: i - 6, samples});
  }
  const span = (entries, full) => {
    const s = new Span();
    entries.forEach(({col}, id) => s.insert(full ? col : col.slice(0, -1), id));
    return s;
  };
  const ranks = entries => [span(entries, false).pivots.size, span(entries, true).pivots.size];
  function phaseTarget() {
    const residual = reduce(inverse(J) + product(cellsRank));
    const baseAreas = [0,1,2,3,4].map(k => area(residual,0,0,k)[2]);
    assert(baseAreas.every(x => x % 10 === 0));
    const target = [...Array(q.free.length).fill(0), mod(-baseAreas[0]/2),
      ...baseAreas.slice(1).map(x => mod((baseAreas[0]-x)/10)), 4];
    assert.deepEqual(target.slice(-6), [0,4,1,1,4,4]);
    return target;
  }
  if (process.argv.includes('--all-phase-relaxation')) {
    const expanded = [...deep, ...linear, ...square, ...mixed, ...mixed34];
    const weightEight = new Span();
    let checks = 0;
    for (let m = 0; m < 256; ++m) {
      const s = (256+m).toString(2).slice(1).replaceAll('0','a').replaceAll('1','b');
      if (!lyndon(s)) continue;
      const v = translation(L(s));
      for (let i=0; i<5; ++i) for (let j=0; j<5; ++j) for (let k=0; k<5; ++k) {
        const u = act(v,i,j,k);
        for (let c=7; c<cellsRank.length; ++c) {
          const a = 2*pairRank(coRank(u),oldRank[c]);
          assert.equal(Math.abs(a%5), 0);
          const areas = phaseRows(phaseDisplacements[c].map(([x,y], k) => {
            const p = coRank(act(u,0,0,k));
            return (p[1]-p[0])*y-p[2]*x;
          }));
          const col = [...areas, mod(a/5)];
          if (weightEight.insert(col, checks)) expanded.push({col: [...Array(q.free.length).fill(0), ...col]});
          ++checks;
        }
      }
    }
    const target = phaseTarget();
    const relaxation = span(expanded,true), result = relaxation.reduce(target).v;
    const remainder = result.flatMap((x,i) => x ? [[i,x]] : []);
    assert.equal(checks, 285000);
    assert.equal(weightEight.pivots.size, 1);
    assert.equal(expanded.length, 3573);
    assert.equal(relaxation.pivots.size, 88);
    assert.deepEqual(remainder, []);
    console.log({cols: expanded.length, checks, weightEightRank: weightEight.pivots.size,
      rank: relaxation.pivots.size, targetInSpan: remainder.length === 0});
    return;
  }
  // A weight-five correction composes additively with a weight-three
  // placement through degree fifteen because each cell starts at eight.
  const late = deep.filter(({s}) => s.length >= 5);
  const h = span(late, true), nonlinear = [...square, ...mixed];
  const outside = nonlinear.filter(({col}) => h.reduce(col).v.some(Boolean));
  const statistics = {samples, deep: ranks(deep), late: ranks(late),
    linearPlusLate: ranks([...late, ...linear]),
    quadraticPlusLate: ranks([...late, ...nonlinear]), quadraticOutsideLate: outside.length};
  if (!allPhases) {
    assert.deepEqual(statistics, {samples: 1900, deep: [52,52], late: [21,21],
      linearPlusLate: [66,67], quadraticPlusLate: [25,25], quadraticOutsideLate: 78});
  }
  console.log(statistics);
  const width = linear[0].col.length;
  const goal = allPhases ? phaseTarget() : Array(width).fill(0);
  goal[width-1] = 4;
  const all = span(late, true), kernel = [];
  for (let j = 0; j < linear.length; ++j) {
    const id = late.length + j;
    const row = all.reduce(linear[j].col, new Map([[id, 1]]));
    if (row.v.some(Boolean)) {
      all.insert(linear[j].col, id);
    } else {
      kernel.push([...row.trace].filter(([i]) => i >= late.length)
        .map(([i,k]) => [i-late.length,k]));
    }
  }
  const nonlinearResiduals = nonlinear.map(({col}) => h.reduce(col).v);
  const coordinates = [...new Set(nonlinearResiduals.flatMap(v =>
    v.flatMap((x,k) => x ? [k] : [])))];
  const quadraticBasis = [];
  if (allPhases) {
    const qr = new Span();
    nonlinearResiduals.forEach((v,i) => { if (qr.insert(v,i)) quadraticBasis.push(v); });
  }
  let tested = 0, values, eligible = 0;
  for (let m=0; m<5**quadraticBasis.length && !values; ++m) {
    const residue = quadraticBasis.reduce((v,p,j) =>
      add(v,scale(p,Math.floor(m/5**j)%5)),Array(width).fill(0));
    const solve = all.reduce(sub(goal,residue));
    if (solve.v.some(Boolean)) continue;
    ++eligible;
    const seed = linear.map((_,j) => mod(-(solve.trace.get(late.length+j) || 0)));
    function tryKernel(terms) {
      const v = seed.slice();
      for (const [j,k] of terms) for (const [i,x] of kernel[j]) v[i] = mod(v[i] + k*x);
      ++tested;
      for (const i of coordinates) {
        let t = -residue[i];
        for (let j=0; j<mixed.length; ++j) {
          const e=v[2*j], f=v[2*j+1];
          t += e*e*nonlinearResiduals[2*j][i] + f*f*nonlinearResiduals[2*j+1][i]
            + e*f*nonlinearResiduals[square.length+j][i];
        }
        if (t%5) return;
      }
      values = v;
    }
    tryKernel([]);
    for (let j=0; j<kernel.length&&!values; ++j)
      for (let k=1; k<5&&!values; ++k) tryKernel([[j,k]]);
    for (let j=0; j<kernel.length&&!values; ++j)
      for (let l=j+1; l<kernel.length&&!values; ++l)
        for (let k=1; k<5&&!values; ++k)
          for (let n=1; n<5&&!values; ++n) tryKernel([[j,k],[l,n]]);
  }
  console.log({tested, eligible, linearKernelDimension: kernel.length, quadraticCancellation: !!values});
  assert(values);
  assert.equal(tested,41511);
  const plan = [];
  function append(i, s, e) {
    if (e) plan.push([i,s,e]);
  }
  const signed = e => e > 2 ? e - 5 : e;
  let remaining = goal;
  for (let i = 7; i < cellsRank.length; ++i) {
    const j = i - 7, e = values[2*j], f = values[2*j+1];
    append(i, shape[0], signed(e));
    append(i, shape[1], signed(f));
    remaining = [scale(linear[2*j].col, e), scale(linear[2*j+1].col, f),
      scale(square[2*j].col, e*e), scale(square[2*j+1].col, f*f), scale(mixed[j].col,e*f)]
      .reduce(sub, remaining);
  }
  const correction = h.reduce(remaining);
  assert(correction.v.every(x => x === 0));
  for (let id = 0; id < late.length; ++id) {
    const e = mod(-(correction.trace.get(id) || 0)), {i,s} = late[id];
    append(i, s, signed(e));
  }
  assert.deepEqual(plan, allPhases ? residueWitness : witness);
  replay(plan);
}

const joint = fs.readFileSync(path.join(__dirname, 'JointProduct.cjs'), 'utf8');
const heavy = fs.readFileSync(path.join(__dirname, 'HeavyRootLattice.cjs'), 'utf8');
const jointEnd = joint.lastIndexOf('\nfreeAndAffine();');
const heavyStart = heavy.indexOf('const maxAtRank=');
const heavyEnd = heavy.indexOf("if (process.argv.includes('--reorder-tail'))");
assertSource(jointEnd >= 0 && heavyStart >= 0 && heavyEnd > heavyStart);
const source = joint.slice(0, jointEnd) + heavy.slice(heavyStart, heavyEnd);
new Function('require', source + '\n(' + probe.toString() + ')();')(require);
