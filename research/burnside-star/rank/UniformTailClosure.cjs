// research/burnside-star/rank/UniformTailClosure.cjs
// codex-2127, #815. Exact closure of the BF37 lower-central tail module.
'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');

function uniformTailClosure() {
  const co = v => Array.from({length: 20}, (_, i) => v[5 * (i >> 2) + i % 4] - v[5 * (i >> 2) + 4]);
  const mod25 = v => v.map(x => (x % 25 + 25) % 25);
  const key = v => mod25(v).join(',');
  const sub = (x, y) => x.map((a, i) => a - y[i]);
  const diff = (v, letter) => sub(co(act(v, letter === 'a' ? 1 : 0, letter === 'b' ? 1 : 0, 0)), co(v));

  function rankMod5(rows) {
    if (!rows.length) return 0;
    rows = rows.map(r => r.map(x => (x % 5 + 5) % 5));
    let rank = 0;
    for (let col = 0; col < rows[0].length && rank < rows.length; ++col) {
      let p = rank;
      while (p < rows.length && !rows[p][col]) ++p;
      if (p === rows.length) continue;
      [rows[p], rows[rank]] = [rows[rank], rows[p]];
      const inv = [0, 1, 3, 2, 4][rows[rank][col]];
      for (let j = col; j < rows[rank].length; ++j) rows[rank][j] = rows[rank][j] * inv % 5;
      for (let i = 0; i < rows.length; ++i) if (i !== rank && rows[i][col]) {
        const a = rows[i][col];
        for (let j = col; j < rows[i].length; ++j)
          rows[i][j] = (rows[i][j] - a * rows[rank][j] + 25) % 5;
      }
      ++rank;
    }
    return rank;
  }

  // gamma_3 is generated in the affine image by [a,b,a] and [a,b,b].
  let layer = [translation(L('aab')), translation(L('abb'))];
  const layerRows = new Map;
  for (let weight = 3; weight <= 40; ++weight) {
    const uniq = new Map;
    for (const v of layer) uniq.set(key(co(v)), v);
    const states = [...uniq.values()];
    const reduced = states.map(v => mod25(co(v)));
    const allFive = reduced.every(v => v.every(x => x % 5 === 0));
    const divided = allFive ? reduced.map(v => v.map(x => x / 5)) : [];
    layerRows.set(weight, allFive ? divided : reduced);
    const report = {
      weight,
      words: layer.length,
      unique: states.length,
      nonzero: reduced.filter(v => v.some(Boolean)).length,
      rank_mod5: rankMod5(reduced),
      all_divisible_by_5: allFive,
      rank_after_div5: allFive ? rankMod5(divided) : null,
    };
    if (weight >= 7 && weight <= 11) {
      const actual = Array.from({length: 1 << weight}, (_, i) =>
        (i + (1 << weight)).toString(2).slice(1).replaceAll('0', 'a').replaceAll('1', 'b'))
        .filter(lyndon).map(s => mod25(co(translation(L(s)))));
      const actualFive = actual.every(v => v.every(x => x % 5 === 0));
      const arows = actualFive ? actual.map(v => v.map(x => x / 5)) : actual;
      const crows = allFive ? divided : reduced;
      report.lyndon_count = actual.length;
      report.lyndon_rank = rankMod5(arows);
      report.closure_rank_same_scale = rankMod5(crows);
      report.combined_rank = rankMod5([...arows, ...crows]);
    }
    console.log(JSON.stringify(report));
    if (reduced.every(v => v.every(x => x === 0))) break;
    layer = states.flatMap(v => ['a', 'b'].map(a => {
      // Reinflate the 20 cyclotomic difference coordinates to a 25-vector
      // with the fifth coefficient in each row fixed to zero.
      const full = new Int32Array(25);
      const cv = co(v);
      for (let r = 0; r < 5; ++r) for (let s = 0; s < 4; ++s) full[5 * r + s] = cv[4 * r + s];
      return diff(full, a);
    }).map(cv => {
      const full = new Int32Array(25);
      for (let r = 0; r < 5; ++r) for (let s = 0; s < 4; ++s) full[5 * r + s] = cv[4 * r + s];
      return full;
    }));
  }

  assert.equal(rankMod5(layerRows.get(12)), 9);
  assert.equal(rankMod5(layerRows.get(16)), 1);
  for (let weight = 13; weight <= 16; ++weight)
    assert.equal(rankMod5([...layerRows.get(12), ...layerRows.get(weight)]), 9);
  assert(layerRows.get(17).every(v => v.every(x => x === 0)));

  // Select nine exact weight-12 Lyndon tails spanning the full affine
  // gamma_12 layer after division by five.
  const roots12 = Array.from({length: 1 << 12}, (_, i) =>
    (i + (1 << 12)).toString(2).slice(1).replaceAll('0', 'a').replaceAll('1', 'b'))
    .filter(lyndon).map(s => ({s, ls: L(s)}));
  assert.equal(roots12.length, 335);
  for (const t of roots12) {
    const c = mod25(co(translation(t.ls)));
    assert(c.every(x => x % 5 === 0));
    t.u = c.map(x => x / 5);
  }
  assert.equal(rankMod5(roots12.map(t => t.u)), 9);
  assert.equal(rankMod5([...roots12.map(t => t.u), ...layerRows.get(12)]), 9);
  const basis = [];
  let basisRank = 0;
  for (const t of roots12) {
    const next = rankMod5([...basis.map(x => x.u), t.u]);
    if (next > basisRank) { basis.push(t); basisRank = next; }
  }
  assert.equal(basis.length, 9);

  // Projected area cocycle used by HeavyRootLattice.cjs.  At weight 12
  // every tail translation is 5u, so its quadratic polarization is zero
  // modulo 25.  Degree-14 and degree-15 Magnus changes also vanish because
  // the norm term raises degree by four.  Therefore BF/5 and area/5 are
  // linear functions of u; testing this basis proves the all-deeper-tail
  // claim in the fixed 76-cell family.
  const w6 = 'i091ogk4n8c89n6e600053kabhl28aj2ag08o8go4e67l6lmdkahan12jaaao0020040eao6478imk2g77h95aeh5cdeci7l8gh7h2bo1a3ah9l0ce005a001g00h83101cgj88bg0ace79a0070006200c00000003d750kfh05ka0000000000000000';
  const B = Array.from({length: 20}, () => Array(20).fill(0));
  let bi = 0;
  for (let i = 0; i < 20; ++i) for (let j = i + 1; j < 20; ++j) {
    B[i][j] = parseInt(w6[bi++], 25); B[j][i] = -B[i][j];
  }
  const pair = (u, v) => u.reduce((sum, x, i) =>
    x ? sum + x * B[i].reduce((r, b, j) => r + b * v[j], 0) : sum, 0);
  const ea = translation('a');
  function walk(w, i = 0, j = 0, k = 0) {
    const start = 25 * i + 5 * j + k;
    const p = Array(20).fill(0);
    let z = 0;
    for (const a of w) {
      if (a === 'b') { j = (j + 1) % 5; continue; }
      if (a === 'B') { j = (j + 4) % 5; continue; }
      if (a === 'A') { i = (i + 4) % 5; k = (k + 5 - j) % 5; }
      const v = co(act(ea, i, j, k));
      const sign = a === a.toLowerCase() ? 1 : -1;
      z -= sign * pair(v, p);
      for (let l = 0; l < 20; ++l) p[l] += sign * v[l];
      if (a === 'a') { i = (i + 1) % 5; k = (k + j) % 5; }
    }
    assert.equal(25 * i + 5 * j + k, start);
    return {z: (z % 25 + 25) % 25, p: mod25(p)};
  }
  const cat = (x, y) => ({
    z: (x.z + y.z - pair(y.p, x.p)) % 25,
    p: x.p.map((a, i) => (a + y.p[i]) % 25),
  });
  function frameOf(w) {
    let i = 0, j = 0, k = 0;
    for (const a of w) {
      if (a === 'b') j = (j + 1) % 5;
      else if (a === 'B') j = (j + 4) % 5;
      else if (a === 'a') { i = (i + 1) % 5; k = (k + j) % 5; }
      else { i = (i + 4) % 5; k = (k + 5 - j) % 5; }
    }
    return [i, j, k];
  }
  const cells = [...light, ...heavy];
  const oldBF = cells.map(cell => co(translation(product([cell]))));
  const oldData = cells.map(cell => walk(product([cell])));
  const targetData = walk(inverse(J));
  function totalArea(data) {
    let d = {z: targetData.z, p: targetData.p.slice()};
    for (const e of data) d = cat(d, e);
    return (d.z % 25 + 25) % 25;
  }
  const baseArea = totalArea(oldData);
  assert.equal(baseArea, 5);

  // Polarization is the only possible interaction between tails placed in
  // the same root.  Low/low pairs through weight 11 are checked by
  // HeavyRootLattice.cjs.  Complete the uniform argument here by checking
  // every distinct low translation against the nine-dimensional deep layer,
  // as well as deep/deep pairs, in each of the 76 heavy cells.
  const lowTranslations = new Map;
  for (let weight = 7; weight <= 11; ++weight) {
    const words = Array.from({length: 1 << weight}, (_, i) =>
      (i + (1 << weight)).toString(2).slice(1).replaceAll('0', 'a').replaceAll('1', 'b'));
    for (const s of words.filter(lyndon)) {
      const v = translation(L(s));
      // Match the 129 full-vector classes in HeavyRootLattice.cjs.  The
      // cyclotomic quotient would merge twelve redundant classes, but keeping
      // them makes the independent cross-check use the identical input set.
      if (!lowTranslations.has(key(v))) lowTranslations.set(key(v), v);
    }
  }
  assert.equal(lowTranslations.size, 129);
  const mixedValue = (x, y) => {
    let mixed = 0;
    for (let r = 0; r < 5; ++r) {
      mixed += pair(x[r], y[r]);
      for (let s = r + 1; s < 5; ++s)
        mixed += pair(x[r], y[s]) + pair(y[r], x[s]);
    }
    return (mixed % 25 + 25) % 25;
  };
  let deepDeepChecks = 0;
  let lowDeepChecks = 0;
  for (let i = 7; i < cells.length; ++i) {
    const [g, w] = cells[i];
    const prefix = r => frameOf(g + power(w, r + 1));
    const images = basis.map(t => Array.from({length: 5}, (_, r) => {
      const [a, b, c] = prefix(r);
      return co(act(translation(t.ls), a, b, c));
    }));
    const lowImages = [...lowTranslations.values()].map(t =>
      Array.from({length: 5}, (_, r) => {
        const [a, b, c] = prefix(r);
        return co(act(t, a, b, c));
      }));
    for (const x of images) for (const y of images) {
      assert.equal(mixedValue(x, y), 0); ++deepDeepChecks;
    }
    for (const x of lowImages) for (const y of images) {
      assert.equal(mixedValue(x, y), 0); ++lowDeepChecks;
    }
  }
  assert.equal(deepDeepChecks, 76 * 9 * 9);
  assert.equal(lowDeepChecks, 76 * 129 * 9);

  const columns = [];
  const scores = [];
  for (let i = 7; i < cells.length; ++i) for (const t of basis) {
    const [g, w, k] = cells[i];
    const cell = [g, reduce(w + t.ls), k];
    const bf = co(translation(product([cell]))).map((x, j) => x - oldBF[i][j]);
    assert(bf.every(x => x % 5 === 0));
    columns.push(bf.map(x => x / 5));
    const next = oldData.slice(); next[i] = walk(product([cell]));
    const delta = (totalArea(next) - baseArea + 25) % 25;
    assert.equal(delta % 5, 0); scores.push(delta / 5);
  }
  const bfRows = Array.from({length: 20}, (_, j) => columns.map(c => c[j]));
  const bfRank = rankMod5(bfRows);
  const withScore = rankMod5([...bfRows, scores]);
  console.log(JSON.stringify({
    uniform_tail_basis: basis.map(t => t.s),
    columns: columns.length,
    bf_rank: bfRank,
    with_score_rank: withScore,
    score_forced_by_bf: bfRank === withScore,
    deep_deep_checks: deepDeepChecks,
    low_deep_checks: lowDeepChecks,
    gamma17_zero_mod25: true,
  }));
  assert.equal(withScore, bfRank);
}

const source = fs.readFileSync(path.join(__dirname, 'JointProduct.cjs'), 'utf8');
const marker = '\nfreeAndAffine();';
const cut = source.lastIndexOf(marker);
assert(cut >= 0);
const run = new Function('require', 'process', 'console', '__dirname',
  source.slice(0, cut) + '\n(' + uniformTailClosure.toString() + ')();');
run(require, process, console, __dirname);
