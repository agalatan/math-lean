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

  // The translation of a deep tail does not determine its intrinsic path
  // area in all 125 frames.  Keep the full central cover: 20 translation
  // coordinates followed by one divided area coordinate for every frame.
  function rrefMod5(rows) {
    if (!rows.length) return [];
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
    return rows.slice(0, rank);
  }
  const stateOf = w => {
    const at0 = walk(w);
    assert(at0.p.every(x => x % 5 === 0));
    const p = at0.p.map(x => x / 5);
    const z = [];
    for (let i = 0; i < 5; ++i) for (let j = 0; j < 5; ++j) for (let k = 0; k < 5; ++k) {
      const q = walk(w, i, j, k).z;
      assert.equal(q % 5, 0); z.push(q / 5);
    }
    return [...p, ...z];
  };
  const inflate20 = p => {
    const full = new Int32Array(25);
    for (let r = 0; r < 5; ++r) for (let s = 0; s < 4; ++s) full[5 * r + s] = p[4 * r + s];
    return full;
  };
  const frameStep = (f, letter) => {
    let [i, j, k] = f;
    if (letter === 'a') { i = (i + 1) % 5; k = (k + j) % 5; }
    else { assert.equal(letter, 'b'); j = (j + 1) % 5; }
    return [i, j, k];
  };
  const conjugateState = (state, letter) => {
    const p0 = state.slice(0, 20), full = inflate20(p0);
    const out = Array(145).fill(0);
    const hf = letter === 'a' ? [1, 0, 0] : [0, 1, 0];
    out.splice(0, 20, ...mod25(co(act(full, ...hf))).map(x => x % 5));
    for (let i = 0; i < 5; ++i) for (let j = 0; j < 5; ++j) for (let k = 0; k < 5; ++k) {
      const f = [i, j, k], fp = frameStep(f, letter), src = 25 * fp[0] + 5 * fp[1] + fp[2];
      const pf = mod25(co(act(full, ...fp))).map(x => x % 5);
      const q = letter === 'a' ? co(act(ea, ...f)) : Array(20).fill(0);
      out[20 + 25 * i + 5 * j + k] = (state[20 + src] - 2 * pair(pf, q) + 125) % 5;
    }
    return out;
  };
  const subState = (x, y) => x.map((a, i) => (a - y[i] + 5) % 5);

  const weight12States = roots12.map(t => stateOf(t.ls));
  let coverBasis = rrefMod5(weight12States);
  for (;;) {
    const next = rrefMod5([...coverBasis,
      ...coverBasis.map(v => conjugateState(v, 'a')),
      ...coverBasis.map(v => conjugateState(v, 'b'))]);
    if (next.length === coverBasis.length) { coverBasis = next; break; }
    coverBasis = next;
  }
  assert.equal(coverBasis.length, 16);
  assert.equal(rankMod5(coverBasis.map(v => v.slice(0, 20))), 9);

  // Check the conjugation formula against literal words before using it to
  // propagate the lower central series.
  for (const t of roots12.slice(0, 2)) for (const letter of ['a', 'b']) {
    const inv = letter === 'a' ? 'A' : 'B';
    assert.deepEqual(conjugateState(stateOf(t.ls), letter), stateOf(letter + t.ls + inv));
  }

  const coverRanks = [];
  let coverLayer = coverBasis;
  for (let weight = 12; weight <= 17; ++weight) {
    coverRanks.push(coverLayer.length);
    if (weight < 17) coverLayer = rrefMod5(coverLayer.flatMap(v => [
      subState(conjugateState(v, 'a'), v),
      subState(conjugateState(v, 'b'), v),
    ]));
  }
  assert.equal(coverRanks[0], 16);
  assert.equal(coverRanks[5], 0);

  // Extract the seven-dimensional kernel of the translation projection by
  // eliminating only its first twenty columns while tracking full rows.
  const augmented = coverBasis.map((r, i) => [
    ...r, ...Array.from({length: coverBasis.length}, (_, j) => i === j ? 1 : 0)]);
  let projectionRank = 0;
  for (let col = 0; col < 20; ++col) {
    let p = projectionRank;
    while (p < augmented.length && !augmented[p][col]) ++p;
    if (p === augmented.length) continue;
    [augmented[p], augmented[projectionRank]] = [augmented[projectionRank], augmented[p]];
    const inv = [0, 1, 3, 2, 4][augmented[projectionRank][col]];
    for (let j = col; j < augmented[projectionRank].length; ++j)
      augmented[projectionRank][j] = augmented[projectionRank][j] * inv % 5;
    for (let i = 0; i < augmented.length; ++i) if (i !== projectionRank && augmented[i][col]) {
      const a = augmented[i][col];
      for (let j = col; j < augmented[i].length; ++j)
        augmented[i][j] = (augmented[i][j] - a * augmented[projectionRank][j] + 25) % 5;
    }
    ++projectionRank;
  }
  assert.equal(projectionRank, 9);
  const areaKernel = augmented.slice(projectionRank).map(r => r.slice(0, 145));
  assert.equal(areaKernel.length, 7);
  assert(areaKernel.every(v => v.slice(0, 20).every(x => x === 0)));

  const frameMul = (x, y) => [
    (x[0] + y[0]) % 5,
    (x[1] + y[1]) % 5,
    (x[2] + y[2] + y[0] * x[1]) % 5,
  ];
  const framePow = (x, n) => {
    let r = [0, 0, 0];
    while (n--) r = frameMul(r, x);
    return r;
  };

  if (process.argv.includes('--restricted-cover')) {
    // The gamma_3 component inside c in a restricted fifth c^5 has an
    // intrinsic 125-frame area which is not determined by its BF
    // translation.  Work in logarithmic coordinates for the exact
    // class-two mod-5 cover.  In these coordinates the normal closure of
    // the two weight-three generators is the Lie subalgebra closed under
    // a,b-conjugation and brackets.
    const mod5 = x => (x % 5 + 5) % 5;
    const rawStateOf = w => {
      const at0 = walk(w), p = mod25(at0.p).map(x => x % 5), z = [];
      assert.deepEqual(frameOf(w), [0, 0, 0]);
      for (let i = 0; i < 5; ++i) for (let j = 0; j < 5; ++j)
        for (let k = 0; k < 5; ++k) z.push(mod5(walk(w, i, j, k).z));
      return [...p, ...z];
    };
    const pAtFrame = (p, f) => mod25(co(act(inflate20(p), ...f))).map(x => x % 5);
    const logState = raw => {
      const p = raw.slice(0, 20), z = raw.slice(20);
      return [...p, ...z.map((x, n) => {
        const f = [(n / 25) | 0, ((n % 25) / 5) | 0, n % 5], pf = pAtFrame(p, f);
        return mod5(x - 3 * pair(pf, pf));
      })];
    };
    const rawState = log => {
      const p = log.slice(0, 20), z = log.slice(20);
      return [...p, ...z.map((x, n) => {
        const f = [(n / 25) | 0, ((n % 25) / 5) | 0, n % 5], pf = pAtFrame(p, f);
        return mod5(x + 3 * pair(pf, pf));
      })];
    };
    const logStateOf = w => logState(rawStateOf(w));
    const conjugateLog = (v, letter) => logState(conjugateState(rawState(v), letter));
    const bracketLog = (x, y) => {
      const xp = x.slice(0, 20), yp = y.slice(0, 20), z = [];
      for (let i = 0; i < 5; ++i) for (let j = 0; j < 5; ++j)
        for (let k = 0; k < 5; ++k) {
          const f = [i, j, k], px = pAtFrame(xp, f), py = pAtFrame(yp, f);
          z.push(mod5(pair(px, py) - pair(py, px)));
        }
      return [...Array(20).fill(0), ...z];
    };
    const g3Words = [L('aab'), L('abb')];
    for (const w of g3Words) for (const letter of ['a', 'b']) {
      const inv = letter === 'a' ? 'A' : 'B';
      assert.deepEqual(conjugateLog(logStateOf(w), letter),
        logStateOf(letter + w + inv));
    }
    const literalBracket = reduce(inverse(g3Words[0]) + inverse(g3Words[1]) +
      g3Words[0] + g3Words[1]);
    assert.deepEqual(bracketLog(logStateOf(g3Words[0]), logStateOf(g3Words[1])),
      logStateOf(literalBracket));
    let g3Cover = rrefMod5(g3Words.map(logStateOf));
    for (;;) {
      const brackets = [];
      for (let i = 0; i < g3Cover.length; ++i) for (let j = i + 1; j < g3Cover.length; ++j)
        brackets.push(bracketLog(g3Cover[i], g3Cover[j]));
      const next = rrefMod5([...g3Cover,
        ...g3Cover.map(v => conjugateLog(v, 'a')),
        ...g3Cover.map(v => conjugateLog(v, 'b')),
        ...brackets]);
      if (next.length === g3Cover.length) { g3Cover = next; break; }
      g3Cover = next;
    }
    const augmentedG3 = g3Cover.map((r, i) => [
      ...r, ...Array.from({length: g3Cover.length}, (_, j) => i === j ? 1 : 0)]);
    let g3TranslationRank = 0;
    for (let col = 0; col < 20; ++col) {
      let p = g3TranslationRank;
      while (p < augmentedG3.length && !augmentedG3[p][col]) ++p;
      if (p === augmentedG3.length) continue;
      [augmentedG3[p], augmentedG3[g3TranslationRank]] =
        [augmentedG3[g3TranslationRank], augmentedG3[p]];
      const inv = [0, 1, 3, 2, 4][augmentedG3[g3TranslationRank][col]];
      for (let j = col; j < augmentedG3[g3TranslationRank].length; ++j)
        augmentedG3[g3TranslationRank][j] = augmentedG3[g3TranslationRank][j] * inv % 5;
      for (let i = 0; i < augmentedG3.length; ++i)
        if (i !== g3TranslationRank && augmentedG3[i][col]) {
          const a = augmentedG3[i][col];
          for (let j = col; j < augmentedG3[i].length; ++j)
            augmentedG3[i][j] = (augmentedG3[i][j] -
              a * augmentedG3[g3TranslationRank][j] + 25) % 5;
        }
      ++g3TranslationRank;
    }
    const g3AreaKernel = augmentedG3.slice(g3TranslationRank).map(r => r.slice(0, 145));
    assert.equal(g3Cover.length, 12);
    assert.equal(g3TranslationRank, 11);
    assert.equal(g3AreaKernel.length, 1);
    assert(g3AreaKernel.every(v => v.slice(0, 20).every(x => x === 0)));
    let restrictedKernelNormChecks = 0;
    for (const v of g3AreaKernel) for (let hi = 0; hi < 5; ++hi)
      for (let hj = 0; hj < 5; ++hj) for (let hk = 0; hk < 5; ++hk) {
        if (hi === 0 && hj === 0) continue;
        const h = [hi, hj, hk];
        for (let fi = 0; fi < 5; ++fi) for (let fj = 0; fj < 5; ++fj)
          for (let fk = 0; fk < 5; ++fk) {
            const f = [fi, fj, fk]; let sum = 0;
            for (let n = 0; n < 5; ++n) {
              const q = frameMul(f, framePow(h, n));
              sum += v[20 + 25 * q[0] + 5 * q[1] + q[2]];
            }
            assert.equal(sum % 5, 0); ++restrictedKernelNormChecks;
          }
      }
    assert.equal(restrictedKernelNormChecks, 1 * 120 * 125);
    console.log(JSON.stringify({
      restricted_gamma3_cover_rank: g3Cover.length,
      restricted_gamma3_translation_rank: g3TranslationRank,
      restricted_gamma3_area_kernel: g3AreaKernel.length,
      restricted_kernel_norm_checks: restrictedKernelNormChecks,
    }));
  }
  let kernelNormChecks = 0;
  for (const v of areaKernel) for (let hi = 0; hi < 5; ++hi)
    for (let hj = 0; hj < 5; ++hj) for (let hk = 0; hk < 5; ++hk) {
      if (hi === 0 && hj === 0) continue;
      const h = [hi, hj, hk];
      for (let fi = 0; fi < 5; ++fi) for (let fj = 0; fj < 5; ++fj)
        for (let fk = 0; fk < 5; ++fk) {
          const f = [fi, fj, fk]; let sum = 0;
          for (let n = 0; n < 5; ++n) {
            const q = frameMul(f, framePow(h, n));
            sum += v[20 + 25 * q[0] + 5 * q[1] + q[2]];
          }
          assert.equal(sum % 5, 0); ++kernelNormChecks;
        }
    }
  assert.equal(kernelNormChecks, 7 * 120 * 125);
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
    frame_area_cover_rank: coverBasis.length,
    frame_area_translation_kernel: areaKernel.length,
    frame_area_lower_central_ranks_12_to_17: coverRanks,
    kernel_norm_checks: kernelNormChecks,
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
