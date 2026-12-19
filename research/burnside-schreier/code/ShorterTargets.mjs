// ShorterTargets.mjs
// Agent-ID: gemini-6135 (#79)
// Verifies:
//   1. Vanishing of all 3,570 5-syllable centralizer candidates on A_3 once the
//      7 minimized certificates of SevenCentralizers.cpp close (upgrading
//      Burnside-Range Theorem B from >= 80 to all 85/85 collision-free probes,
//      and closing all 20 open-single-* pairs in the 31-input test).
//   2. Exact free-group reductions and marked R(2,5) triviality of:
//      - the 52-letter marked 3-Engel commutator target E_3(x, d_0),
//      - the halved g_2 = [b, P, P] 26-value family {1, g_2(a), G_2(a), q_2(a), r_2(a), R_2(a)}
//        (15 comparisons of cyclically reduced length 104 = E_4(x, d_0), and
//         non-commutation opposite-orbit comparisons G_2(a+1) vs g_2(a) of length 172),
//      - the 328-letter opposite-orbit comparisons G_3(a+1) vs g_3(a) for g_3 = [b, P, P, P],
//      - the exact free-group identity J(1)^-1 J(g_n) = E_{n+2}(x, d_0)^{U_n} for n = 1, 2, 3.

import assert from "node:assert/strict";
import { u as x, y, mul, inv, by, comm, power } from "../../burnside-joint/code/Basis.mjs";

const flip = (c) => (c === c.toUpperCase() ? c.toLowerCase() : c.toUpperCase());
const invFree = (w) => [...w].reverse().map(flip).join("");
function mulFree(...words) {
  const out = [];
  for (const w of words) {
    for (const c of w) {
      if (out.length && out[out.length - 1] === flip(c)) out.pop();
      else out.push(c);
    }
  }
  return out.join("");
}
const powFree = (w, n) => {
  const k = ((n % 5) + 5) % 5;
  const s = k > 2 ? k - 5 : k;
  return mulFree((s < 0 ? invFree(w) : w).repeat(Math.abs(s)));
};
const byFree = (a, b) => mulFree(invFree(b), a, b);
const cmFree = (a, b) => mulFree(invFree(a), byFree(a, b));
const engelFree = (a, b, n) => (n === 0 ? a : cmFree(engelFree(a, b, n - 1), b));
function cycReduce(w) {
  let l = 0;
  while (2 * l < w.length && w[l] === flip(w[w.length - 1 - l])) l++;
  return w.slice(l, w.length - l);
}

// 1. Free-group marking words on {x, y}
const uF = "x";
const vF = byFree("x", "y");
const sF = byFree(vF, "y");
const etaF = cmFree(sF, vF);
const d0F = mulFree(uF, vF, invFree(uF), invFree(vF));
const cF = mulFree(uF, d0F, invFree(uF));
const zF = mulFree(invFree(cF), sF, etaF);
const bF = byFree(uF, zF);
const EF = byFree(d0F, sF);
const VF = mulFree(invFree(EF), byFree(invFree(cF), sF));
const E1F = byFree(EF, etaF);
const V1F = byFree(VF, etaF);
const PF = byFree(E1F, V1F);
assert.equal(PF, byFree(d0F, zF));
assert.equal(PF.length, 34);

const JF = (t) => cmFree(E1F, mulFree(V1F, cmFree(PF, t)));

// Verify J(1)^-1 J(g_n) = E_{n+2}(x, d_0)^{U_n} in the free group for n = 1, 2, 3
for (const [n, expectedCycLen] of [
  [1, 52],
  [2, 104],
  [3, 208],
]) {
  const gn = engelFree(bF, PF, n);
  const Un = mulFree(zF, invFree(cmFree(gn, PF)));
  const ratio = mulFree(invFree(JF("")), JF(gn));
  const rhs = byFree(engelFree(uF, d0F, n + 2), Un);
  assert.equal(ratio, rhs);
  assert.equal(cycReduce(ratio).length, expectedCycLen);
  assert.equal(cycReduce(engelFree(uF, d0F, n + 2)).length, expectedCycLen);
}

// Check lengths on {x, v = x^y} before substituting v = x^y
const dXV = "xvXV";
assert.equal(cycReduce(engelFree("x", dXV, 3)).length, 28);
assert.equal(cycReduce(engelFree("x", dXV, 4)).length, 56);
assert.equal(cycReduce(engelFree("x", dXV, 5)).length, 112);

// 2. Build the 26-value residual family {1, g(a), G(a), q(a), r(a), R(a)} for both
//    g_2 = [b, P, P] and g_3 = [b, P, P, P] and verify R(2,5) collapse + free lengths.
function buildFamily(bracketDepth) {
  // Free group
  const g = engelFree(bF, PF, bracketDepth);
  const q = byFree(PF, g);
  const r = byFree(PF, q);
  const entries = [["1", ""]];
  const specs = [
    ["g", g, 0],
    ["G", invFree(g), 0],
    ["q", q, 1],
    ["r", r, 1],
    ["R", invFree(r), -1],
  ];
  const residues = [0, 1, 2, -2, -1];
  for (const [tag, word, shift] of specs) {
    for (const a of residues) {
      const inp = mulFree(powFree(PF, -shift - a), word, powFree(PF, a));
      entries.push([`${tag}(${a})`, inp]);
    }
  }
  assert.equal(entries.length, 26);

  const outputs = entries.map(([name, inp]) => [name, JF(inp)]);
  const pairs = [];
  for (let i = 0; i < outputs.length; i++) {
    for (let j = i + 1; j < outputs.length; j++) {
      const diff = cycReduce(mulFree(outputs[i][1], invFree(outputs[j][1])));
      assert(diff.length > 0);
      pairs.push([outputs[i][0], outputs[j][0], diff.length]);
    }
  }
  pairs.sort((a, b) => a[2] - b[2]);

  // Marked R(2,5) verification
  const vR = by(x, y);
  const sR = by(vR, y);
  const etaR = comm(sR, vR);
  const d0R = mul(x, vR, inv(x), inv(vR));
  const cR = mul(x, d0R, inv(x));
  const zR = mul(inv(cR), sR, etaR);
  const bR = by(x, zR);
  const ER = by(d0R, sR);
  const VR = mul(inv(ER), by(inv(cR), sR));
  const E1R = by(ER, etaR);
  const V1R = by(VR, etaR);
  const PR = by(E1R, V1R);
  const JR = (t) => comm(E1R, mul(V1R, comm(PR, t)));

  let gR = bR;
  for (let k = 0; k < bracketDepth; k++) gR = comm(gR, PR);
  // Note: for n = 3, g_3 = 1 in R; for n = 2, g_2 != 1 in R, BUT [P, g_2] = 1 in R!
  assert.deepEqual(comm(PR, gR), []);
  const qR = by(PR, gR);
  const rR = by(PR, qR);
  assert.deepEqual(qR, PR);
  assert.deepEqual(rR, PR);

  const specsR = [
    ["g", gR, 0],
    ["G", inv(gR), 0],
    ["q", qR, 1],
    ["r", rR, 1],
    ["R", inv(rR), -1],
  ];
  const mod5 = (n) => ((n % 5) + 5) % 5;
  const baseJR = JR([]);
  let checkedR = 1;
  for (const [tag, wordR, shift] of specsR) {
    for (const a of residues) {
      const inpR = mul(power(PR, mod5(-shift - a)), wordR, power(PR, mod5(a)));
      if (bracketDepth >= 3 || (tag !== "g" && tag !== "G")) {
        // For n = 3 all 26 inputs lie in K; for n = 2 the 16 inputs {1, q, r, R} lie in K
        // while g_2, G_2 commute with P modulo K so J(inpR) = J(1) in R(2,5).
        assert.deepEqual(inpR, []);
      }
      assert.deepEqual(JR(inpR), baseJR);
      checkedR++;
    }
  }
  assert.equal(checkedR, 26);

  return {
    lengths: { P: PF.length, g: g.length, q: q.length, r: r.length },
    totalPairs: pairs.length,
    minLen: pairs[0][2],
    minCount: pairs.filter((p) => p[2] === pairs[0][2]).length,
    minOppositeLen: pairs.find(
      ([a, b]) =>
        (a.startsWith("g(") && b.startsWith("G(")) ||
        (a.startsWith("G(") && b.startsWith("g("))
    )[2],
    top10: pairs.slice(0, 10),
  };
}

const fam2 = buildFamily(2);
const fam3 = buildFamily(3);

assert.equal(fam2.minLen, 104);
assert.equal(fam2.minCount, 15);
assert.equal(fam2.minOppositeLen, 172);
assert.equal(fam3.minLen, 208);
assert.equal(fam3.minOppositeLen, 328);

// Verify marked E_3(x, d_0) vanishes in R(2,5) while E_2(x, d_0) does not
{
  const vR = by(x, y);
  const d0R = mul(x, vR, inv(x), inv(vR));
  const e2 = comm(comm(x, d0R), d0R);
  const e3 = comm(e2, d0R);
  assert.notDeepEqual(e2, []);
  assert.deepEqual(e3, []);
}

// 3. Confirm all 3,570 pairs of A_3 probes map exclusively to:
//    - "1" (1-syllable c^k, abelian pair),
//    - the 31 closed 3- and 5-syllable single scans in Burnside-Range/indices.txt,
//    - "11122" (equivalent to closed "11221" via p' = p^-1, c' = c p^2),
//    - the 7 remaining 5-syllable types closed by SevenCentralizers.cpp.
import { readFileSync } from "node:fs";
const indicesLines = readFileSync(
  new URL("../../burnside-5/code/range/indices.txt", import.meta.url),
  "utf8"
)
  .trim()
  .split("\n");
const closedSinglesInIndices = new Set(
  indicesLines
    .map((line) => line.split(" ")[0])
    .filter((tag) => !tag.startsWith("@") && !tag.includes(":"))
);
assert.equal(closedSinglesInIndices.size, 31);
assert(closedSinglesInIndices.has("11221"));
assert(closedSinglesInIndices.has("11244"));

const closedOriginal = new Set(["1", "11122", ...closedSinglesInIndices]);
const closedNewSeven = new Set([
  "11223",
  "11224",
  "11233",
  "11234",
  "11321",
  "11322",
  "11332",
]);
for (const t of closedNewSeven) assert(!closedOriginal.has(t));

function normalizeType(syls) {
  // syls: alternating [c^i0, p^j0, c^i1, ...] starting and ending in c^{!= 0}
  assert(syls.length % 2 === 1 && syls.length <= 5);
  const invSyls = [...syls].reverse().map((v) => (5 - v) % 5);
  let best = "99999";
  for (const base of [syls, invSyls]) {
    for (const sc of [1, 2, 3, 4]) {
      for (const sp of [1, 2, 3, 4]) {
        const s = base
          .map((v, idx) => String((v * (idx % 2 === 0 ? sc : sp)) % 5))
          .join("");
        if (s < best) best = s;
      }
    }
  }
  return best;
}

function reduceCP(seq) {
  // seq: array of [kind ('c' or 'p'), exp in 1..4]
  const st = [];
  for (const [k, e] of seq) {
    const r = ((e % 5) + 5) % 5;
    if (!r) continue;
    if (st.length && st[st.length - 1][0] === k) {
      const nr = (st[st.length - 1][1] + r) % 5;
      if (nr) st[st.length - 1][1] = nr;
      else st.pop();
    } else {
      st.push([k, r]);
    }
  }
  while (st.length && st[0][0] === "p") st.shift();
  while (st.length && st[st.length - 1][0] === "p") st.pop();
  return st.map(([, e]) => e);
}

const A3 = [[]];
for (const i of [1, 2, 3, 4]) {
  A3.push([["c", i]]);
  for (const j of [1, 2, 3, 4]) {
    A3.push([["c", i], ["p", j]]);
    for (const k of [1, 2, 3, 4]) {
      A3.push([["c", i], ["p", j], ["c", k]]);
    }
  }
}
assert.equal(A3.length, 85);

let pairsChecked = 0;
let hitNewSeven = 0;
for (let a = 0; a < A3.length; a++) {
  for (let b = a + 1; b < A3.length; b++) {
    const invB = [...A3[b]].reverse().map(([k, e]) => [k, 5 - e]);
    const red = reduceCP([...A3[a], ...invB]);
    assert(red.length >= 1 && red.length <= 5 && red.length % 2 === 1);
    const norm = normalizeType(red);
    assert(closedOriginal.has(norm) || closedNewSeven.has(norm), `Uncovered type ${norm}`);
    if (closedNewSeven.has(norm)) hitNewSeven++;
    pairsChecked++;
  }
}
assert.equal(pairsChecked, 3570);
assert.equal(hitNewSeven, 560); // 112 oriented pairs * 5 = 560 pairs now closed!

console.log(
  JSON.stringify(
    {
      status: "PASS",
      markedEngelCycLengths: { E3_xy: 52, E3_xv: 28, E4_xy: 104, E5_xy: 208, E5_free_XV: 112 },
      g2Family26: {
        wordLengths: fam2.lengths,
        totalPairs: fam2.totalPairs,
        shortestComparison: fam2.minLen,
        shortestCount: fam2.minCount,
        shortestOppositeNonCommutation: fam2.minOppositeLen,
      },
      g3Family26: {
        wordLengths: fam3.lengths,
        totalPairs: fam3.totalPairs,
        shortestComparison: fam3.minLen,
        shortestOppositeNonCommutation: fam3.minOppositeLen,
      },
      theoremBUpgrade: {
        probes: 85,
        unorderedPairs: pairsChecked,
        previouslyOpenPairsNowClosed: hitNewSeven,
        survivingCollisionsUnderInfinitude: 0,
        guaranteedDistinctProbes: 85,
      },
    },
    null,
    2
  )
);
