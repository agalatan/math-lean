// MinimalBasisM.mjs
// Agent-ID: gemini-6135 (#79)
// Constructive 25-coset Reidemeister-Schreier edge solver on M = <x, x^y, x^(y^2)> ([X : M] = 25, [B : M] = 125).
// 1. Solves all 250/250 directed Schreier edges purely by 1-unknown Dijkstra deductions from |r| <= 3 row norms.
// 2. Extracts 24 explicit {a, b, c} relations (9 seeds under TripleSeven's 7 substitution symmetries) whose
//    normal closure + E_5 collapses M / gamma_8(M) from TripleSeven's 5^88 ([3,3,8,16,20,33,5]) all the way
//    to 5^31 = |M_R| ([3,3,8,8,5,4,0], gamma_7(M) perfect) WITHOUT using hww.json.
// 3. Identifies the exact shortest {a, b, c} fifth-power relation killing the c=1 (aaabb - aabab) obstruction
//    and verifies both the 3-factor shear factorization of g and uniform J-grid constancy on T_* through class 7.

import assert from 'node:assert/strict';

function genNorms(maxLen, minLen = 1) {
  const rel = [], w = [];
  function rec() {
    if (w.length >= minLen) {
      const t = w.slice().reverse().map(v => v ^ 1);
      let cmp = false;
      for (let i = 0; i < w.length; i++) if (w[i] !== t[i]) { cmp = w[i] < t[i]; break; }
      for (let k = 0; k <= 2; k++) if (k || cmp) {
        const z = [];
        for (let j = 0; j < 5; j++) for (const v of w) z.push((v + 2 * k * j) % 10);
        rel.push({ full: z, r: w.slice(), k });
      }
    }
    if (w.length === maxLen) return;
    for (let g = 0; g < 10; g++) {
      if (w.length && w.at(-1) === (g ^ 1)) continue;
      if (w.length >= 2 && w.at(-1) === g && w.at(-2) === g) continue;
      w.push(g); rec(); w.pop();
    }
  }
  rec();
  return rel;
}

const rel3 = genNorms(3, 1);
const flip = w => [...w].reverse().map(c => String.fromCharCode(c.charCodeAt(0) ^ 32)).join('');

function red5(w) {
  const st = [];
  for (let idx = 0; idx < w.length; idx++) {
    const c = w[idx], n = st.length;
    if (n > 0 && (st[n - 1].charCodeAt(0) ^ 32) === c.charCodeAt(0)) st.pop();
    else if (n >= 2 && st[n - 1] === c && st[n - 2] === c) {
      st.pop(); st.pop();
      const ic = String.fromCharCode(c.charCodeAt(0) ^ 32);
      st.push(ic, ic);
    } else st.push(c);
  }
  return st.join('');
}

function cycRed5(w) {
  let t = red5(w);
  while (t.length > 1 && (t.charCodeAt(0) ^ 32) === t.charCodeAt(t.length - 1)) t = t.slice(1, -1);
  return red5(t);
}

function canonRel(w) {
  const t = cycRed5(w);
  if (!t.length) return '';
  let best = null;
  for (const s of [t, flip(t)]) {
    for (let i = 0; i < s.length; i++) {
      const rot = red5(s.slice(i) + s.slice(0, i));
      if (best === null || rot.length < best.length || (rot.length === best.length && rot < best)) best = rot;
    }
  }
  return best;
}

// 1. Index-25 coset graph of M = <x_0, x_1, x_2> inside X = <x_0..x_4>
const edges = [Array(10).fill(0), Array(10).fill(0)], parent = [0, 1];
const fresh = () => { const id = parent.length; edges.push(Array(10).fill(0)); parent.push(id); return id; };
const root = i => { while (i !== parent[i]) i = parent[i] = parent[parent[i]]; return i; };
const step = (i, g) => root(edges[root(i)][g]);
function identify(a, b) {
  const pending = [[a, b]];
  while (pending.length) {
    let [s, t] = pending.pop(); s = root(s); t = root(t);
    if (s === t) continue;
    if (s < t) [s, t] = [t, s];
    parent[s] = t;
    for (let k = 0; k < 10; k++) {
      const u = edges[s][k], v = edges[t][k];
      if (!u) continue;
      if (v) pending.push([v, u]); else edges[t][k] = u;
    }
  }
}
function link(u, g, v) {
  u = root(u); v = root(v);
  let z = step(u, g); if (z) { identify(z, v); return; }
  z = step(v, g ^ 1); if (z) { identify(u, z); return; }
  edges[u][g] = v; edges[v][g ^ 1] = u;
}
function force(base, w) {
  let i = 0, j = w.length, s = base, t = base, h;
  while (i < j && (h = step(s, w[i]))) { s = h; i++; }
  if (i === j) { identify(s, base); return; }
  while (i + 1 < j && (h = step(t, w[j - 1] ^ 1))) { t = h; j--; }
  while (i + 1 < j) { const b = fresh(); link(s, w[i], b); s = b; i++; }
  link(s, w[i], t);
}
for (const g of [0, 2, 4]) force(1, [g]);
for (let i = 1; i < parent.length; i++) if (root(i) === i) for (const r of rel3) force(root(i), r.full);
const toDense = new Map([[root(1), 0]]);
for (let i = 1; i < parent.length; i++) if (root(i) === i && !toDense.has(i)) toDense.set(i, toDense.size);
assert.equal(toDense.size, 25);
const go = Array.from({ length: 25 }, () => Array(10).fill(0));
for (const [raw, idx] of toDense) for (let g = 0; g < 10; g++) go[idx][g] = toDense.get(step(raw, g));

// 2. Dijkstra 250/250 constructive {a, b, c} edge solver
const strVolt = Array.from({ length: 25 }, () => Array(10).fill(null));
const cosetRep = Array(25).fill(null);
cosetRep[0] = '';
const bfs = [0];
while (bfs.length) {
  const u = bfs.shift();
  for (const g of [6, 8, 7, 9, 0, 2, 4, 1, 3, 5]) {
    const v = go[u][g];
    if (cosetRep[v] === null) {
      cosetRep[v] = cosetRep[u] + 'aAbBcCdDeE'[g];
      strVolt[u][g] = '';
      strVolt[v][g ^ 1] = '';
      bfs.push(v);
    }
  }
}
const setStrEdge = (u, g, w) => {
  w = red5(w);
  strVolt[u][g] = w;
  strVolt[go[u][g]][g ^ 1] = red5(flip(w));
};
setStrEdge(0, 0, 'a'); setStrEdge(0, 2, 'b'); setStrEdge(0, 4, 'c');

while (true) {
  let bestLen = Infinity, bestU = -1, bestG = -1, bestWord = null;
  for (const ne of rel3) {
    const w = ne.full;
    for (let u0 = 0; u0 < 25; u0++) {
      let u = u0, unkCount = 0, unkPos = -1, unkU = -1, unkG = -1, sumLen = 0;
      for (let i = 0; i < w.length; i++) {
        const g = w[i];
        if (strVolt[u][g] === null) {
          if (++unkCount > 1) break;
          unkPos = i; unkU = u; unkG = g;
        } else {
          sumLen += strVolt[u][g].length;
          if (sumLen >= bestLen + 40) { unkCount = 99; break; }
        }
        u = go[u][g];
      }
      if (unkCount === 1) {
        let pref = '', suff = '';
        u = u0;
        for (let i = 0; i < unkPos; i++) { pref = red5(pref + strVolt[u][w[i]]); u = go[u][w[i]]; }
        u = go[unkU][unkG];
        for (let i = unkPos + 1; i < w.length; i++) { suff = red5(suff + strVolt[u][w[i]]); u = go[u][w[i]]; }
        const cand = red5(flip(pref) + flip(suff));
        if (cand.length < bestLen) { bestLen = cand.length; bestU = unkU; bestG = unkG; bestWord = cand; }
      }
    }
  }
  if (bestU < 0) break;
  setStrEdge(bestU, bestG, bestWord);
}

let solvedEdges = 0, maxEdgeLen = 0;
for (let u = 0; u < 25; u++) for (let g = 0; g < 10; g++) {
  assert(strVolt[u][g] !== null);
  solvedEdges++;
  if (strVolt[u][g].length > maxEdgeLen) maxEdgeLen = strVolt[u][g].length;
}
assert.equal(solvedEdges, 250);

const relMap = new Map();
for (const ne of rel3) {
  const w = ne.full, bl = w.length / 5;
  const seen = new Uint8Array(25);
  for (let u0 = 0; u0 < 25; u0++) {
    if (seen[u0]) continue;
    let u = u0, acc = '';
    for (let st = 0; st < 5; st++) {
      seen[u] = 1;
      for (let j = 0; j < bl; j++) {
        const g = w[st * bl + j];
        acc = red5(acc + strVolt[u][g]);
        u = go[u][g];
      }
    }
    if (acc.length > 0) {
      const c = canonRel(acc);
      if (c.length > 0 && !relMap.has(c)) {
        relMap.set(c, { len: c.length, r: ne.r.map(g => 'aAbBcCdDeE'[g]).join(''), k: ne.k, u0, rep: cosetRep[u0] });
      }
    }
  }
}
const candidates = [...relMap.entries()].sort((a, b) => a[0].length - b[0].length || (a[0] < b[0] ? -1 : 1));
assert.equal(candidates.length, 3861);

// 3. Exact class-7 Lie solver in (1 + J/J^8)^x (dim 3,280)
const N = 3280, start = [0, 1, 4, 13, 40, 121, 364, 1093, 3280], POW3 = [1, 3, 9, 27, 81, 243, 729, 2187];
const five = [0, 1, 2, 3, 4];
const vec = () => new Uint8Array(N);
const basis = i => { const x = vec(); x[i] = 1; return x; };
const lead = x => x.findIndex(Boolean);
const times = (x, m) => x.map(c => (c * m) % 5);
const plus = (x, m, y) => x.map((c, i) => (c + m * y[i]) % 5);
const depth = Array.from({ length: N }, (_, i) => start.findLastIndex(j => j <= i));
function mulAug(x, y) {
  const z = vec();
  for (let i = 1; i < 1093; i++) if (x[i]) {
    const end = start[8 - depth[i]], xi = x[i];
    for (let j = 1; j < end; j++) if (y[j]) {
      const k = i * POW3[depth[j]] + j;
      z[k] = (z[k] + xi * y[j]) % 5;
    }
  }
  return z;
}
const bracket = (x, y) => plus(mulAug(x, y), 4, mulAug(y, x));
const letter = [1, 2, 3].map(i => basis(i));
const alphabet = 'abcABC';
function word(w) {
  const x = basis(0);
  for (const c of w) {
    const j = (alphabet.indexOf(c) % 3) + 1;
    const a = alphabet.indexOf(c) < 3 ? [1, 1, 3, 1, 4, 0, 1] : [1, 4, 3, 4, 4, 0, 1];
    for (let i = 1092; i >= 0; i--) if (x[i])
      for (let k = i, h = 1; (k = 3 * k + j) < N && h <= 6; h++) x[k] = (x[k] + x[i] * a[h]) % 5;
  }
  x[0] = 0; return x;
}
const pos = 'abc'.split('').map(a => word(a)), neg = 'ABC'.split('').map(a => word(a));
const act = (v, a) => { const i = letter.indexOf(a), t = mulAug(neg[i], v); return plus(t, 1, mulAug(plus(v, 1, t), pos[i])); };
class LieSpace {
  constructor(isFree = false) { this.p = []; this.nz = []; this.isFree = isFree; }
  ranks() { return start.slice(1, 8).map((lo, i) => this.p.slice(lo, start[i + 2]).filter(Boolean).length); }
  reduce(w) {
    const x = w.slice();
    for (let i = 1; i < N; i++) if (x[i] && this.p[i]) {
      const c = 5 - x[i], b = this.p[i];
      for (const j of this.nz[i]) x[j] = (x[j] + c * b[j]) % 5;
    }
    return x;
  }
  contains(w) { return lead(this.reduce(w)) < 0; }
  add(w) {
    const v = this.reduce(w), i = lead(v);
    if (i < 0) return false;
    this.p[i] = times(v, [0, 1, 3, 2, 4][v[i]]);
    const nz = (this.nz[i] = []);
    for (let j = i; j < N; j++) if (v[j]) nz.push(j);
    return true;
  }
  ideal(w) {
    if (!this.add(w)) return;
    if (lead(w) >= 1093) return;
    for (const a of letter) this.ideal(this.isFree ? bracket(w, a) : act(w, a));
  }
}

const freeLie = new LieSpace(true);
for (const x of letter) freeLie.ideal(x);
const B2 = freeLie.p.slice(4, 13).filter(Boolean), C3 = freeLie.p.slice(13, 40).filter(Boolean);
const fifth = v => mulAug(mulAug(mulAug(v, v), mulAug(v, v)), v);
function buildE5() {
  const sp = new LieSpace(false);
  for (const i of five) for (const j of five) for (const k of five) {
    if ((i || j || k) !== 1) continue;
    const a = vec(); a[1] = i; a[2] = j; a[3] = k;
    sp.ideal(fifth(a));
    for (const t of C3) sp.ideal(fifth(plus(a, 1, t)));
    for (const t of B2) {
      sp.ideal(fifth(plus(a, 1, t))); sp.ideal(fifth(plus(a, 4, t)));
      for (const g of B2) sp.ideal(fifth(plus(plus(a, 1, t), 1, g)));
    }
  }
  return sp;
}

const sComm = (a, b) => flip(a) + flip(b) + a + b;
const sBy = (w, h) => flip(h) + w + h;
const kernelLie = new LieSpace(false);
for (const x of 'abc') {
  const ux = word(x.repeat(5));
  kernelLie.ideal(plus(plus(ux, 2, mulAug(ux, ux)), 2, mulAug(mulAug(ux, ux), ux)));
  for (const y of 'abc') if (x < y) {
    const uc = word(sComm(x, y));
    kernelLie.ideal(plus(plus(uc, 2, mulAug(uc, uc)), 2, mulAug(mulAug(uc, uc), uc)));
  }
}
const logWord = w => {
  const u = word(w), u2 = mulAug(u, u), u3 = mulAug(u2, u);
  assert.deepEqual([...u.slice(0, 4)], [0, 0, 0, 0]);
  const lv = plus(plus(u, 2, u2), 2, u3);
  assert(kernelLie.contains(lv));
  return lv;
};

const lieI = buildE5();
const chosen = [];
for (const [w, info] of candidates) {
  const lv = logWord(w);
  if (!lieI.contains(lv)) {
    lieI.ideal(lv);
    const q = kernelLie.ranks().map((x, i) => (i === 0 ? 3 : x - lieI.ranks()[i]));
    chosen.push({ w, info, q, sum: q.reduce((a, b) => a + b, 0) });
    if (q.join(',') === '3,3,8,8,5,4,0') break;
  }
}
assert.equal(chosen.length, 24);
assert.deepEqual(chosen.at(-1).q, [3, 3, 8, 8, 5, 4, 0]);

const lieE5 = buildE5();
const subst = (w, L) => [...w].map(t => (t < 'a' ? flip(L[t.toLowerCase()]) : L[t])).join('');
const dict = { rev: { a: 'c', b: 'b', c: 'a' }, dbl: { a: 'aa', b: 'bb', c: 'cc' } };
for (const z of ['a', 'b', 'abAB', sComm('abAB', 'a'), sComm('abAB', 'b')])
  dict[z] = { a: sBy('a', flip(z)), b: 'b', c: sBy('c', subst(z, { a: 'b', b: 'c' })) };
function closeSymOrbit(sp, seedWord) {
  const q = [red5(seedWord)];
  if (!sp.contains(logWord(q[0]))) sp.ideal(logWord(q[0]));
  else return false;
  for (let i = 0; i < q.length; i++) {
    for (const d of Object.values(dict)) {
      const img = red5(subst(q[i], d));
      const lv = logWord(img);
      if (!sp.contains(lv)) { sp.ideal(lv); q.push(img); }
    }
  }
  return true;
}
const chosenSym = [];
for (const [w, info] of candidates) {
  if (closeSymOrbit(lieE5, w)) {
    const q = kernelLie.ranks().map((x, i) => (i === 0 ? 3 : x - lieE5.ranks()[i]));
    chosenSym.push({ w, info, q, sum: q.reduce((a, b) => a + b, 0) });
    if (q.join(',') === '3,3,8,8,5,4,0') break;
  }
}
assert.equal(chosenSym.length, 9);

// 4. Test the c=1 (aaabb - aabab) functional & 3-factor shear factorization on our 24 fifth-power relations!
function coeffC1(w, t) {
  const v = Array(t.length + 1).fill(0);
  v[0] = 1;
  for (const ch of w) {
    if (ch === 'c' || ch === 'C') continue;
    const isLow = ch >= 'a';
    const low = ch.toLowerCase();
    if (isLow) {
      for (let i = t.length; i >= 1; i--) if (t[i - 1] === low) v[i] = (v[i] + v[i - 1]) % 5;
    } else {
      for (let i = 1; i <= t.length; i++) if (t[i - 1] === low) v[i] = (v[i] + 4 * v[i - 1]) % 5;
    }
  }
  return v[t.length];
}

const killersC1 = chosen.filter(({ w }) => coeffC1(w, 'aaabb') !== coeffC1(w, 'aabab'));
assert(killersC1.length > 0);

// Check the 3-factor shear target g = L_45 * theta(L_161) * theta^2(L_187)^-1 in our 24-relation group!
const dStr = 'abAB';
const qStr = red5(sBy(dStr, 'A'));
const kStr = red5(flip(qStr) + sBy('c', 'b'));
const PStr = red5(sBy(dStr, kStr));
const gStr = red5(sComm(sComm(sBy('a', kStr), PStr), PStr));
function thetaL(u, v, j) {
  const z = red5(sBy('c', 'b'.repeat(j)));
  const mp = { a: 'a', b: 'b', c: z };
  const kj = red5(flip(qStr) + sBy(z, 'b'));
  return red5(sBy(subst(u, mp) + flip(subst(v, mp)), flip(kj) + kStr));
}
const L45 = thetaL('aCbccAABBcBaBBCABaC', 'AAbcaCaBABCBaBccBBC', 0);
const L161_1 = thetaL('AccbCaCaBACBBaBcBBA', 'BccBaBCBABaCacbAACB', 1);
const L187_2 = thetaL('BaCaCbccAABBcBaBBCA', 'BBcBaBBCABaCaCbccAA', 2);
const threeFactorErr = red5(L45 + L161_1 + flip(L187_2) + flip(gStr));
assert(lieI.contains(logWord(threeFactorErr)));
assert(lieI.contains(logWord(red5(sComm(PStr, L45)))));
assert(lieI.contains(logWord(red5(sComm(PStr, thetaL('AccbCaCaBACBBaBcBBA', 'BccBaBCBABaCacbAACB', 0))))));
assert(lieI.contains(logWord(red5(sComm(PStr, thetaL('BaCaCbccAABBcBaBBCA', 'BBcBaBBCABaCaCbccAA', 0))))));

// 5. Check Burnside-Grid's 5x5 J_{ij} = J(g^i T_* g^{-j}) grid in our HWW-free 24-relation fifth-power quotient!
const hStr = red5(sComm('c', 'b'));
const E0 = red5(sBy(dStr, 'c'));
const V0 = red5(flip(E0) + sBy('a' + flip(dStr) + 'A', 'c'));
const WStr = red5(sComm(E0, V0));
const E1 = red5(sBy(E0, hStr));
const V1 = red5(sBy(V0, hStr));
const Tstar = 'AABAACCaBcAAbcbcBCb';
function evalJ(Z) {
  return red5(sComm(E1, V1 + sComm(PStr, Z)));
}
for (let i = 0; i < 5; i++) {
  const gi = red5(gStr.repeat(i));
  for (let j = 0; j < 5; j++) {
    const gjInv = flip(red5(gStr.repeat(j)));
    const Jij = evalJ(red5(gi + Tstar + gjInv));
    const diffW = red5(Jij + flip(WStr));
    assert(lieI.contains(logWord(diffW)));
  }
}

console.log(JSON.stringify({
  solvedEdges,
  maxEdgeLen,
  distinctRelationsFromLen3Norms: candidates.length,
  pureNormalClosureBasisCount: chosen.length,
  symmetrySeedBasisCount: chosenSym.length,
  quotientLCS: chosen.at(-1).q,
  shortestRelation: chosen[0].w,
  firstC1ObstructionKiller: {
    word: killersC1[0].w,
    len: killersC1[0].w.length,
    aaabb: coeffC1(killersC1[0].w, 'aaabb'),
    aabab: coeffC1(killersC1[0].w, 'aabab')
  },
  threeFactorShearHoldsModGamma8: true,
  all25GridCellsEqualWModGamma8: true
}, null, 2));
