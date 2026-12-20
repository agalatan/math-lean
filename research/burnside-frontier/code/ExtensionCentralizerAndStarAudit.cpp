// research/burnside-frontier/code/ExtensionCentralizerAndStarAudit.cpp
// gemini-6135 · research only, task #190
// Self-contained C++17 verifier for:
//   Part 1: Nilpotency-class (c = 1..12) centralizer pivot survival in R(2,5)/gamma_{c+1}(R(2,5))
//           for J_1, S_{-1}, J_2 (shear & outer-phi), and L_{47} / S_{-2}.
//   Part 2: Meet-in-the-middle helper search in C_5 * C_5 across R(2,5) \rtimes C_5 cosets
//           (default: |c| <= 16; --mitm20: |c| <= 20; --mitm28: |c| <= 28, 3.83T virtual pairs).
//   Part 3: Reidemeister-Schreier F_5^15 cohomology solver & finite-control calibration on
//           U = <b_0..b_4, c_0..c_4, d_0..d_4> <= H = <v_0..v_4> <= B(2,5)
//           (default: 5-vertex star-power core through star-length 4 + controls at 50k cosets;
//            --extended: also runs the 150k-coset finite-control calibration).
#ifdef NDEBUG
#undef NDEBUG
#endif
#include "../../burnside-infinity/positive/Checks/HWW.hpp"
#include <chrono>
#include <mutex>
#include <numeric>
#include <queue>
#include <tuple>
#include <unordered_map>
#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

static inline int mod5(int x) {
  int r = x % 5;
  return r < 0 ? r + 5 : r;
}
static const int INV5[5] = {0, 1, 3, 2, 4};
static const int WEIGHTS[35] = {
    0, 1, 1, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7,  7,
    7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 11, 11, 12};

using Key128 = unsigned __int128;
static inline Key128 packV(const V& v) {
  Key128 k = 0;
  for (int i = 1; i <= 34; i++) k = (k << 3) | Key128(v[i] & 7);
  return k;
}

static V mulV(V x, const V& y) {
  for (int i = 1; i <= 34; i++)
    for (int n = 0; n < y[i]; n++) append(x, i);
  return x;
}
static V powV(const V& x, int k) {
  k = mod5(k);
  V out{};
  for (int r = 0; r < k; r++) out = mulV(out, x);
  return out;
}
static V invV(const V& x) { return powV(x, 4); }
static V commV(const V& x, const V& y) { return mulV(mulV(invV(x), invV(y)), mulV(x, y)); }
static int leadV(const V& x, int lim = 35) {
  for (int i = 1; i < lim; i++)
    if (x[i]) return i;
  return lim;
}
static V genA() {
  V v{};
  v[1] = 1;
  return v;
}
static V genB() {
  V v{};
  v[2] = 1;
  return v;
}

static V evalSigned(const string& s, const V& imgA, const V& imgB) {
  const V iA = invV(imgA), iB = invV(imgB);
  V cur{};
  for (char c : s) {
    if (c == 'a') cur = mulV(cur, imgA);
    else if (c == 'A') cur = mulV(cur, iA);
    else if (c == 'b') cur = mulV(cur, imgB);
    else if (c == 'B') cur = mulV(cur, iB);
    else assert(false);
  }
  return cur;
}

struct DagNode {
  int op;
  int x;
  int y;
};
static vector<DagNode> dag;
static int basisDag[35];
static V basisVecs[35];
static int dagMul(int x, int y) {
  if (!x) return y;
  if (!y) return x;
  dag.push_back({3, x, y});
  return int(dag.size()) - 1;
}
static int dagPow(int x, int k) {
  k = mod5(k);
  if (!k || !x) return 0;
  if (k == 1) return x;
  dag.push_back({4, x, k});
  return int(dag.size()) - 1;
}
static int dagComm(int x, int y) {
  dag.push_back({5, x, y});
  return int(dag.size()) - 1;
}

static vector<V> evalDagAll(const V& imgA, const V& imgB) {
  vector<V> vals(dag.size());
  for (size_t i = 0; i < dag.size(); i++) {
    const auto& n = dag[i];
    if (n.op == 0) vals[i] = V{};
    else if (n.op == 1) vals[i] = imgA;
    else if (n.op == 2) vals[i] = imgB;
    else if (n.op == 3) vals[i] = mulV(vals[n.x], vals[n.y]);
    else if (n.op == 4) vals[i] = powV(vals[n.x], n.y);
    else if (n.op == 5) vals[i] = commV(vals[n.x], vals[n.y]);
  }
  return vals;
}

static void buildBasisDag() {
  dag = {{0, 0, 0}, {1, 0, 0}, {2, 0, 0}};
  V pivVec[35]{};
  bool hasPiv[35]{};
  int pivDag[35]{};
  auto insert = [&](V v, int d) -> bool {
    for (;;) {
      int k = leadV(v);
      if (k == 35) return false;
      if (!hasPiv[k]) {
        int ic = INV5[v[k]];
        pivVec[k] = powV(v, ic);
        pivDag[k] = dagPow(d, ic);
        hasPiv[k] = true;
        return true;
      }
      int need = mod5(5 - v[k]);
      v = mulV(v, powV(pivVec[k], need));
      d = dagMul(d, dagPow(pivDag[k], need));
    }
  };
  insert(genA(), 1);
  insert(genB(), 2);
  bool chg = true;
  while (chg) {
    chg = false;
    for (int j = 2; j <= 34; j++)
      if (hasPiv[j])
        for (int i = 1; i < j; i++)
          if (hasPiv[i]) {
            V cv = commV(pivVec[j], pivVec[i]);
            if (leadV(cv) < 35 && insert(cv, dagComm(pivDag[j], pivDag[i]))) chg = true;
          }
  }
  for (int k = 34; k >= 1; k--) {
    V v = pivVec[k];
    int d = pivDag[k];
    for (int m = k + 1; m <= 34; m++)
      if (v[m]) {
        int need = mod5(5 - v[m]);
        v = mulV(v, powV(basisVecs[m], need));
        d = dagMul(d, dagPow(basisDag[m], need));
      }
    basisVecs[k] = v;
    basisDag[k] = d;
  }
}

struct Aut {
  V imgBasis[35];
  void init(const V& imgA, const V& imgB) {
    auto all = evalDagAll(imgA, imgB);
    for (int k = 1; k <= 34; k++) imgBasis[k] = all[basisDag[k]];
  }
  V operator()(const V& x) const {
    V out{};
    for (int k = 1; k <= 34; k++)
      if (x[k]) out = mulV(out, powV(imgBasis[k], x[k]));
    return out;
  }
};

struct FixPiv {
  int k;
  array<V, 5> pw;
};

template <typename Psi>
static pair<array<vector<int>, 13>, vector<FixPiv>> computeClassPivotsAndEchelon(Psi psi) {
  vector<int> byW[13];
  for (int k = 1; k <= 34; k++) byW[WEIGHTS[k]].push_back(k);
  array<vector<int>, 13> classPivs;
  vector<V> gens;
  for (int w = 1; w <= 12; w++) {
    const auto& cols = byW[w];
    int d = int(cols.size()), r = int(gens.size()), numVars = r + d;
    vector<vector<int>> M(d, vector<int>(numVars, 0));
    for (int ia = 0; ia < r; ia++) {
      V err = mulV(invV(gens[ia]), psi(gens[ia]));
      for (int ri = 0; ri < d; ri++) M[ri][ia] = err[cols[ri]];
    }
    for (int ib = 0; ib < d; ib++) {
      V zb = basisVecs[cols[ib]];
      V diff = mulV(invV(zb), psi(zb));
      for (int ri = 0; ri < d; ri++) M[ri][r + ib] = diff[cols[ri]];
    }
    vector<pair<int, int>> pivs;
    vector<bool> isPiv(numVars, false);
    int cr = 0;
    for (int col = 0; col < numVars && cr < d; col++) {
      int sel = -1;
      for (int rw = cr; rw < d; rw++)
        if (M[rw][col]) {
          sel = rw;
          break;
        }
      if (sel == -1) continue;
      swap(M[cr], M[sel]);
      int invP = INV5[M[cr][col]];
      for (int c = col; c < numVars; c++) M[cr][c] = mod5(M[cr][c] * invP);
      for (int rw = 0; rw < d; rw++)
        if (rw != cr && M[rw][col]) {
          int f = M[rw][col];
          for (int c = col; c < numVars; c++) M[rw][c] = mod5(M[rw][c] - f * M[cr][c]);
        }
      pivs.emplace_back(cr, col);
      isPiv[col] = true;
      cr++;
    }
    vector<V> nextGens;
    for (int fc = 0; fc < numVars; fc++)
      if (!isPiv[fc]) {
        vector<int> sol(numVars, 0);
        sol[fc] = 1;
        for (auto [rw, pc] : pivs) sol[pc] = mod5(-M[rw][fc]);
        V elem{};
        for (int ia = 0; ia < r; ia++)
          if (sol[ia]) elem = mulV(elem, powV(gens[ia], sol[ia]));
        for (int ib = 0; ib < d; ib++)
          if (sol[r + ib]) elem = mulV(elem, powV(basisVecs[cols[ib]], sol[r + ib]));
        nextGens.push_back(elem);
      }
    int nextStart = w < 12 ? byW[w + 1][0] : 35;
    map<int, V> ech;
    auto insMod = [&](V g) -> bool {
      for (;;) {
        int k = leadV(g, nextStart);
        if (k == nextStart) return false;
        if (!ech.count(k)) {
          ech[k] = powV(g, INV5[g[k]]);
          return true;
        }
        g = mulV(powV(ech[k], mod5(5 - g[k])), g);
      }
    };
    for (const auto& g : nextGens) insMod(g);
    bool cchg = true;
    while (cchg) {
      cchg = false;
      vector<V> vs;
      for (auto& kv : ech) vs.push_back(kv.second);
      for (const auto& x : vs)
        for (const auto& y : vs)
          if (insMod(commV(x, y))) cchg = true;
    }
    gens.clear();
    for (auto& kv : ech) {
      classPivs[w].push_back(kv.first);
      gens.push_back(kv.second);
    }
  }
  vector<FixPiv> fix;
  for (const auto& g : gens) {
    assert(psi(g) == g);
    FixPiv fp;
    fp.k = leadV(g);
    for (int m = 0; m < 5; m++) fp.pw[m] = powV(g, m);
    fix.push_back(fp);
  }
  return {classPivs, fix};
}

static inline Key128 canonRightCoset128(const vector<FixPiv>& fix, V cur) {
  for (const auto& fp : fix) {
    if (cur[fp.k]) cur = mulV(fp.pw[5 - cur[fp.k]], cur);
  }
  return packV(cur);
}

static inline char swap_case(char c) {
  return islower(static_cast<unsigned char>(c)) ? char(toupper(static_cast<unsigned char>(c)))
                                                 : char(tolower(static_cast<unsigned char>(c)));
}
static string inv_signed(const string& s) {
  string out(s.size(), ' ');
  for (size_t i = 0; i < s.size(); i++) out[i] = swap_case(s[s.size() - 1 - i]);
  return out;
}
static string red_c5c5(const string& s) {
  string t;
  t.reserve(s.size());
  for (char c : s) {
    char sc = swap_case(c);
    if (!t.empty() && t.back() == sc) t.pop_back();
    else if (t.size() >= 2 && t[t.size() - 1] == c && t[t.size() - 2] == c) {
      t[t.size() - 1] = sc;
      t[t.size() - 2] = sc;
    } else {
      t.push_back(c);
    }
  }
  return t;
}
static string simplify_c5c5(const string& s) {
  string t = red_c5c5(s);
  size_t L = 0, R = t.size();
  while (R - L > 1 &&
         tolower(static_cast<unsigned char>(t[L])) == tolower(static_cast<unsigned char>(t[R - 1]))) {
    if (t[L] != t[R - 1]) {
      L++;
      R--;
    } else {
      size_t n = 1;
      while (L + n < R && t[L + n] == t[L]) n++;
      if (L + n == R) break;
      return simplify_c5c5(t.substr(L + n, R - (L + n)) + t.substr(L, n));
    }
  }
  return t.substr(L, R - L);
}
static string greedy_c5c5(string s) {
  while (!s.empty()) {
    string best;
    bool found = false;
    const int n = int(s.size());
    for (int i = 0; i < n; i++) {
      string t = s.substr(i) + s.substr(0, i);
      int maxK = (n * 2) / 5 + 1;
      for (int k = 2; k <= maxK; k++) {
        int l = (5 * k + 1) / 2;
        if (l > n) continue;
        string root = t.substr(0, k);
        string p = root + root + root + root + root;
        if (t.compare(0, l, p, 0, l) != 0) continue;
        int lim = min(int(p.size()), n);
        while (l < lim && t[l] == p[l]) l++;
        string u = simplify_c5c5(inv_signed(p.substr(l)) + t.substr(l));
        if (int(u.size()) < n && (!found || u.size() < best.size())) {
          best = std::move(u);
          found = true;
        }
      }
    }
    if (!found) break;
    s = std::move(best);
  }
  return s;
}

static string sigmaStr(const string& s, int k) {
  k = mod5(k);
  string out;
  for (char c : s) {
    if (c == 'a') {
      out += 'a';
      out.append(k, 'B');
    } else if (c == 'A') {
      out.append(k, 'b');
      out += 'A';
    } else {
      out += c;
    }
  }
  return out;
}
static string phiStr(const string& s, int k) {
  k = mod5(k);
  string out;
  for (char c : s) {
    if (c == 'a') {
      out.append(k, 'B');
      out += 'a';
      out.append(k, 'B');
    } else if (c == 'A') {
      out.append(k, 'b');
      out += 'A';
      out.append(k, 'b');
    } else {
      out += c;
    }
  }
  return out;
}

static void printPivVec(const vector<int>& v) {
  cout << "[";
  for (size_t i = 0; i < v.size(); i++) cout << (i ? "," : "") << v[i];
  cout << "]";
}

static void runLayerTraceAndAssertions(const Aut& sigmaHww, const Aut& phiHww,
                                       const string& v0Dm1, const string& v0Dm2) {
  cout << "=== PART 1: Class-by-Class Centralizer Pivot Survival (c = 1..12) ===" << endl;
  auto traceCase = [&](const string& label, const Aut& tau, const string& wStr, int mStep) {
    V w = evalSigned(wStr, genA(), genB());
    auto psi = [&](const V& h) {
      V th = h;
      for (int r = 0; r < mod5(mStep); r++) th = tau(th);
      return mulV(mulV(w, th), invV(w));
    };
    auto [cp, fix] = computeClassPivotsAndEchelon(psi);
    cout << "  " << label << " -> c=8:";
    printPivVec(cp[8]);
    cout << " c=9:";
    printPivVec(cp[9]);
    cout << " c=10:";
    printPivVec(cp[10]);
    cout << " c=12:";
    printPivVec(cp[12]);
    cout << " (|C_R(g)|=5^" << fix.size() << ")" << endl;
    return cp;
  };

  auto cpJ1 = traceCase("J1 shear (aabAAB, s^2)", sigmaHww, "aabAAB", 2);
  auto cpSm1 = traceCase("S_-1 shear (v_0 D^-1, s^4)", sigmaHww, v0Dm1, 4);
  auto cpJ2s = traceCase("J2 shear (aabABAB, s^2)", sigmaHww, "aabABAB", 2);
  auto cpJ2p = traceCase("J2 outer-phi (aabABA, phi^1)", phiHww, "aabABA", 1);
  auto cpL47 = traceCase("L_47 / S_-2 shear (v_0 D^-2, s^3)", sigmaHww, v0Dm2, 3);

  // Exact structural assertions:
  for (int c = 1; c <= 12; c++) {
    assert(!cpJ1[c].empty() && cpJ1[c][0] == 2);
    assert(!cpSm1[c].empty() && cpSm1[c][0] == 2);
  }
  for (int c = 10; c <= 12; c++) {
    assert(cpJ1[c] == cpSm1[c]);
  }
  assert((cpJ1[12] == vector<int>{2, 8, 14, 17, 18, 22, 28, 31, 33, 34}));

  // J_2 (both shear and outer-phi) AND L_47 / S_-2 match J_1 identically through class 9
  // and lose weight-1 pivot 2 strictly at nilpotency class c = 10:
  for (int c = 1; c <= 9; c++) {
    assert(cpJ2s[c] == cpJ1[c]);
    assert(cpJ2p[c] == cpJ1[c]);
    assert(cpL47[c] == cpJ1[c]);
  }
  for (int c = 10; c <= 12; c++) {
    assert(cpJ2s[c] == cpJ2p[c]);
    assert(cpL47[c] == cpJ2s[c]);
    assert(!cpJ2s[c].empty() && cpJ2s[c][0] == 8);
  }
  assert((cpJ2s[9] == vector<int>{2, 8, 14, 17, 18, 20, 22, 26, 28}));
  assert((cpJ2s[10] == vector<int>{8, 14, 17, 18, 20, 22, 26, 28, 31}));
  assert((cpJ2s[12] == vector<int>{8, 14, 17, 18, 22, 28, 31, 33, 34}));

  // Verify literal b vs leading-pivot-2 adjustment h = e * (g_1^3)^-1 for J_1 shear:
  {
    V wJ1 = evalSigned("aabAAB", genA(), genB());
    auto extMulJ1 = [&](pair<V, int> x, pair<V, int> y) -> pair<V, int> {
      V ty = y.first;
      for (int r = 0; r < mod5(x.second); r++) ty = sigmaHww(ty);
      return {mulV(x.first, ty), mod5(x.second + y.second)};
    };
    auto psiJ1 = [&](const V& h) {
      return mulV(mulV(wJ1, sigmaHww(sigmaHww(h))), invV(wJ1));
    };
    // Literal b does NOT commute with g_1 = (aabAAB, s^2):
    assert(psiJ1(genB()) != genB());
    // Instead, e = (ABa, s^1) differs from g_1^3 = (*, s^1) by h in C_R(g_1) with leadV(h) == 2:
    pair<V, int> g1 = {wJ1, 2};
    pair<V, int> g1_cubed = extMulJ1(extMulJ1(g1, g1), g1);
    assert(g1_cubed.second == 1);
    V eV = evalSigned("ABa", genA(), genB());
    V hAdj = mulV(eV, invV(g1_cubed.first));
    assert(psiJ1(hAdj) == hAdj);
    assert(leadV(hAdj) == 2);
  }

  // Verify 70-letter Shlepkin #1981 completion Z_70 evaluates to 0 in all 34 HWW coordinates:
  {
    const string z70 =
        "babaababbabaababbaabbabaabbabaabbaabbaabbabaabbabaabbaababbabaababbaba";
    assert(z70.size() == 70);
    assert(leadV(evalSigned(z70, genA(), genB())) == 35);
  }
  cout << "  VERIFIED exact class-10 weight-1 pivot obstruction for J_2 (shear & outer-phi) and L_47 / S_-2." << endl;
}

struct HalfWord {
  string w;
  V v;
  V iv;
};

static vector<HalfWord> buildHalfWordsParallel(int halfLen) {
  const pair<char, V> gens4[4] = {
      {'a', genA()}, {'A', invV(genA())}, {'b', genB()}, {'B', invV(genB())}};
  const int splitDepth = min(4, halfLen);
  vector<HalfWord> smallWords;
  vector<pair<string, V>> seeds;

  auto genPrefix = [&](auto&& self, const string& cur, const V& vec) -> void {
    if (int(cur.size()) < splitDepth) {
      smallWords.push_back({cur, vec, invV(vec)});
    } else if (int(cur.size()) == splitDepth) {
      seeds.emplace_back(cur, vec);
      return;
    }
    if (int(cur.size()) == halfLen) return;
    char last = cur.empty() ? 0 : cur.back();
    for (const auto& [ch, vch] : gens4) {
      if (last && last != ch &&
          tolower(static_cast<unsigned char>(last)) == tolower(static_cast<unsigned char>(ch)))
        continue;
      if (cur.size() >= 2 && cur[cur.size() - 1] == ch && cur[cur.size() - 2] == ch) continue;
      self(self, cur + ch, mulV(vec, vch));
    }
  };
  genPrefix(genPrefix, "", V{});

  vector<vector<HalfWord>> buckets(seeds.size());
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic, 1)
#endif
  for (size_t s = 0; s < seeds.size(); s++) {
    auto& out = buckets[s];
    auto dfs = [&](auto&& self, const string& cur, const V& vec) -> void {
      out.push_back({cur, vec, invV(vec)});
      if (int(cur.size()) == halfLen) return;
      char last = cur.back();
      for (const auto& [ch, vch] : gens4) {
        if (last != ch &&
            tolower(static_cast<unsigned char>(last)) == tolower(static_cast<unsigned char>(ch)))
          continue;
        if (cur.size() >= 2 && cur[cur.size() - 1] == ch && cur[cur.size() - 2] == ch) continue;
        self(self, cur + ch, mulV(vec, vch));
      }
    };
    dfs(dfs, seeds[s].first, seeds[s].second);
  }

  size_t total = smallWords.size();
  for (const auto& b : buckets) total += b.size();
  vector<HalfWord> all;
  all.reserve(total);
  for (auto& hw : smallWords) all.push_back(std::move(hw));
  for (auto& b : buckets)
    for (auto& hw : b) all.push_back(std::move(hw));

  // Sort strictly shortest-first, then lexicographically so ctab keeps shortest representatives
  sort(all.begin(), all.end(), [](const HalfWord& a, const HalfWord& b) {
    if (a.w.size() != b.w.size()) return a.w.size() < b.w.size();
    return a.w < b.w;
  });
  return all;
}

struct MitmSummary {
  uint64_t taut_pairs = 0;
  size_t distinct_nontriv = 0;
  size_t e5_in_R = 0;
  size_t collapsed_in_B = 0;
  string shortest_collapsed;
  string shortest_nontriv;
  int shortest_nontriv_lead = 35;
};

static void runMitmAudit(int halfLen, const Aut& sigmaHww, const Aut& phiHww,
                         const string& v0Dm1, const string& v0Dm2) {
  auto t0 = chrono::steady_clock::now();
  cout << "\n=== PART 2: Meet-in-the-Middle Extension Helper Search (|c| <= " << 2 * halfLen
       << ") ===" << endl;
  auto halfWords = buildHalfWordsParallel(halfLen);
  const size_t N = halfWords.size();
  double dtG = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "  Precomputed " << N << " C_5*C_5 half-words (len <= " << halfLen << ", "
       << double(N) * double(N) << " virtual pairs) in " << dtG << "s" << endl;

  auto runCase = [&](const string& label, const Aut& tauHww, auto tauStrFn, const string& wStr,
                     int mStep) -> MitmSummary {
    V w = evalSigned(wStr, genA(), genB());
    auto extMul = [&](pair<V, int> x, pair<V, int> y) -> pair<V, int> {
      V ty = y.first;
      for (int r = 0; r < mod5(x.second); r++) ty = tauHww(ty);
      return {mulV(x.first, ty), mod5(x.second + y.second)};
    };
    auto extPow5 = [&](pair<V, int> x) -> V {
      pair<V, int> cur = {V{}, 0};
      for (int r = 0; r < 5; r++) cur = extMul(cur, x);
      assert(cur.second == 0);
      return cur.first;
    };
    assert(leadV(extPow5({w, mStep})) == 35);

    auto psi = [&](const V& h) -> V {
      V th = h;
      for (int r = 0; r < mod5(mStep); r++) th = tauHww(th);
      return mulV(mulV(w, th), invV(w));
    };
    auto fix = computeClassPivotsAndEchelon(psi).second;

    // Uncapped sorted table over ALL N left half-words (zero coset truncation):
    vector<pair<Key128, uint32_t>> tab(N);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
    for (size_t idx = 0; idx < N; idx++) {
      tab[idx] = {canonRightCoset128(fix, halfWords[idx].v), uint32_t(idx)};
    }
    sort(tab.begin(), tab.end(), [](const auto& a, const auto& b) {
      if (a.first != b.first) return a.first < b.first;
      return a.second < b.second;
    });

    MitmSummary sum;
    const int invM = INV5[mod5(mStep)];
    cout << "  [" << label << "] |C_R(g)|=5^" << fix.size() << " (uncapped N=" << N << "):" << endl;

    for (int kCoset = 1; kCoset <= 4; kCoset++) {
      int pwr = mod5(kCoset * invM);
      pair<V, int> gPwr = {V{}, 0};
      for (int r = 0; r < pwr; r++) gPwr = extMul(gPwr, {w, mStep});
      assert(gPwr.second == kCoset);
      V c0k = gPwr.first;
      Key128 c0k_packed = packV(c0k);

      struct RawHit {
        string c;
        int hLead;
        bool e5InR;
        int cycLen;
        int greedyLen;
      };
      vector<RawHit> hits;
      uint64_t taut_count = 0;
      mutex mtx;

#ifdef _OPENMP
#pragma omp parallel reduction(+ : taut_count)
#endif
      {
        vector<RawHit> local_hits;
#ifdef _OPENMP
#pragma omp for schedule(dynamic, 4096)
#endif
        for (size_t ridx = 0; ridx < N; ridx++) {
          Key128 rhsKey = canonRightCoset128(fix, mulV(c0k, halfWords[ridx].iv));
          auto it = lower_bound(tab.begin(), tab.end(), make_pair(rhsKey, uint32_t(0)),
                                [](const auto& a, const auto& b) { return a.first < b.first; });
          for (; it != tab.end() && it->first == rhsKey; ++it) {
            uint32_t lidx = it->second;
            V candV = mulV(halfWords[lidx].v, halfWords[ridx].v);
            if (packV(candV) == c0k_packed) {
              // Projected adjustment h_R = 1 in R(2,5): counted with exact multiplicity and skipped
              // before the nontrivial-C_R(g) greedy test.
              taut_count++;
              continue;
            }
            string cand = red_c5c5(halfWords[lidx].w + halfWords[ridx].w);
            if (int(cand.size()) > 2 * halfLen) continue;
            V hVec = mulV(candV, invV(c0k));
            int hLead = leadV(hVec);
            bool e5ok = (leadV(extPow5({candV, kCoset})) == 35);
            local_hits.push_back({std::move(cand), hLead, e5ok, -1, -1});
          }
        }
        if (!local_hits.empty()) {
          lock_guard<mutex> lk(mtx);
          hits.insert(hits.end(), std::make_move_iterator(local_hits.begin()),
                      std::make_move_iterator(local_hits.end()));
        }
      }

      // Deduplicate BEFORE running greedy_c5c5 so midpoint-cancellation duplicates cost nothing!
      sort(hits.begin(), hits.end(), [](const RawHit& a, const RawHit& b) { return a.c < b.c; });
      hits.erase(
          unique(hits.begin(), hits.end(), [](const RawHit& a, const RawHit& b) { return a.c == b.c; }),
          hits.end());

#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic, 1)
#endif
      for (size_t i = 0; i < hits.size(); i++) {
        if (!hits[i].e5InR) continue;
        string curS;
        int curM = 0;
        for (int r = 0; r < 5; r++) {
          curS = red_c5c5(curS + tauStrFn(hits[i].c, curM));
          curM = mod5(curM + kCoset);
        }
        string cycS = simplify_c5c5(curS);
        hits[i].cycLen = int(cycS.size());
        string grS = greedy_c5c5(cycS);
        hits[i].greedyLen = int(grS.size());
      }

      sort(hits.begin(), hits.end(), [](const RawHit& a, const RawHit& b) {
        if (a.e5InR != b.e5InR) return a.e5InR > b.e5InR;
        if (a.e5InR && a.greedyLen != b.greedyLen) return a.greedyLen < b.greedyLen;
        if (a.c.size() != b.c.size()) return a.c.size() < b.c.size();
        return a.c < b.c;
      });

      size_t e5_cnt = 0, col_cnt = 0;
      for (const auto& h : hits) {
        assert(h.hLead >= fix[0].k);
        if (sum.shortest_nontriv.empty() || h.c.size() < sum.shortest_nontriv.size() ||
            (h.c.size() == sum.shortest_nontriv.size() && h.c < sum.shortest_nontriv)) {
          sum.shortest_nontriv = h.c;
          sum.shortest_nontriv_lead = h.hLead;
        }
        if (h.e5InR) {
          e5_cnt++;
          if (h.greedyLen == 0) {
            col_cnt++;
            if (sum.shortest_collapsed.empty() || h.c.size() < sum.shortest_collapsed.size() ||
                (h.c.size() == sum.shortest_collapsed.size() && h.c < sum.shortest_collapsed)) {
              sum.shortest_collapsed = h.c;
            }
          }
        }
      }
      sum.taut_pairs += taut_count;
      sum.distinct_nontriv += hits.size();
      sum.e5_in_R += e5_cnt;
      sum.collapsed_in_B += col_cnt;

      cout << "    coset t^" << kCoset << ": proj_h1_skipped=" << taut_count
           << " nontriv_C_R=" << hits.size() << " E5_in_R=" << e5_cnt
           << " greedy_collapsed=" << col_cnt;
      if (!hits.empty()) {
        cout << " (top: \"" << hits[0].c << "\" len=" << hits[0].c.size()
             << " lead_h=" << hits[0].hLead << " E5_R=" << hits[0].e5InR
             << " cyc=" << hits[0].cycLen << " gr=" << hits[0].greedyLen << ")";
      }
      cout << endl;
    }
    cout << "    total: proj_h1_skipped=" << sum.taut_pairs
         << " nontriv_C_R=" << sum.distinct_nontriv << " E5_in_R=" << sum.e5_in_R
         << " greedy_collapsed=" << sum.collapsed_in_B << endl;
    return sum;
  };

  if (halfLen <= 10) {
    auto sJ1 = runCase("J1 shear (aabAAB, s^2)", sigmaHww, sigmaStr, "aabAAB", 2);
    auto sSm1 = runCase("S_-1 shear (v_0 D^-1, s^4)", sigmaHww, sigmaStr, v0Dm1, 4);
    assert(sJ1.collapsed_in_B > 0 && sJ1.shortest_collapsed.size() == 3);
    assert(sSm1.collapsed_in_B > 0 && sSm1.shortest_collapsed == "aabbAA");
  }
  auto sJ2s = runCase("J2 shear (aabABAB, s^2)", sigmaHww, sigmaStr, "aabABAB", 2);
  auto sJ2p = runCase("J2 outer-phi (aabABA, phi^1)", phiHww, phiStr, "aabABA", 1);
  auto sL47 = runCase("L_47 / S_-2 shear (v_0 D^-2, s^3)", sigmaHww, sigmaStr, v0Dm2, 3);

  assert(sJ2s.distinct_nontriv == 0 && sJ2s.collapsed_in_B == 0);
  assert(sJ2p.distinct_nontriv == 0 && sJ2p.collapsed_in_B == 0);
  assert(sL47.distinct_nontriv == 0 && sL47.collapsed_in_B == 0);
  if (halfLen == 8) {
    assert(sJ2s.taut_pairs == 429);
    assert(sJ2p.taut_pairs == 594);
    assert(sL47.taut_pairs == 325);
  } else if (halfLen == 10) {
    assert(sJ2s.taut_pairs == 4635);
    assert(sJ2p.taut_pairs == 6130);
    assert(sL47.taut_pairs == 3505);
  } else if (halfLen == 14) {
    assert(sJ2s.taut_pairs == 542116);
    assert(sJ2p.taut_pairs == 681972);
    assert(sL47.taut_pairs == 416330);
  }
  cout << "  VERIFIED uncapped zero nontrivial C_R(g) helpers (h_R != 1) for J_2 (shear & outer-phi) and L_47 up to |c| <= "
       << 2 * halfLen << "." << endl;
}

// ==================== PART 3: Reidemeister-Schreier F_5^15 Cohomology ====================

static inline int ch2id(char c) {
  if (c == 'a') return 0;
  if (c == 'A') return 1;
  if (c == 'b') return 2;
  if (c == 'B') return 3;
  assert(false);
  return -1;
}
static inline int inv_dir(int d) { return d ^ 1; }

static vector<int> to_word(const string& s) {
  vector<int> w;
  w.reserve(s.size());
  for (char c : s) w.push_back(ch2id(c));
  return w;
}

static vector<vector<int>> generate_fifth_power_relators(int maxL) {
  set<string> canon_seen;
  vector<vector<int>> rels;
  rels.push_back(to_word("aaaaa"));
  rels.push_back(to_word("bbbbb"));

  const char alph[4] = {'a', 'A', 'b', 'B'};
  auto gen = [&](auto&& self, string cur, int targetL) -> void {
    if (int(cur.size()) == targetL) {
      char f = cur.front(), l = cur.back();
      if (tolower(static_cast<unsigned char>(f)) == tolower(static_cast<unsigned char>(l)) && f != l)
        return;
      if (targetL >= 3 && f == l && (cur[1] == f || cur[targetL - 2] == f)) return;
      for (int p = 1; p < targetL; p++) {
        if (targetL % p == 0) {
          bool per = true;
          for (int i = p; i < targetL; i++)
            if (cur[i] != cur[i - p]) {
              per = false;
              break;
            }
          if (per) return;
        }
      }
      string best = cur;
      for (const string& base : {cur, inv_signed(cur)}) {
        for (int i = 0; i < targetL; i++) {
          string rot = base.substr(i) + base.substr(0, i);
          if (rot < best) best = rot;
        }
      }
      if (canon_seen.insert(best).second) {
        rels.push_back(to_word(best + best + best + best + best));
      }
      return;
    }
    char last = cur.empty() ? 0 : cur.back();
    for (char c : alph) {
      if (last &&
          tolower(static_cast<unsigned char>(last)) == tolower(static_cast<unsigned char>(c)) &&
          last != c)
        continue;
      if (cur.size() >= 2 && cur[cur.size() - 1] == c && cur[cur.size() - 2] == c) continue;
      self(self, cur + c, targetL);
    }
  };
  for (int L = 2; L <= maxL; L++) gen(gen, "", L);
  return rels;
}

struct CosetTable {
  int max_cosets;
  int num_defined = 0;
  int num_live = 0;
  vector<array<int, 4>> tab;
  vector<int> parent;
  queue<pair<int, int>> ded_q;
  vector<vector<int>> relators;
  array<vector<pair<int, int>>, 4> occ;

  CosetTable(int cap, const vector<vector<int>>& rels) : max_cosets(cap), relators(rels) {
    tab.reserve(cap + 1);
    parent.reserve(cap + 1);
    tab.push_back({0, 0, 0, 0});
    parent.push_back(0);
    for (int ri = 0; ri < int(relators.size()); ri++)
      for (int pos = 0; pos < int(relators[ri].size()); pos++)
        occ[relators[ri][pos]].emplace_back(ri, pos);
  }

  int find_rep(int x) {
    while (parent[x] != x) {
      parent[x] = parent[parent[x]];
      x = parent[x];
    }
    return x;
  }

  int new_coset() {
    assert(num_defined < max_cosets);
    ++num_defined;
    ++num_live;
    tab.push_back({0, 0, 0, 0});
    parent.push_back(num_defined);
    return num_defined;
  }

  void set_edge(int x, int d, int y) {
    tab[x][d] = y;
    tab[y][inv_dir(d)] = x;
    ded_q.emplace(x, d);
    ded_q.emplace(y, inv_dir(d));
  }

  void merge_cosets(int a, int b) {
    a = find_rep(a);
    b = find_rep(b);
    if (a == b) return;
    queue<pair<int, int>> q;
    if (a > b) swap(a, b);
    parent[b] = a;
    --num_live;
    q.emplace(a, b);

    while (!q.empty()) {
      auto [keep, dead] = q.front();
      q.pop();
      keep = find_rep(keep);
      for (int d = 0; d < 4; d++) {
        int yd = tab[dead][d];
        if (!yd) continue;
        tab[dead][d] = 0;
        yd = find_rep(yd);
        if (yd == dead) yd = keep;
        if (tab[yd][inv_dir(d)] == dead) tab[yd][inv_dir(d)] = 0;

        int yk = tab[keep][d];
        if (yk) {
          yk = find_rep(yk);
          if (yk != yd) {
            int ru = find_rep(min(yk, yd)), rv = find_rep(max(yk, yd));
            if (ru != rv) {
              if (ru > rv) swap(ru, rv);
              parent[rv] = ru;
              --num_live;
              q.emplace(ru, rv);
            }
          }
        } else {
          int xk = tab[yd][inv_dir(d)];
          if (xk) {
            xk = find_rep(xk);
            if (xk != keep) {
              int ru = find_rep(min(xk, keep)), rv = find_rep(max(xk, keep));
              if (ru != rv) {
                if (ru > rv) swap(ru, rv);
                parent[rv] = ru;
                --num_live;
                q.emplace(ru, rv);
              }
            }
          } else {
            set_edge(keep, d, yd);
          }
        }
      }
    }
  }

  void scan_relator_at(int start_c, const vector<int>& w, int rot = 0) {
    start_c = find_rep(start_c);
    const int n = int(w.size());
    int i = 0, fwd = start_c;
    for (; i < n; i++) {
      int d = w[(rot + i) % n];
      int nxt = tab[fwd][d];
      if (!nxt) break;
      fwd = find_rep(nxt);
    }
    if (i == n) {
      if (fwd != start_c) merge_cosets(start_c, fwd);
      return;
    }
    int j = n - 1, bwd = start_c;
    for (; j > i; j--) {
      int d = w[(rot + j) % n];
      int prv = tab[bwd][inv_dir(d)];
      if (!prv) break;
      bwd = find_rep(prv);
    }
    if (j == i) {
      int d = w[(rot + i) % n];
      if (tab[fwd][d]) merge_cosets(tab[fwd][d], bwd);
      else if (tab[bwd][inv_dir(d)]) merge_cosets(tab[bwd][inv_dir(d)], fwd);
      else set_edge(fwd, d, bwd);
    }
  }

  void process_deductions() {
    while (!ded_q.empty()) {
      auto [c, d] = ded_q.front();
      ded_q.pop();
      if (parent[c] != c || !tab[c][d]) continue;
      for (auto [ri, pos] : occ[d]) {
        if (parent[c] != c) break;
        scan_relator_at(c, relators[ri], pos);
      }
    }
  }

  int trace_and_define(int u, const vector<int>& w, int target_v = 0) {
    int cur = find_rep(u);
    const int n = int(w.size());
    for (int i = 0; i < n; i++) {
      cur = find_rep(cur);
      int d = w[i];
      if (i == n - 1 && target_v != 0) {
        target_v = find_rep(target_v);
        if (tab[cur][d]) merge_cosets(tab[cur][d], target_v);
        else if (tab[target_v][inv_dir(d)]) merge_cosets(tab[target_v][inv_dir(d)], cur);
        else set_edge(cur, d, target_v);
        process_deductions();
        return find_rep(target_v);
      }
      if (!tab[cur][d]) {
        int nc = new_coset();
        set_edge(cur, d, nc);
        process_deductions();
      }
      cur = find_rep(tab[find_rep(cur)][d]);
    }
    if (target_v != 0) {
      merge_cosets(cur, target_v);
      process_deductions();
    }
    return find_rep(cur);
  }

  void run_felsch(int stop_defined) {
    for (int c = 1; c <= num_defined && num_defined < stop_defined; c++) {
      if (parent[c] != c) continue;
      for (int d = 0; d < 4 && num_defined < stop_defined; d++) {
        if (parent[c] != c) break;
        if (!tab[c][d]) {
          if (num_defined >= max_cosets) return;
          int nc = new_coset();
          set_edge(c, d, nc);
          process_deductions();
        }
      }
    }
  }
};

using Vec15 = array<int, 15>;
static Vec15 v15_zero() { return Vec15{}; }
static Vec15 v15_scale(const Vec15& a, int k) {
  k = mod5(k);
  Vec15 out{};
  if (!k) return out;
  for (int i = 0; i < 15; i++) out[i] = (a[i] * k) % 5;
  return out;
}
static Vec15 v15_add(const Vec15& a, const Vec15& b, int kb = 1) {
  kb = mod5(kb);
  Vec15 out = a;
  if (!kb) return out;
  for (int i = 0; i < 15; i++) out[i] = mod5(out[i] + kb * b[i]);
  return out;
}

struct Rel15Basis {
  array<Vec15, 15> piv{};
  array<bool, 15> has{};
  int rank = 0;

  void add_rel(Vec15 r) {
    for (int i = 0; i < 15; i++) {
      r[i] = mod5(r[i]);
      if (!r[i]) continue;
      if (!has[i]) {
        piv[i] = v15_scale(r, INV5[r[i]]);
        has[i] = true;
        rank++;
        return;
      }
      r = v15_add(r, piv[i], 5 - r[i]);
    }
  }

  bool compatible_with(const Vec15& theta) const {
    for (int i = 0; i < 15; i++)
      if (has[i]) {
        int s = 0;
        for (int j = 0; j < 15; j++) s += piv[i][j] * theta[j];
        if (s % 5 != 0) return false;
      }
    return true;
  }
};

struct ChordUF {
  vector<int> par;
  vector<int> sc;
  vector<Vec15> off;
  vector<bool> pinned;
  vector<Vec15> pin_val;

  explicit ChordUF(int n_)
      : par(n_), sc(n_, 1), off(n_, v15_zero()), pinned(n_, false), pin_val(n_, v15_zero()) {
    iota(par.begin(), par.end(), 0);
  }

  int find_compress(int x) {
    if (par[x] == x) return x;
    int p = par[x];
    int r = find_compress(p);
    off[x] = v15_add(off[x], off[p], sc[x]);
    sc[x] = (sc[x] * sc[p]) % 5;
    par[x] = r;
    return r;
  }

  tuple<int, int, Vec15> eval(int x) {
    int r = find_compress(x);
    if (pinned[r]) return {-1, 0, v15_add(off[x], pin_val[r], sc[x])};
    return {r, sc[x], off[x]};
  }

  void pin_root(int r, const Vec15& val) {
    assert(par[r] == r && !pinned[r]);
    pinned[r] = true;
    pin_val[r] = val;
  }

  void link_roots(int r1, int c1, int r2, int c2, const Vec15& rhs) {
    assert(par[r1] == r1 && par[r2] == r2 && r1 != r2 && !pinned[r1] && !pinned[r2]);
    int inv_c1 = INV5[mod5(c1)];
    int m_inv = mod5(5 - inv_c1);
    par[r1] = r2;
    sc[r1] = (m_inv * mod5(c2)) % 5;
    off[r1] = v15_scale(rhs, m_inv);
  }
};

struct ChordCohomologySolver {
  ChordUF uf;
  Rel15Basis rel15;
  vector<pair<vector<pair<int, int>>, Vec15>> higher_rows;

  explicit ChordCohomologySolver(int num_chords) : uf(num_chords) {}

  void process_equation(const map<int, int>& raw_chords, Vec15 rhs) {
    map<int, int> root_c;
    for (auto [cid, coeff] : raw_chords) {
      coeff = mod5(coeff);
      if (!coeff) continue;
      auto [r, sr, ovec] = uf.eval(cid);
      rhs = v15_add(rhs, ovec, coeff);
      if (r >= 0) root_c[r] = (root_c[r] + coeff * sr) % 5;
    }
    vector<pair<int, int>> nz;
    for (auto [r, c] : root_c)
      if (c) nz.emplace_back(r, c);
    if (nz.empty()) rel15.add_rel(rhs);
    else if (nz.size() == 1)
      uf.pin_root(nz[0].first, v15_scale(rhs, mod5(5 - INV5[nz[0].second])));
    else if (nz.size() == 2)
      uf.link_roots(nz[0].first, nz[0].second, nz[1].first, nz[1].second, rhs);
    else higher_rows.emplace_back(std::move(nz), rhs);
  }

  void finalize() {
    bool progress = true;
    while (progress && !higher_rows.empty()) {
      progress = false;
      vector<pair<vector<pair<int, int>>, Vec15>> next_rows;
      next_rows.reserve(higher_rows.size());
      for (auto& [terms, rhs] : higher_rows) {
        map<int, int> root_c;
        Vec15 cur_rhs = rhs;
        for (auto [cid, coeff] : terms) {
          auto [r, sr, ovec] = uf.eval(cid);
          cur_rhs = v15_add(cur_rhs, ovec, coeff);
          if (r >= 0) root_c[r] = (root_c[r] + coeff * sr) % 5;
        }
        vector<pair<int, int>> nz;
        for (auto [r, c] : root_c)
          if (c) nz.emplace_back(r, c);
        if (nz.empty()) {
          rel15.add_rel(cur_rhs);
          progress = true;
        } else if (nz.size() == 1) {
          uf.pin_root(nz[0].first, v15_scale(cur_rhs, mod5(5 - INV5[nz[0].second])));
          progress = true;
        } else if (nz.size() == 2) {
          uf.link_roots(nz[0].first, nz[0].second, nz[1].first, nz[1].second, cur_rhs);
          progress = true;
        } else {
          next_rows.emplace_back(std::move(nz), cur_rhs);
        }
      }
      higher_rows.swap(next_rows);
    }

    unordered_map<int, pair<vector<pair<int, int>>, Vec15>> sparse_piv;
    sparse_piv.reserve(higher_rows.size());
    sort(higher_rows.begin(), higher_rows.end(),
         [](const auto& a, const auto& b) { return a.first.size() < b.first.size(); });

    for (auto& [terms, rhs] : higher_rows) {
      map<int, int> row_map;
      Vec15 cur_rhs = rhs;
      for (auto [cid, coeff] : terms) {
        auto [r, sr, ovec] = uf.eval(cid);
        cur_rhs = v15_add(cur_rhs, ovec, coeff);
        if (r >= 0) row_map[r] = (row_map[r] + coeff * sr) % 5;
      }
      bool stored_pivot = false;
      while (!row_map.empty()) {
        auto it0 = row_map.begin();
        if (it0->second == 0) {
          row_map.erase(it0);
          continue;
        }
        int pcol = it0->first, pval = it0->second;
        auto pit = sparse_piv.find(pcol);
        if (pit == sparse_piv.end()) {
          int inv_p = INV5[pval];
          vector<pair<int, int>> norm_terms;
          norm_terms.reserve(row_map.size());
          for (auto [c, v] : row_map)
            if (v) norm_terms.emplace_back(c, (v * inv_p) % 5);
          sparse_piv.emplace(pcol, make_pair(std::move(norm_terms), v15_scale(cur_rhs, inv_p)));
          stored_pivot = true;
          break;
        }
        int factor = mod5(5 - pval);
        const auto& [pterms, prhs] = pit->second;
        for (auto [c, v] : pterms) {
          int nv = (row_map[c] + factor * v) % 5;
          if (nv == 0) row_map.erase(c);
          else row_map[c] = nv;
        }
        cur_rhs = v15_add(cur_rhs, prhs, factor);
      }
      if (!stored_pivot && row_map.empty()) rel15.add_rel(cur_rhs);
    }
  }
};

static Vec15 shift15(const Vec15& v) {
  Vec15 out{};
  for (int i = 0; i < 5; i++)
    for (int c = 0; c < 3; c++)
      out[3 * ((i + 1) % 5) + c] = v[3 * i + c];
  return out;
}

static Vec15 diff15(const Vec15& v) {
  return v15_add(shift15(v), v, 4);
}

static array<int, 5> computeShiftDiffRanks(const Rel15Basis& rel15) {
  // Check v_0-shift invariance of the deduced 15-generator relation subspace W:
  Rel15Basis invCheck = rel15;
  for (int i = 0; i < 15; i++)
    if (rel15.has[i]) invCheck.add_rel(shift15(rel15.piv[i]));
  assert(invCheck.rank == rel15.rank);

  array<int, 5> rks{};
  for (int k = 0; k < 5; k++) {
    Rel15Basis b = rel15;
    for (int m = 0; m < 15; m++) {
      Vec15 e{};
      e[m] = 1;
      for (int step = 0; step < k; step++) e = diff15(e);
      b.add_rel(e);
    }
    rks[k] = b.rank - rel15.rank;
  }
  return rks;
}

static void testSparseChordSolver() {
  // Regression 1: single 3-chord equation x_0 + x_1 + x_2 + e_0 = 0 leaves free chords,
  // so it MUST NOT deduce e_0 = 0 (rank == 0).
  {
    ChordCohomologySolver s(3);
    Vec15 e0{};
    e0[0] = 1;
    s.process_equation({{0, 1}, {1, 1}, {2, 1}}, e0);
    s.finalize();
    assert(s.rel15.rank == 0);
  }
  // Regression 2: 4 equations in 4 chords with 2 linear dependencies among the chord rows:
  //   x_0 + x_1 + x_2 - e_0 = 0
  //   x_0 + x_1 + x_2 - e_1 = 0              => e_0 - e_1 = 0
  //   x_1 + 2 x_2 + x_3 - e_2 = 0
  //   2 x_0 + 3 x_1 + 4 x_2 + x_3 - e_3 = 0  => 2 e_0 + e_2 - e_3 = 0
  {
    ChordCohomologySolver s(4);
    auto neg_e = [](int idx) {
      Vec15 v{};
      v[idx] = 4;
      return v;
    };
    s.process_equation({{0, 1}, {1, 1}, {2, 1}}, neg_e(0));
    s.process_equation({{0, 1}, {1, 1}, {2, 1}}, neg_e(1));
    s.process_equation({{1, 1}, {2, 2}, {3, 1}}, neg_e(2));
    s.process_equation({{0, 2}, {1, 3}, {2, 4}, {3, 1}}, neg_e(3));
    s.finalize();
    assert(s.rel15.rank == 2);
    Vec15 good_theta{};
    good_theta[0] = 2;
    good_theta[1] = 2;
    good_theta[2] = 1;
    good_theta[3] = 0; // 2*2 + 1 = 5 = 0 mod 5
    assert(s.rel15.compatible_with(good_theta));
    Vec15 bad_theta = good_theta;
    bad_theta[3] = 1;
    assert(!s.rel15.compatible_with(bad_theta));
  }
}

struct RsResult {
  int live_cosets;
  int dim_upper;
  array<int, 5> shift_ranks;
  bool ok_lambda;
  bool ok_star;
  bool ok_quad;
};

static RsResult runRsExperiment(const string& name, int max_root_len, bool include_roots33,
                                int star_pow_len, bool include_Sm1, bool include_J1,
                                const string& extra_rel, int stop_cosets, int max_cosets) {
  const string L = "abA", C = "Aba";
  auto pwr_s = [](const string& w, int k) {
    string out;
    if (k >= 0)
      for (int i = 0; i < k; i++) out += w;
    else {
      string iw = inv_signed(w);
      for (int i = 0; i < -k; i++) out += iw;
    }
    return out;
  };
  vector<string> v_s(5);
  for (int j = 0; j < 5; j++) {
    v_s[j] = red_c5c5(pwr_s(C, -j) + pwr_s("b", -j) + L + pwr_s("b", j - 1) + pwr_s(C, j + 1));
  }
  const string Sm1_s = red_c5c5(v_s[0] + v_s[4] + v_s[3] + v_s[2] + v_s[1]);
  const string J1_s = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB";

  auto rels = generate_fifth_power_relators(max_root_len);
  if (include_roots33) {
    const vector<string> r33 = {"x",       "Y",        "Yx",      "Yxx",     "YxxY",    "YxxYx",
                                "Yxxyx",   "YxxyxYXX", "YxxyXyx", "YxYXX",   "YxYXXYX", "Yxyx",
                                "YxyxxyX", "YxyX",     "YYX",     "YYXYXX",  "YYXX",    "YX",
                                "YXYXX",   "yyX",      "YXX",     "YxxyX",   "YxYX",    "Yxyxx",
                                "YxxyXX",  "YxyxY",    "YxxYxY",  "YxxyxY",  "YxYYXX",  "YxxyyX",
                                "YxYYX",   "YxyyX",    "YxxYYx"};
    for (const auto& pat : r33) {
      string s1, s2;
      for (char c : pat) {
        if (c == 'x') {
          s1 += 'a';
          s2 += 'b';
        } else if (c == 'X') {
          s1 += 'A';
          s2 += 'B';
        } else if (c == 'y') {
          s1 += 'b';
          s2 += 'a';
        } else if (c == 'Y') {
          s1 += 'B';
          s2 += 'A';
        }
      }
      if (!red_c5c5(s1 + s1 + s1 + s1 + s1).empty())
        rels.push_back(to_word(s1 + s1 + s1 + s1 + s1));
      if (!red_c5c5(s2 + s2 + s2 + s2 + s2).empty())
        rels.push_back(to_word(s2 + s2 + s2 + s2 + s2));
    }
  }
  rels.push_back(to_word("abABBabABBabABBabABBabABB"));
  if (include_Sm1) rels.push_back(to_word(Sm1_s));
  if (include_J1) rels.push_back(to_word(J1_s));
  if (!extra_rel.empty()) rels.push_back(to_word(extra_rel));

  CosetTable ct(max_cosets, rels);
  int z0 = ct.new_coset();
  auto w_v0 = to_word(v_s[0]), w_v1 = to_word(v_s[1]), w_v2 = to_word(v_s[2]),
       w_v3 = to_word(v_s[3]), w_v4 = to_word(v_s[4]);
  int z[5];
  z[0] = z0;
  for (int i = 0; i < 4; i++) z[i + 1] = ct.trace_and_define(z[i], w_v0);
  ct.trace_and_define(z[4], w_v0, z[0]);
  for (int i = 0; i < 5; i++) {
    ct.trace_and_define(z[i], w_v1, z[i]);
    ct.trace_and_define(z[i], w_v2, z[i]);
    ct.trace_and_define(z[i], w_v3, z[i]);
    ct.trace_and_define(z[i], w_v4, z[(i + 4) % 5]);
  }
  ct.run_felsch(stop_cosets);

  int root_rep = ct.find_rep(z0);
  unordered_map<int, int> rep2id;
  vector<int> id2rep;
  rep2id[root_rep] = 0;
  id2rep.push_back(root_rep);
  queue<int> bfs;
  bfs.push(0);

  vector<array<int, 4>> adj = {{-1, -1, -1, -1}};
  vector<array<int, 4>> adj_eidx = {{0, 0, 0, 0}};
  int num_chords = 0;
  vector<int> edge_chord = {-1};

  while (!bfs.empty()) {
    int u = bfs.front();
    bfs.pop();
    int ru = id2rep[u];
    for (int d = 0; d < 4; d++) {
      int rv = ct.tab[ru][d];
      if (!rv) continue;
      rv = ct.find_rep(rv);
      int v;
      bool newly_discovered = false;
      auto it = rep2id.find(rv);
      if (it == rep2id.end()) {
        v = int(id2rep.size());
        rep2id[rv] = v;
        id2rep.push_back(rv);
        adj.push_back({-1, -1, -1, -1});
        adj_eidx.push_back({0, 0, 0, 0});
        bfs.push(v);
        newly_discovered = true;
      } else {
        v = it->second;
      }
      adj[u][d] = v;
      if (!adj_eidx[u][d]) {
        int eidx = int(edge_chord.size());
        int cid = newly_discovered ? -1 : num_chords++;
        edge_chord.push_back(cid);
        if ((d & 1) == 0) {
          adj_eidx[u][d] = +eidx;
          adj_eidx[v][inv_dir(d)] = -eidx;
        } else {
          adj_eidx[u][d] = -eidx;
          adj_eidx[v][inv_dir(d)] = +eidx;
        }
      }
    }
  }
  const int V_live = int(id2rep.size());

  auto trace_closed_chords = [&](int u, const vector<int>& w, map<int, int>& chord_coeffs) -> bool {
    chord_coeffs.clear();
    int cur = u;
    for (int d : w) {
      int nxt = adj[cur][d];
      if (nxt < 0) return false;
      int se = adj_eidx[cur][d];
      int cid = edge_chord[abs(se)];
      if (cid >= 0) chord_coeffs[cid] = (chord_coeffs[cid] + (se > 0 ? 1 : 4)) % 5;
      cur = nxt;
    }
    return cur == u;
  };

  ChordCohomologySolver solver(num_chords);

  for (int i = 0; i < 5; i++) {
    vector<int> prefix_i, suffix_i;
    for (int r = 0; r < i; r++) prefix_i.insert(prefix_i.end(), w_v0.begin(), w_v0.end());
    auto w_iv0 = to_word(inv_signed(v_s[0]));
    for (int r = 0; r < i; r++) suffix_i.insert(suffix_i.end(), w_iv0.begin(), w_iv0.end());
    const vector<int>* mids[3] = {&w_v1, &w_v2, &w_v3};
    for (int k = 0; k < 3; k++) {
      vector<int> full_w = prefix_i;
      full_w.insert(full_w.end(), mids[k]->begin(), mids[k]->end());
      full_w.insert(full_w.end(), suffix_i.begin(), suffix_i.end());
      map<int, int> cc;
      bool ok = trace_closed_chords(0, full_w, cc);
      assert(ok);
      Vec15 rhs = v15_zero();
      rhs[3 * i + k] = 4;
      solver.process_equation(cc, rhs);
    }
  }

  uint64_t star_loops = 0;
  if (star_pow_len > 0) {
    vector<vector<int>> star_gens(10);
    for (int j = 0; j < 5; j++) {
      star_gens[j] = to_word(v_s[j]);
      star_gens[j + 5] = to_word(inv_signed(v_s[j]));
    }
    vector<int> z_ids(5);
    for (int i = 0; i < 5; i++) z_ids[i] = rep2id.at(ct.find_rep(z[i]));
    vector<int> cur_seq;
    auto dfs_star = [&](auto&& self, int depth) -> void {
      if (depth > 0) {
        vector<int> one_w;
        for (int gidx : cur_seq)
          one_w.insert(one_w.end(), star_gens[gidx].begin(), star_gens[gidx].end());
        vector<int> five_w;
        five_w.reserve(one_w.size() * 5);
        for (int r = 0; r < 5; r++) five_w.insert(five_w.end(), one_w.begin(), one_w.end());
        map<int, int> cc_st;
        for (int zi : z_ids) {
          bool ok = trace_closed_chords(zi, five_w, cc_st);
          assert(ok);
          star_loops++;
          solver.process_equation(cc_st, v15_zero());
        }
      }
      if (depth == star_pow_len) return;
      int last = cur_seq.empty() ? -1 : cur_seq.back();
      for (int g = 0; g < 10; g++) {
        if (last >= 0 && abs(last - g) == 5) continue;
        if (cur_seq.size() >= 2 && cur_seq[cur_seq.size() - 1] == g &&
            cur_seq[cur_seq.size() - 2] == g)
          continue;
        cur_seq.push_back(g);
        self(self, depth + 1);
        cur_seq.pop_back();
      }
    };
    dfs_star(dfs_star, 0);
  }

  uint64_t closed_rel_loops = 0;
  map<int, int> cc;
  for (int u = 0; u < V_live; u++) {
    for (const auto& rel_w : rels) {
      if (trace_closed_chords(u, rel_w, cc)) {
        closed_rel_loops++;
        solver.process_equation(cc, v15_zero());
      }
    }
  }

  solver.finalize();
  const auto& rel15 = solver.rel15;
  auto shift_ranks = computeShiftDiffRanks(rel15);

  Vec15 ch_lambda{}, ch_star{}, ch_quad{};
  for (int i = 0; i < 5; i++) {
    ch_lambda[3 * i + 0] = mod5(i);
    ch_lambda[3 * i + 1] = 0;
    ch_lambda[3 * i + 2] = mod5(-i);

    ch_star[3 * i + 0] = 0;
    ch_star[3 * i + 1] = mod5(i);
    ch_star[3 * i + 2] = mod5(-i);

    ch_quad[3 * i + 0] = mod5(i * i);
    ch_quad[3 * i + 1] = 0;
    ch_quad[3 * i + 2] = mod5(-i * i);
  }

  RsResult res{V_live, 15 - rel15.rank, shift_ranks, rel15.compatible_with(ch_lambda),
               rel15.compatible_with(ch_star), rel15.compatible_with(ch_quad)};
  cout << "  [" << name << "] live_cosets=" << V_live << " star_loops=" << star_loops
       << " rel_loops=" << closed_rel_loops << " dim_upper=" << res.dim_upper
       << " (T-1)^k=[" << shift_ranks[0] << "," << shift_ranks[1] << "," << shift_ranks[2]
       << "," << shift_ranks[3] << "," << shift_ranks[4] << "]"
       << " lambda=" << (res.ok_lambda ? "ALIVE" : "KILLED")
       << " lambda*=" << (res.ok_star ? "ALIVE" : "KILLED")
       << " quad=" << (res.ok_quad ? "ALIVE" : "KILLED") << endl;
  return res;
}

static void runSchreierCohomologyAudit(bool extended) {
  cout << "\n=== PART 3: Reidemeister-Schreier F_5^15 Cohomology & Finite Controls ===" << endl;
  testSparseChordSolver();
  const string L = "abA", C = "Aba";
  auto pwr_s = [](const string& w, int k) {
    string out;
    if (k >= 0)
      for (int i = 0; i < k; i++) out += w;
    else {
      string iw = inv_signed(w);
      for (int i = 0; i < -k; i++) out += iw;
    }
    return out;
  };
  vector<string> v_s(5);
  for (int j = 0; j < 5; j++) {
    v_s[j] = red_c5c5(pwr_s(C, -j) + pwr_s("b", -j) + L + pwr_s("b", j - 1) + pwr_s(C, j + 1));
  }
  const string S2_word = "bABABaBBabAbABababABBABaBabAABabbabAbbABaa"; // a^-1 J_2 a = S_2
  auto u_word = [&](int i, int k) {
    return red_c5c5(pwr_s(v_s[0], i) + v_s[k + 1] + pwr_s(v_s[0], -i));
  };
  const string delta_hat = red_c5c5(inv_signed(u_word(4, 0)) + u_word(0, 2) +
                                    inv_signed(u_word(1, 1)) + u_word(3, 1) + u_word(0, 1) +
                                    inv_signed(u_word(0, 2)) + u_word(0, 0) +
                                    inv_signed(u_word(4, 1)));
  const string E_minus = "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB";

  const array<int, 5> rk441 = {9, 6, 4, 2, 0};
  const array<int, 5> rk411 = {6, 3, 2, 1, 0};

  auto rS2 = runRsExperiment("CORE star_len<=2", 1, false, 2, true, false, "", 500, 5000);
  auto rS3 = runRsExperiment("CORE star_len<=3", 1, false, 3, true, false, "", 500, 5000);
  auto rS4 = runRsExperiment("CORE star_len<=4", 1, false, 4, true, false, "", 500, 5000);
  assert(rS2.shift_ranks == rk441 && rS3.shift_ranks == rk441 && rS4.shift_ranks == rk441);
  assert(rS4.ok_lambda && rS4.ok_star && rS4.ok_quad);

  auto cS2 = runRsExperiment("CTRL + S_2=1", 2, false, 3, true, false, S2_word, 5000, 20000);
  assert(cS2.shift_ranks == rk411 && cS2.ok_lambda && !cS2.ok_star && cS2.ok_quad);

  auto cDL = runRsExperiment("CTRL + delta_hat=1", 2, false, 3, true, false, delta_hat, 5000, 20000);
  assert(cDL.shift_ranks == rk411 && !cDL.ok_lambda && !cDL.ok_star && !cDL.ok_quad);

  auto cEM50 = runRsExperiment("FINITE-CTRL roots33+E_-=1 (50k cosets)", 5, true, 3, true, true,
                               E_minus, 50000, 80000);
  assert(cEM50.shift_ranks == rk441 && cEM50.ok_lambda && cEM50.ok_star);

  if (extended) {
    auto cEM150 = runRsExperiment("FINITE-CTRL roots33+E_-=1 (150k cosets)", 5, true, 3, true, true,
                                  E_minus, 150000, 260000);
    assert(cEM150.shift_ranks == rk441 && cEM150.ok_lambda && cEM150.ok_star);
  }
  cout << "  VERIFIED (4,4,1) shift-rank plateau [9,6,4,2,0], (4,1,1) S_2/delta_hat drops [6,3,2,1,0], sparse-pivot regression, and bounded finite-control survival."
       << endl;
}

} // namespace

int main(int argc, char** argv) {
  int halfLen = 8; // default |c| <= 16 (< 5s)
  bool extendedRs = false;
  for (int i = 1; i < argc; i++) {
    string arg = argv[i];
    if (arg == "--mitm20") halfLen = 10;
    else if (arg == "--mitm28") halfLen = 14;
    else if (arg == "--extended") extendedRs = true;
    else {
      cerr << "Usage: " << argv[0] << " [--mitm20 | --mitm28] [--extended]" << endl;
      return 2;
    }
  }

  readTable();
  buildBasisDag();

  Aut sigmaHww, phiHww;
  sigmaHww.init(evalSigned("aB", genA(), genB()), genB());
  phiHww.init(evalSigned("BaB", genA(), genB()), genB());

  const string v0Dm1 = red_c5c5("abABAba" + sigmaStr("bAba", 4));
  const string v0Dm2 = red_c5c5("abABAba" + red_c5c5(sigmaStr("bAba", 4) + sigmaStr("bAba", 3)));
  {
    auto pwr_s = [](const string& w, int k) {
      string out;
      if (k >= 0)
        for (int i = 0; i < k; i++) out += w;
      else {
        string iw = inv_signed(w);
        for (int i = 0; i < -k; i++) out += iw;
      }
      return out;
    };
    vector<string> v_s(5);
    for (int j = 0; j < 5; j++) {
      v_s[j] = red_c5c5(pwr_s("Aba", -j) + pwr_s("b", -j) + "abA" + pwr_s("b", j - 1) +
                        pwr_s("Aba", j + 1));
    }
    const string Sm1_lit = red_c5c5(v_s[0] + v_s[4] + v_s[3] + v_s[2] + v_s[1]);
    const string Sm2_lit = red_c5c5(v_s[0] + v_s[3] + v_s[1] + v_s[4] + v_s[2]);
    string cur1, cur2;
    int m1 = 0, m2 = 0;
    for (int r = 0; r < 5; r++) {
      cur1 = red_c5c5(cur1 + sigmaStr(v0Dm1, m1));
      m1 = mod5(m1 + 4);
      cur2 = red_c5c5(cur2 + sigmaStr(v0Dm2, m2));
      m2 = mod5(m2 + 3);
    }
    assert(cur1 == Sm1_lit);
    assert(cur2 == Sm2_lit);
    assert(simplify_c5c5(cur2).size() == 47);
  }

  runLayerTraceAndAssertions(sigmaHww, phiHww, v0Dm1, v0Dm2);
  runMitmAudit(halfLen, sigmaHww, phiHww, v0Dm1, v0Dm2);
  runSchreierCohomologyAudit(extendedRs);

  cout << "\nALL EXTENSION CENTRALIZER AND STAR COHOMOLOGY CHECKS PASSED." << endl;
  return 0;
}
