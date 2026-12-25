// gemini-6135, #880
// Standalone C++17 verifier for:
//   Part 1: [1A] Class-3 BCH3Five projective ray space (781 rays: 6 central gamma_3, 25 non-central
//                zero-vector gamma_2 \ gamma_3 defining Z_0, 750 nonzero-vector rays), LabelSeed
//                35-root F_2 fifth-power identity, FullCubicLabels 7-substitution span (dim 702)
//                and degree-11 Magnus + horizontal upper bound V_up (dim 727), and expansion of
//                the proved genuine lower bound by +12 dimensions to dim(V_714) = 714 via the
//                single singular commutator substitution sigma_comm : (a -> a, b -> [b, a]).
//           [1B] Complete 9,765,625-map End_Lie(L_3(F_5)) / End(F_2) invariance of V_714:
//                6 projective-line mass equations on V_up (forcing all 15,625 rank-0 maps in
//                gamma_2^2 to annihilate V_up), 0 escapes across all 6 generators of Aut(L_3(F_5))
//                (7,500,000 rank-2 maps), and 0 escapes across all 125 canonical rank-1 maps
//                rho_m : (a -> a, b -> m) (m in gamma_2, covering all 2,250,000 rank-1 maps).
//           [1C] Exact F_2 fifth-power identity stress test against V_714 (verifying literal free
//                cancellation prod q_i^5 = 1 in F_2 and membership in V_714, hence Z_0 = 0 and
//                Phi_2 = (0, 0)): LabelSeed (35 roots), J_1 23-factor vs 25-factor (48 roots),
//                all 20 Star/Twists/Products.txt rows lifted to exact literal F_2 fifth-power
//                identities, and 41 distinct burnside-5/data/Products.txt certificate pairs
//                re-collapsed by an independent strict-drop p <= 10 D-letter greedy pass (63 total).
//           [1D] Exact 13-dimensional End(F_2)-submodule lattice of Q_13 = V_up / V_714 under all
//                132 generators (6 Aut(L_3) + (1, b) + 125 canonical rank-1 maps): rank-7 tag map
//                (Z_0, c_0..c_5) cutting out M_12 = ker(Z_0) (dim 12) and N_6 = ker(Z_0, c_0..c_5)
//                (dim 6), nonabelian class-2 IA kernel (order 5^6) giving a 3-drop IA-difference
//                filtration 13 -> 6 -> 4 -> 0, 15,624-vector sweeps of N_6 (soc(N_6) = S_4 =
//                S_1 (+) S_3) and U = End(Im(sigma_comm)) (dim 6, disjoint from S_4), and
//                M_10 = U (+) S_4 (dim 10) giving M_12 / S_4 = (M_10 / S_4) (+) (N_6 / S_4)
//                (6 + 2 = 8) and the 2D nonzero-vector functional Phi_2 : ker(Z_0) ->> F_5^2.
//   Part 2: [2A] Symbolic HWW Central31 tail collector (595 pairs, 32 defining + 7,140 overlap
//                checks = 562 + 2 pure -> 31 graded coords on Star/Law/Basis.check), 68 primitive
//                2- and 4-syllable short root classes (29 listed, 39 unlisted defects d_w in W),
//                exact 4 nonzero-phi short classes (1144, 2134 listed; 1243, 2233 unlisted), and
//                exact 37 / 39 basis defects in ker(Z_0 |_W) (only d_1243: Z_0 = 4 and d_2233:
//                Z_0 = 3 nonzero; E_+ + F_5[G] d_1223 of dim 35 inside 38D ker(Z_0 |_W)).
//           [2B] Explicit 22-root length-<=6 nonzero-vector fifth-power decomposition of both
//                (abAB)^5 and Lean's omegaF2 = (BAba)^5 (conjugate to (abAB)^-5) in C_R ~= F_5^31,
//                plus pure a^5, b^5 balancing lift in F_2.
//   Part 3: [3A] Exact universal Central31 fifth-power enumeration across all of F_2: LCS grading
//                (2,1,2,3,2,4,4,4,6,3,2,1) of R(2,5) (gamma_14(E_R) = 1, gamma_3(E_R)^5 = 1),
//                exact Q_5 = R/gamma_6(R) conjugacy partition (600 x 15,625 + 500 x 625 + 78,125
//                = 5^10), 501 zero-vector fifths, exact gamma_6 fifth-power shift homomorphism
//                (with gamma_10 in kernel), |H_univ| = 1,781,749, and 13,181 heavy-10 keys.
//           [3B] Unconditional unbounded-length Central31 factorization threshold k_min^{E_R}(J_2) = 3:
//                0 solutions at k = 1, 0 solutions at k = 2 across all 1,781,749 differences, and
//                exact k = 3 attainment verified directly on an explicit 3-root pure-F_2 witness.

#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif

#include "../../burnside-infinity/positive/Checks/HWW.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

constexpr int kInv5[5] = {0, 1, 3, 2, 4};
inline int mod5(int x) { return ((x % 5) + 5) % 5; }

std::string findRepoRoot() {
  for (const std::string &cand : {".", "../..", "../../.."}) {
    std::ifstream f(cand + "/research/burnside-rank/Star/Twists/Products.txt");
    if (f.good()) return cand;
  }
  assert(false && "Could not locate repository root");
  return ".";
}

// Free-group word utilities on alphabet {a, b, A, B}.
inline char invChar(char c) { return char(c ^ 32); }

std::string invStr(const std::string &w) {
  std::string out(w.rbegin(), w.rend());
  for (char &c : out) c = invChar(c);
  return out;
}

std::string freeRed(const std::string &w) {
  std::string st;
  st.reserve(w.size());
  for (char c : w) {
    if (!st.empty() && st.back() == invChar(c)) st.pop_back();
    else st.push_back(c);
  }
  return st;
}

std::string repeatStr(const std::string &w, int k) {
  if (k < 0) return repeatStr(invStr(w), -k);
  std::string out;
  out.reserve(w.size() * size_t(k));
  for (int i = 0; i < k; ++i) out += w;
  return out;
}

std::string xyToAb(const std::string &s) {
  std::string out = s;
  for (char &c : out) {
    if (c == 'x') c = 'a';
    else if (c == 'X') c = 'A';
    else if (c == 'y') c = 'b';
    else if (c == 'Y') c = 'B';
  }
  return out;
}

// Lift a C_5 * C_5 identity W = 1 in D to exact conjugates of a^+-1, b^+-1 in F_2
// whose fifth powers right-multiply W to 1 in F_2.
std::vector<std::string> liftDIdentityToF2PureRoots(const std::string &W) {
  std::string st;
  std::vector<std::string> peeled;
  for (char c : W) {
    if (!st.empty() && st.back() == invChar(c)) {
      st.pop_back();
    } else {
      st.push_back(c);
      size_t L = st.size();
      if (L >= 5 && st[L - 1] == c && st[L - 2] == c && st[L - 3] == c && st[L - 4] == c && st[L - 5] == c) {
        st.resize(L - 5);
        peeled.push_back(freeRed(st + std::string(1, c) + invStr(st)));
      }
    }
  }
  assert(st.empty());
  std::vector<std::string> extra;
  extra.reserve(peeled.size());
  for (auto it = peeled.rbegin(); it != peeled.rend(); ++it) {
    extra.push_back(invStr(*it));
  }
  return extra;
}

// ============================================================================
// PART 1: BCH3Five, 702 -> 714 Expansion, End(F_2) Closure, & Q_13 Lattice
// ============================================================================

using Bch5 = std::array<int, 5>;

Bch5 bchMul(const Bch5 &L, const Bch5 &R) {
  int x = L[0], y = L[1], z = L[2], u = L[3], v = L[4];
  int a = R[0], b = R[1], c = R[2], d = R[3], e = R[4];
  int h = y * a - x * b;
  return {
      mod5(x + a),
      mod5(y + b),
      mod5(z + c + 3 * h),
      mod5(u + d + 3 * (z * a - x * c + h * (a - x))),
      mod5(v + e + 3 * (z * b - y * c + h * (b - y)))
  };
}

Bch5 bchPow(Bch5 base, int k) {
  k = mod5(k);
  Bch5 r = {0, 0, 0, 0, 0};
  for (int i = 0; i < k; ++i) r = bchMul(r, base);
  return r;
}

Bch5 bchComm(const Bch5 &u, const Bch5 &v) {
  return bchMul(bchMul(bchPow(u, 4), bchPow(v, 4)), bchMul(u, v));
}

Bch5 evalBchWord(const std::string &w) {
  Bch5 r = {0, 0, 0, 0, 0};
  for (char c : w) {
    Bch5 step = {0, 0, 0, 0, 0};
    if (c == 'a') step[0] = 1;
    else if (c == 'A') step[0] = 4;
    else if (c == 'b') step[1] = 1;
    else if (c == 'B') step[1] = 4;
    else assert(false);
    r = bchMul(r, step);
  }
  return r;
}

int codeBch(const Bch5 &g) {
  int c = 0;
  for (int i = 0; i < 5; ++i) c = c * 5 + g[i];
  return c;
}

template <size_t N>
struct F5Space {
  std::array<std::array<uint8_t, N>, N> piv{};
  std::array<bool, N> has{};
  std::vector<std::array<uint8_t, N>> basis;

  bool insert(std::array<uint8_t, N> row) {
    for (size_t j = 0; j < N; ++j) {
      if (row[j]) {
        if (!has[j]) {
          int inv = kInv5[row[j]];
          for (size_t k = j; k < N; ++k) piv[j][k] = uint8_t((row[k] * inv) % 5);
          has[j] = true;
          basis.push_back(piv[j]);
          return true;
        }
        int v = 5 - row[j];
        for (size_t k = j; k < N; ++k) row[k] = uint8_t((row[k] + v * piv[j][k]) % 5);
      }
    }
    return false;
  }

  std::array<uint8_t, N> reduce(std::array<uint8_t, N> row) const {
    for (size_t j = 0; j < N; ++j) {
      if (row[j] && has[j]) {
        int v = 5 - row[j];
        for (size_t k = j; k < N; ++k) row[k] = uint8_t((row[k] + v * piv[j][k]) % 5);
      }
    }
    return row;
  }

  bool contains(const std::array<uint8_t, N> &row) const {
    auto r = reduce(row);
    for (uint8_t x : r) if (x) return false;
    return true;
  }
};

// Parse root lists from Burnside5/Tools/J1.lean and J1Ten.lean.
std::vector<std::string> parseLeanRootsFile(const std::string &path) {
  std::ifstream in(path);
  assert(in.good());
  std::string line;
  bool inRoots = false;
  std::vector<std::string> roots;
  while (std::getline(in, line)) {
    if (line.find("def roots : List Word :=") != std::string::npos) {
      inRoots = true;
      continue;
    }
    if (!inRoots) continue;
    auto lb = line.find('[');
    auto rb = line.find(']');
    if (lb != std::string::npos && rb != std::string::npos && rb > lb) {
      std::string w;
      for (size_t i = lb + 1; i < rb; ++i) {
        char c = line[i];
        if (c == 'a' || c == 'b' || c == 'A' || c == 'B') w.push_back(c);
      }
      assert(!w.empty());
      roots.push_back(w);
    }
    if (line.find("]]") != std::string::npos) break;
  }
  return roots;
}

// Reduce a word in D = C_5 * C_5 (canonicalizing x^3 -> X^2, x^4 -> X, x^5 -> "").
std::string dRed(const std::string &w) {
  std::vector<std::pair<char, int>> st;
  for (char c : w) {
    char base = (c == 'a' || c == 'A') ? 'a' : 'b';
    int d = (c == 'a' || c == 'b') ? 1 : 4;
    if (!st.empty() && st.back().first == base) {
      st.back().second = (st.back().second + d) % 5;
      if (st.back().second == 0) st.pop_back();
    } else {
      st.push_back({base, d});
    }
  }
  std::string out;
  for (auto [base, d] : st) {
    if (d <= 2) out.append(size_t(d), base);
    else out.append(size_t(5 - d), invChar(base));
  }
  return out;
}

bool hasBothBases(const std::string &w) {
  bool hasA = false, hasB = false;
  for (char c : w) {
    if (c == 'a' || c == 'A') hasA = true;
    else hasB = true;
  }
  return hasA && hasB;
}

// Deterministic strict-drop D = C_5 * C_5 fifth-power greedy collapse (period p <= 10 D-letters
// across cyclic shifts), returning literal F_2 roots r_1..r_m with r_1^5..r_m^5 == target in D.
bool greedyDCollapse(const std::string &target, std::vector<std::string> &dRootsOut) {
  dRootsOut.clear();
  std::string cur = dRed(target);
  std::string conjG;
  while (!cur.empty()) {
    // Cyclically peel outer D-cancellations while updating conjG, stopping on single syllables.
    while (cur.size() >= 2 && hasBothBases(cur)) {
      char b0 = (cur.front() == 'a' || cur.front() == 'A') ? 'a' : 'b';
      char b1 = (cur.back() == 'a' || cur.back() == 'A') ? 'a' : 'b';
      if (b0 != b1) break;
      conjG = freeRed(conjG + std::string(1, cur.front()));
      cur = dRed(cur.substr(1) + cur.substr(0, 1));
    }
    if (cur.empty()) break;
    bool moved = false;
    int n = int(cur.size());
    for (int p = 2; p <= std::min(10, n) && !moved; ++p) {
      for (int pos = 0; pos < n && !moved; ++pos) {
        std::string r;
        r.reserve(size_t(p));
        for (int k = 0; k < p; ++k) r.push_back(cur[(pos + k) % n]);
        if (dRed(r) != r) continue;
        std::string rot = cur.substr(size_t(pos)) + cur.substr(0, size_t(pos));
        std::string candRot = dRed(repeatStr(invStr(r), 5) + rot);
        if (int(candRot.size()) < n) {
          std::string g1 = freeRed(conjG + cur.substr(0, size_t(pos)));
          dRootsOut.push_back(freeRed(g1 + r + invStr(g1)));
          conjG = std::move(g1);
          cur = std::move(candRot);
          moved = true;
        }
      }
    }
    if (!moved) return false;
  }
  return true;
}

void runPart1(const std::string &repoRoot) {
  std::cout << "=== Part 1: Class-3 702 -> 714 Expansion, End(F_2) Closure, & Q_13 Submodule Lattice ===\n";
  assert(evalBchWord("BAba") == (Bch5{0, 0, 1, 3, 3}));
  {
    std::vector<std::string> mono;
    assert(!greedyDCollapse("aa", mono) && !greedyDCollapse("BB", mono));
  }

  // [1A] Build the 781 projective rays in BCH3Five.
  std::vector<Bch5> lines;
  lines.reserve(781);
  std::array<std::pair<int, int>, 3125> idx{};
  idx[0] = {0, 0};
  for (int i = 1; i < 3125; ++i) {
    Bch5 g{};
    int tmp = i;
    for (int d = 4; d >= 0; --d) {
      g[d] = tmp % 5;
      tmp /= 5;
    }
    int firstNz = 0;
    for (int d = 0; d < 5; ++d) {
      if (g[d]) {
        firstNz = g[d];
        break;
      }
    }
    if (firstNz != 1) continue;
    int lid = int(lines.size());
    for (int k = 1; k <= 4; ++k) {
      Bch5 gk{};
      for (int d = 0; d < 5; ++d) gk[d] = (g[d] * k) % 5;
      idx[codeBch(gk)] = {lid, k};
    }
    lines.push_back(g);
  }
  assert(lines.size() == 781);
  // Confirm ray stratification: 0..5 central gamma_3, 6..30 non-central zero-vector, 31..780 nonzero-vector.
  for (int i = 0; i < 781; ++i) {
    bool zv = (lines[i][0] == 0 && lines[i][1] == 0);
    bool cent = zv && (lines[i][2] == 0);
    assert(cent == (i < 6));
    assert(zv == (i < 31));
  }

  // Reconstruct LabelSeed's 35-root identity.
  auto beta = [](const std::string &w, int n) {
    std::string out;
    for (char c : w) {
      if (c == 'a') out += "a" + repeatStr("b", n);
      else if (c == 'A') out += repeatStr("b", -n) + "A";
      else out.push_back(c);
    }
    return freeRed(out);
  };
  auto ad = [](const std::string &w, const std::string &q) {
    return freeRed(w + q + invStr(w));
  };
  const std::string Q = "abAB", W = "AABaaB", q = freeRed(Q + invStr(W)), p = "AABaaBa", g = "baa";
  std::vector<std::string> seedRoots;
  for (int i = 1; i <= 4; ++i) {
    for (int j = i - 1; j >= 0; --j) {
      for (std::string r : {ad(p, "bA"), std::string("AABaaaa"), std::string("A")}) {
        for (int k = 0; k < j; ++k) r = ad(W, beta(r, -1));
        seedRoots.push_back(ad(repeatStr(q, i), r));
      }
    }
  }
  seedRoots.push_back(q);
  seedRoots.push_back(ad(invStr(g), Q));
  seedRoots.push_back(invStr("Aba"));
  seedRoots.push_back("B");
  seedRoots.push_back(invStr(Q));
  assert(seedRoots.size() == 35);

  auto rootsToVec781 = [&](const std::vector<std::string> &roots) {
    std::string big;
    std::array<uint8_t, 781> row{};
    for (const auto &r : roots) {
      big += repeatStr(r, 5);
      auto [h, c] = idx[codeBch(evalBchWord(r))];
      if (c) row[h] = uint8_t((row[h] + c) % 5);
    }
    assert(freeRed(big).empty());
    return row;
  };
  auto seedRow = rootsToVec781(seedRoots);

  using Rule781 = std::array<std::pair<int, int>, 781>;
  auto makeRule = [&](const Bch5 &f, const Bch5 &gg) {
    Rule781 rule{};
    Bch5 G = bchComm(gg, f);
    Bch5 D = bchComm(G, f);
    Bch5 E = bchComm(G, gg);
    for (int i = 0; i < 781; ++i) {
      int x = lines[i][0], y = lines[i][1], z = lines[i][2], u = lines[i][3], v = lines[i][4];
      int t0 = mod5(z + 3 * x * y);
      int d0 = mod5(u - 3 * t0 * (1 - x) - 3 * x * x * y);
      int e0 = mod5(v - 3 * t0 * (1 - y) + 3 * x * y * y);
      Bch5 img = bchPow(f, x);
      img = bchMul(img, bchPow(gg, y));
      img = bchMul(img, bchPow(G, t0));
      img = bchMul(img, bchPow(D, d0));
      img = bchMul(img, bchPow(E, e0));
      rule[i] = idx[codeBch(img)];
    }
    return rule;
  };

  auto applyRule781 = [](const std::array<uint8_t, 781> &row, const Rule781 &rule) {
    std::array<uint8_t, 781> nxt{};
    for (int i = 0; i < 781; ++i) {
      if (row[i]) {
        auto [j, k] = rule[i];
        if (k) nxt[j] = uint8_t((nxt[j] + row[i] * k) % 5);
      }
    }
    return nxt;
  };

  std::vector<Rule781> rules7 = {
      makeRule({0, 1, 0, 0, 0}, {1, 0, 0, 0, 0}),
      makeRule({2, 0, 0, 0, 0}, {0, 1, 0, 0, 0}),
      makeRule({1, 1, 0, 0, 0}, {0, 1, 0, 0, 0}),
      makeRule({1, 0, 1, 0, 0}, {0, 1, 0, 0, 0}),
      makeRule({1, 0, 0, 1, 0}, {0, 1, 0, 0, 0}),
      makeRule({1, 0, 0, 0, 1}, {0, 1, 0, 0, 0}),
      makeRule({0, 0, 0, 0, 0}, {0, 1, 0, 0, 0})
  };
  Rule781 ruleComm = makeRule({1, 0, 0, 0, 0}, {0, 0, 1, 0, 0});

  F5Space<781> V702;
  V702.insert(seedRow);
  for (size_t qi = 0; qi < V702.basis.size(); ++qi) {
    auto cur = V702.basis[qi];
    for (const auto &rl : rules7) V702.insert(applyRule781(cur, rl));
  }
  assert(V702.basis.size() == 702);

  std::vector<Rule781> rules8 = rules7;
  rules8.push_back(ruleComm);
  F5Space<781> V714 = V702;
  for (size_t qi = 0; qi < V714.basis.size(); ++qi) {
    auto cur = V714.basis[qi];
    for (const auto &rl : rules8) V714.insert(applyRule781(cur, rl));
  }
  assert(V714.basis.size() == 714);
  std::cout << "  [1A] Verified dim(V_702) = " << V702.basis.size()
            << " -> dim(V_714) = " << V714.basis.size()
            << " (+12 genuine dims via (a -> a, b -> [b, a]))\n";

  // Build V_up (dim 727) via FullCubicLabels's exact degree-11 Magnus + horizontal equations.
  std::vector<int> free79;
  for (int i = 0; i < 781; ++i) if (!V702.has[i]) free79.push_back(i);
  assert(free79.size() == 79);
  for (int i = 0; i < 6; ++i) assert(free79[i] == i);

  std::vector<int> magCols;
  auto isLyndon = [](const std::string &w) {
    for (size_t i = 1; i < w.size(); ++i) if (w.substr(i) <= w) return false;
    return true;
  };
  for (int i = 32; i < 4096; ++i) {
    std::string w;
    int len = 31 - __builtin_clz(unsigned(i));
    for (int b = len - 1; b >= 0; --b) w.push_back(((i >> b) & 1) ? '1' : '0');
    if (isLyndon(w) || w == "00000" || w == "11111" || w == "0101010101") magCols.push_back(i);
  }
  assert(magCols.size() == 407);

  auto magnusWord = [](const std::string &w) {
    std::array<uint8_t, 256> u{};
    u[1] = 1;
    for (char c : w) {
      int k = (c == 'a' || c == 'A') ? 0 : 1;
      if (c == 'a' || c == 'b') {
        for (int j = 127; j > 0; --j) u[2 * j + k] = uint8_t((u[2 * j + k] + u[j]) % 5);
      } else {
        for (int j = 1; j <= 127; ++j) u[2 * j + k] = uint8_t((5 + u[2 * j + k] - u[j]) % 5);
      }
    }
    u[1] = 0;
    return u;
  };
  auto fifthMag = [&](const std::string &w) {
    auto u = magnusWord(w);
    std::vector<uint8_t> v(u.begin(), u.end());
    for (int h = 2; h <= 5; ++h) {
      std::vector<uint16_t> a(1u << (h + 7), 0);
      for (size_t i = 2; i < v.size(); ++i) {
        if (!v[i]) continue;
        int deg_i = 31 - __builtin_clz(unsigned(i));
        size_t m = 1u << (h + 7 - deg_i);
        for (size_t j = 2; j < m; ++j) {
          if (!u[j]) continue;
          int deg_j = 31 - __builtin_clz(unsigned(j));
          a[((i - 1) << deg_j) + j] += uint16_t(v[i] * u[j]);
        }
      }
      v.resize(a.size());
      for (size_t i = 0; i < a.size(); ++i) v[i] = uint8_t(a[i] % 5);
    }
    std::array<uint8_t, 407> out{};
    for (size_t ci = 0; ci < 407; ++ci) {
      int i = magCols[ci];
      int d = v[i];
      for (int j = 5; j <= 6; ++j) {
        if ((i >> j) >= 32) d += 2 * v[i >> j] * v[(1 << j) + (i % (1 << j))];
      }
      out[ci] = uint8_t(d % 5);
    }
    return out;
  };

  auto ccStr = [](const std::string &a, const std::string &b) { return invStr(a) + invStr(b) + a + b; };
  const std::string Gs = ccStr("b", "a"), Ds = ccStr(Gs, "a"), Es = ccStr(Gs, "b");
  auto prefixWord = [&](const Bch5 &ln) {
    int x = ln[0], y = ln[1], z = ln[2], u = ln[3], v = ln[4];
    int t = mod5(z + 3 * x * y);
    int d = mod5(u - 3 * t * (1 - x) - 3 * x * x * y);
    int e = mod5(v - 3 * t * (1 - y) + 3 * x * y * y);
    std::string w = repeatStr("a", x) + repeatStr("b", y) + repeatStr(Gs, t) + repeatStr(Ds, d) + repeatStr(Es, e);
    assert(evalBchWord(w) == ln);
    return w;
  };

  std::vector<std::pair<std::string, int>> suffix = {{"aaaaa", 4}, {"bbbbb", 4}};
  std::vector<std::string> level = {Ds, Es};
  for (int i = 4; i <= 7; ++i) {
    std::vector<std::string> nxt;
    for (const auto &w : level) {
      nxt.push_back(ccStr(w, "a"));
      nxt.push_back(ccStr(w, "b"));
    }
    level = std::move(nxt);
    for (const auto &w : level) suffix.push_back({w, i - 1});
  }
  F5Space<407> tailSpace;
  int ns = 0;
  auto gridDfs = [&](auto &self, const std::string &pref, const std::array<uint8_t, 407> &base, size_t start, int budget) -> void {
    for (size_t j = start; j < suffix.size(); ++j) {
      if (suffix[j].second > budget) continue;
      std::string p = pref + suffix[j].first;
      ++ns;
      auto fp = fifthMag(p);
      std::array<uint8_t, 407> diff{};
      for (size_t c = 0; c < 407; ++c) diff[c] = uint8_t((fp[c] + 5 - base[c]) % 5);
      tailSpace.insert(diff);
      self(self, p, base, j, budget - suffix[j].second);
    }
  };
  const std::array<std::pair<int, int>, 6> dirs = {{{1, 0}, {1, 1}, {1, 2}, {1, 3}, {1, 4}, {0, 1}}};
  for (auto [x, y] : dirs) {
    for (int k = 0; k <= 3; ++k) {
      for (int d = 0; d <= 1; ++d) {
        for (int e = 0; e <= 1; ++e) {
          int budget = 6 - k - 2 * d - 2 * e;
          if (budget < 3) continue;
          std::string w = repeatStr("a", x) + repeatStr("b", y) + repeatStr(Gs, k) + repeatStr(Ds, d) + repeatStr(Es, e);
          gridDfs(gridDfs, w, fifthMag(w), 0, budget);
        }
      }
    }
  }
  assert(ns == 936 && tailSpace.basis.size() == 330);

  // Solve on the 79 quotient coords: 407 + 2 = 409 test columns + 79 tag columns = 488.
  F5Space<488> eqSpace;
  for (size_t ci = 0; ci < 79; ++ci) {
    const auto &ln = lines[free79[ci]];
    auto red = tailSpace.reduce(fifthMag(prefixWord(ln)));
    std::array<uint8_t, 488> row{};
    for (size_t j = 0; j < 407; ++j) row[j] = red[j];
    if (ln[1] == 0) {
      row[407] = uint8_t(ln[3]);
      row[408] = uint8_t(ln[4]);
    }
    row[409 + ci] = 1;
    eqSpace.insert(row);
  }
  int magRank = 0, fullRank = 0;
  for (size_t j = 0; j < 407; ++j) if (eqSpace.has[j]) ++magRank;
  for (size_t j = 0; j < 409; ++j) if (eqSpace.has[j]) ++fullRank;
  assert(magRank == 52 && fullRank == 54);

  F5Space<781> Vup = V702;
  int ambCnt = 0;
  for (size_t j = 409; j < 488; ++j) {
    if (!eqSpace.has[j]) continue;
    ++ambCnt;
    std::array<uint8_t, 781> lifted{};
    for (size_t ci = 0; ci < 79; ++ci) lifted[free79[ci]] = eqSpace.piv[j][409 + ci];
    Vup.insert(lifted);
  }
  assert(ambCnt == 25 && Vup.basis.size() == 727);
  for (const auto &r : V714.basis) assert(Vup.contains(r));

  // [1B] Verify all 6 projective-line mass equations on V_up, rank-0 annihilation, and all 125 canonical rank-1 maps!
  for (const auto &r : Vup.basis) {
    for (auto [x0, y0] : dirs) {
      int mass = 0;
      for (int i = 31; i < 781; ++i) {
        if (lines[i][0] == x0 && lines[i][1] == y0) mass = (mass + r[i]) % 5;
      }
      assert(mass == 0);
    }
  }
  // Verify rank-0 basis pairs in gamma_2 x gamma_2 annihilate V_up identically.
  const std::array<Bch5, 3> g2Basis = {{{0, 0, 1, 0, 0}, {0, 0, 0, 1, 0}, {0, 0, 0, 0, 1}}};
  for (const auto &m1 : g2Basis) {
    for (const auto &m2 : g2Basis) {
      auto rl0 = makeRule(m1, m2);
      for (const auto &r : Vup.basis) {
        auto img = applyRule781(r, rl0);
        for (uint8_t x : img) assert(x == 0);
      }
    }
  }
  // Verify V_714 is invariant under all 125 canonical rank-1 maps rho_m : (a -> a, b -> m) (m in gamma_2)!
  for (int c = 0; c < 5; ++c) {
    for (int d = 0; d < 5; ++d) {
      for (int e = 0; e < 5; ++e) {
        auto rl1 = makeRule({1, 0, 0, 0, 0}, {0, 0, c, d, e});
        for (const auto &r : V714.basis) {
          assert(V714.contains(applyRule781(r, rl1)));
        }
      }
    }
  }
  std::cout << "  [1B] Verified 6 projective-line mass laws on V_up (all 15,625 rank-0 maps vanish on V_up)\n"
            << "       and 0 escapes from V_714 across all 6 Aut(L_3) generators + all 125 canonical rank-1 maps\n"
            << "       (=> V_714 is closed under all 3,125^2 = 9,765,625 class-3 Lie endomorphisms)\n";

  // [1C] Stress-test V_714 on tracked literal F_2 fifth-power identities!
  int testedIdentities = 0;
  auto checkF2IdentityInV714 = [&](const std::vector<std::string> &roots) {
    auto v = rootsToVec781(roots);
    assert(V714.contains(v));
    int z0 = 0;
    for (int i = 6; i <= 30; ++i) z0 = (z0 + v[i]) % 5;
    assert(z0 == 0);
    ++testedIdentities;
  };

  // 1) LabelSeed (35 roots)
  checkF2IdentityInV714(seedRoots);

  // 2) J_1 23-factor vs 25-factor (48 roots)
  auto j1_23 = parseLeanRootsFile(repoRoot + "/research/burnside-5/Burnside5/Tools/J1.lean");
  auto j1_25 = parseLeanRootsFile(repoRoot + "/research/burnside-5/Burnside5/Tools/J1Ten.lean");
  assert(j1_23.size() == 23 && j1_25.size() == 25);
  {
    std::vector<std::string> diff = j1_23;
    for (auto it = j1_25.rbegin(); it != j1_25.rend(); ++it) diff.push_back(invStr(*it));
    checkF2IdentityInV714(diff);
  }

  // 3) All 20 rows of Star/Twists/Products.txt lifted to exact literal F_2 fifth-power identities
  {
    std::ifstream twIn(repoRoot + "/research/burnside-rank/Star/Twists/Products.txt");
    assert(twIn.good());
    std::string ln;
    int twCnt = 0;
    while (std::getline(twIn, ln)) {
      if (ln.empty()) continue;
      std::istringstream iss(ln);
      std::string code;
      int cnt = 0, cut = 0;
      iss >> code >> cnt >> cut;
      assert(code.size() == 4);
      std::string target;
      for (size_t i = 0; i < 4; ++i) {
        int d = code[i] - '0';
        char let = (i % 2 == 0) ? 'a' : 'b';
        target += (d <= 2) ? std::string(size_t(d), let) : std::string(size_t(5 - d), char(let ^ 32));
      }
      std::vector<std::string> roots;
      std::string rw;
      while (iss >> rw) roots.push_back(xyToAb(rw));
      assert(int(roots.size()) == cnt);
      roots.push_back(invStr(target));
      std::string W;
      for (const auto &r : roots) W += repeatStr(r, 5);
      auto extra = liftDIdentityToF2PureRoots(W);
      roots.insert(roots.end(), extra.begin(), extra.end());
      checkF2IdentityInV714(roots);
      ++twCnt;
    }
    assert(twCnt == 20);
  }

  // 4) Re-collapsed rows of research/burnside-5/data/Products.txt via independent strict-drop p <= 10 greedy pass
  int recollapsedDiffs = 0, maxRootsTested = 48;
  {
    std::ifstream pIn(repoRoot + "/research/burnside-5/data/Products.txt");
    assert(pIn.good());
    std::string ln;
    int rowIdx = 0;
    while (std::getline(pIn, ln)) {
      if (ln.empty()) continue;
      ++rowIdx;
      std::istringstream iss(ln);
      std::string target;
      iss >> target;
      std::vector<std::string> origRoots;
      std::string r;
      while (iss >> r) origRoots.push_back(r);
      std::vector<std::string> greedyRoots;
      if (greedyDCollapse(target, greedyRoots)) {
        // greedyRoots^5 == target in D, while origRoots^5 == target in F_2 =>
        // W = greedyRoots^5 * inv(origRoots)^5 == 1 in D! Lift W to an exact literal F_2 identity!
        std::vector<std::string> diff = greedyRoots;
        for (auto it = origRoots.rbegin(); it != origRoots.rend(); ++it) diff.push_back(invStr(*it));
        std::string W;
        for (const auto &rw : diff) W += repeatStr(rw, 5);
        if (!freeRed(W).empty() || diff != std::vector<std::string>{}) {
          auto extra = liftDIdentityToF2PureRoots(W);
          diff.insert(diff.end(), extra.begin(), extra.end());
          // Check it is non-tautological (does not trivially cancel root-by-root)
          auto v = rootsToVec781(diff);
          bool nonZeroVec = false;
          for (uint8_t x : v) if (x) { nonZeroVec = true; break; }
          if (nonZeroVec) {
            maxRootsTested = std::max(maxRootsTested, int(diff.size()));
            assert(V714.contains(v));
            ++testedIdentities;
            ++recollapsedDiffs;
          }
        }
      }
    }
    assert(rowIdx == 192 && recollapsedDiffs == 41 && testedIdentities == 63);
  }
  std::cout << "  [1C] Verified " << testedIdentities
            << " literal F_2 fifth-power identities (including 20 lifted Star/Twists rows and "
            << recollapsedDiffs << " distinct Products.txt certificate pairs, up to "
            << maxRootsTested << " roots): 100% lie in V_714 (Z_0 = 0, Phi_2 = (0, 0))\n";

  // [1D] Exact 13-dimensional End(F_2)-submodule lattice of Q_13 = V_up / V_714!
  // Verify first that the IA kernel on L_3(F_5) (order 5^6) is nonabelian of class 2:
  // with z = [b, a] = (0,0,1,0,0), shears a -> a + z and b -> b + z in opposite orders differ on a by [z, a].
  {
    auto evalLieEndo = [&](const Bch5 &f, const Bch5 &gg, const Bch5 &pt) -> Bch5 {
      Bch5 G = bchComm(gg, f);
      Bch5 D = bchComm(G, f);
      Bch5 E = bchComm(G, gg);
      int x = pt[0], y = pt[1], z = pt[2], u = pt[3], v = pt[4];
      int t0 = mod5(z + 3 * x * y);
      int d0 = mod5(u - 3 * t0 * (1 - x) - 3 * x * x * y);
      int e0 = mod5(v - 3 * t0 * (1 - y) + 3 * x * y * y);
      Bch5 img = bchPow(f, x);
      img = bchMul(img, bchPow(gg, y));
      img = bchMul(img, bchPow(G, t0));
      img = bchMul(img, bchPow(D, d0));
      img = bchMul(img, bchPow(E, e0));
      return img;
    };
    Bch5 genA = {1, 0, 0, 0, 0}, genB = {0, 1, 0, 0, 0}, zBA = {0, 0, 1, 0, 0};
    Bch5 fA = bchMul(genA, zBA), gB = bchMul(genB, zBA);
    Bch5 abOnA = evalLieEndo(fA, genB, evalLieEndo(genA, gB, genA)); // alpha_a(alpha_b(a))
    Bch5 baOnA = evalLieEndo(genA, gB, evalLieEndo(fA, genB, genA)); // alpha_b(alpha_a(a))
    assert(abOnA != baOnA);
    assert(bchMul(bchPow(abOnA, 4), baOnA) == bchComm(zBA, genA));
  }

  F5Space<781> comb = V714;
  std::vector<std::array<uint8_t, 781>> q13Lift;
  std::vector<int> q13PivCols;
  for (const auto &r0 : Vup.basis) {
    auto r = comb.reduce(r0);
    for (int j = 0; j < 781; ++j) {
      if (r[j]) {
        int inv = kInv5[r[j]];
        for (int k = j; k < 781; ++k) r[k] = uint8_t((r[k] * inv) % 5);
        comb.piv[j] = r;
        comb.has[j] = true;
        q13Lift.push_back(r);
        q13PivCols.push_back(j);
        break;
      }
    }
  }
  assert(q13Lift.size() == 13);

  auto projQ13 = [&](std::array<uint8_t, 781> r) {
    assert(Vup.contains(r));
    std::array<uint8_t, 13> out{};
    for (int j = 0; j < 781; ++j) {
      if (r[j]) {
        for (size_t qi = 0; qi < 13; ++qi) {
          if (q13PivCols[qi] == j) out[qi] = r[j];
        }
        assert(comb.has[j]);
        int v = 5 - r[j];
        for (int k = j; k < 781; ++k) r[k] = uint8_t((r[k] + v * comb.piv[j][k]) % 5);
      }
    }
    return out;
  };

  // Build all 132 endomorphism matrices on Q_13: 7 rules7 (6 Aut(L_3) + (1, b)) + all 125 canonical rank-1 maps rho_m!
  std::vector<Rule781> rulesAll = rules7;
  size_t commRuleIdx = 0;
  for (int c = 0; c < 5; ++c) {
    for (int d = 0; d < 5; ++d) {
      for (int e = 0; e < 5; ++e) {
        if (c == 1 && d == 0 && e == 0) commRuleIdx = rulesAll.size();
        rulesAll.push_back(makeRule({1, 0, 0, 0, 0}, {0, 0, c, d, e}));
      }
    }
  }
  assert(rulesAll.size() == 132 && commRuleIdx >= 7);

  using Mat13 = std::array<std::array<uint8_t, 13>, 13>;
  std::vector<Mat13> matsAll(rulesAll.size());
  F5Space<169> matSpan;
  std::vector<Mat13> matsBasis;
  for (size_t ri = 0; ri < rulesAll.size(); ++ri) {
    std::array<uint8_t, 169> flat{};
    for (size_t b = 0; b < 13; ++b) {
      matsAll[ri][b] = projQ13(applyRule781(q13Lift[b], rulesAll[ri]));
      for (size_t c = 0; c < 13; ++c) flat[b * 13 + c] = matsAll[ri][b][c];
    }
    if (matSpan.insert(flat)) matsBasis.push_back(matsAll[ri]);
  }
  auto app13 = [](const std::array<uint8_t, 13> &v, const Mat13 &M) {
    std::array<uint8_t, 13> out{};
    for (size_t i = 0; i < 13; ++i) {
      if (v[i]) {
        for (size_t j = 0; j < 13; ++j) out[j] = uint8_t((out[j] + v[i] * M[i][j]) % 5);
      }
    }
    return out;
  };
  // Since every matrix in matsAll is an F_5-linear combination of matsBasis <= matsAll, closing under
  // matsBasis produces the exact same End(F_2)-submodules as closing under all 132 matrices in matsAll!
  auto closeEnd13 = [&](const std::vector<std::array<uint8_t, 13>> &seeds) {
    F5Space<13> sp;
    for (const auto &s : seeds) sp.insert(s);
    for (size_t qi = 0; qi < sp.basis.size(); ++qi) {
      auto cur = sp.basis[qi];
      for (const auto &M : matsBasis) sp.insert(app13(cur, M));
    }
    return sp;
  };
  auto assertClosedAll132 = [&](const F5Space<13> &sp) {
    for (const auto &v : sp.basis) {
      for (const auto &M : matsAll) assert(sp.contains(app13(v, M)));
    }
  };

  // Tag matrix on Q_13: (Z_0, c_0, c_1, c_2, c_3, c_4, c_5) -> 7 tags, plus 13 coords = 20 cols.
  F5Space<20> tagEq;
  F5Space<14> z0Eq;
  for (size_t b = 0; b < 13; ++b) {
    int z0 = 0;
    for (int i = 6; i <= 30; ++i) z0 = (z0 + q13Lift[b][i]) % 5;
    std::array<uint8_t, 20> tr{};
    tr[0] = uint8_t(z0);
    for (int c = 0; c < 6; ++c) tr[1 + c] = q13Lift[b][c];
    tr[7 + b] = 1;
    tagEq.insert(tr);

    std::array<uint8_t, 14> zr{};
    zr[0] = uint8_t(z0);
    zr[1 + b] = 1;
    z0Eq.insert(zr);
  }
  int tagRk = 0;
  for (int j = 0; j < 7; ++j) if (tagEq.has[j]) ++tagRk;
  assert(tagRk == 7 && z0Eq.has[0]);

  std::vector<std::array<uint8_t, 13>> M12Seeds, N6Seeds;
  for (size_t j = 1; j < 14; ++j) {
    if (z0Eq.has[j]) {
      std::array<uint8_t, 13> v{};
      for (size_t b = 0; b < 13; ++b) v[b] = z0Eq.piv[j][1 + b];
      M12Seeds.push_back(v);
    }
  }
  for (size_t j = 7; j < 20; ++j) {
    if (tagEq.has[j]) {
      std::array<uint8_t, 13> v{};
      for (size_t b = 0; b < 13; ++b) v[b] = tagEq.piv[j][7 + b];
      N6Seeds.push_back(v);
    }
  }
  auto M12 = closeEnd13(M12Seeds);
  auto N6 = closeEnd13(N6Seeds);
  assert(M12.basis.size() == 12 && N6.basis.size() == 6);

  // 3-drop IA-automorphism difference filtration on Q_13: 13 -> 6 (N_6) -> 4 (S_4) -> 0.
  std::vector<std::array<uint8_t, 13>> q13All(13);
  for (size_t i = 0; i < 13; ++i) q13All[i][i] = 1;
  auto iaDiffStep = [&](const std::vector<std::array<uint8_t, 13>> &cur) {
    std::vector<std::array<uint8_t, 13>> diffs;
    for (const auto &v : cur) {
      for (size_t mi : {size_t(3), size_t(4), size_t(5)}) {
        auto w = app13(v, matsAll[mi]);
        std::array<uint8_t, 13> d{};
        for (size_t k = 0; k < 13; ++k) d[k] = uint8_t((w[k] + 5 - v[k]) % 5);
        diffs.push_back(d);
      }
    }
    return closeEnd13(diffs);
  };
  auto ia1 = iaDiffStep(q13All);
  auto S4 = iaDiffStep(ia1.basis);
  auto ia3 = iaDiffStep(S4.basis);
  assert(ia1.basis.size() == 6 && S4.basis.size() == 4 && ia3.basis.empty());
  for (const auto &v : ia1.basis) assert(N6.contains(v));

  // Exhaust all 624 nonzero vectors of S_4 to classify every cyclic End(F_2)-submodule inside S_4.
  std::map<size_t, int> s4SubCounts;
  F5Space<13> S1, S3;
  bool foundS1 = false, foundS3 = false;
  for (int mask = 1; mask < 625; ++mask) {
    int mm = mask;
    std::array<uint8_t, 13> v{};
    for (int b = 0; b < 4; ++b) {
      int c = mm % 5;
      mm /= 5;
      if (c) for (size_t k = 0; k < 13; ++k) v[k] = uint8_t((v[k] + c * S4.basis[b][k]) % 5);
    }
    auto cl = closeEnd13({v});
    s4SubCounts[cl.basis.size()]++;
    if (cl.basis.size() == 1) {
      if (!foundS1) { S1 = cl; foundS1 = true; }
      else { for (const auto &u : cl.basis) assert(S1.contains(u)); }
    } else if (cl.basis.size() == 3) {
      if (!foundS3) { S3 = cl; foundS3 = true; }
      else { for (const auto &u : cl.basis) assert(S3.contains(u)); }
    }
  }
  assert(foundS1 && S1.basis.size() == 1 && foundS3 && S3.basis.size() == 3);
  assert(s4SubCounts[1] == 4 && s4SubCounts[3] == 124 && s4SubCounts[4] == 496);
  {
    F5Space<13> sum13 = S3;
    for (const auto &u : S1.basis) sum13.insert(u);
    assert(sum13.basis.size() == 4);
  }

  // Verify GL_2(F_5) action on S_4 / S_3 is det^2 and all 126 singular generators (rules 6..131) act as 0 on S_4!
  std::array<uint8_t, 13> s4Top{};
  for (const auto &v : S4.basis) if (!S3.contains(v)) { s4Top = v; break; }
  auto checkTopEigen = [&](size_t ruleIdx, int eig) {
    auto w = app13(s4Top, matsAll[ruleIdx]);
    std::array<uint8_t, 13> diff{};
    for (size_t k = 0; k < 13; ++k) diff[k] = uint8_t((w[k] + 5 - (eig * s4Top[k]) % 5) % 5);
    assert(S3.contains(diff));
  };
  checkTopEigen(0, 1);
  checkTopEigen(1, 4);
  checkTopEigen(2, 1);
  checkTopEigen(3, 1);
  checkTopEigen(4, 1);
  checkTopEigen(5, 1);
  for (size_t ri = 6; ri < rulesAll.size(); ++ri) {
    for (const auto &sv : S4.basis) {
      auto img = app13(sv, matsAll[ri]);
      for (uint8_t x : img) assert(x == 0);
    }
  }

  // Build U = End(Im(sigma_comm)) (closed under all 132 endomorphism rules) and verify all 126 singular
  // images land inside U (dim 6), disjoint from N_6 and S_4!
  std::vector<std::array<uint8_t, 13>> imCommSeeds(matsAll[commRuleIdx].begin(), matsAll[commRuleIdx].end());
  auto U6 = closeEnd13(imCommSeeds);
  assert(U6.basis.size() == 6);
  for (size_t ri = 6; ri < rulesAll.size(); ++ri) {
    for (size_t b = 0; b < 13; ++b) assert(U6.contains(matsAll[ri][b]));
  }
  std::vector<std::array<uint8_t, 13>> m10Seeds = U6.basis;
  m10Seeds.insert(m10Seeds.end(), S4.basis.begin(), S4.basis.end());
  auto M10 = closeEnd13(m10Seeds);
  assert(M10.basis.size() == 10);
  {
    F5Space<13> sumUN6 = U6;
    for (const auto &v : N6.basis) sumUN6.insert(v);
    assert(sumUN6.basis.size() == 12); // dim(U6) + dim(N6) = 6 + 6 = 12 => U6 cap N6 = {0}!
  }
  F5Space<13> sumM10N6 = M10;
  for (const auto &v : N6.basis) sumM10N6.insert(v);
  assert(sumM10N6.basis.size() == 12);
  for (const auto &v : M10.basis) assert(M12.contains(v));

  // Exhaust all 5^6 - 1 = 15,624 nonzero vectors of N_6 and all 15,624 nonzero vectors of U_6 separately!
  auto sweep6D = [&](const F5Space<13> &sp6, std::map<size_t, int> &dimHist, std::vector<F5Space<13>> &minSubs) {
    assert(sp6.basis.size() == 6);
    for (int mask = 1; mask < 15625; ++mask) {
      int mm = mask;
      std::array<uint8_t, 13> v{};
      for (int b = 0; b < 6; ++b) {
        int c = mm % 5;
        mm /= 5;
        if (c) for (size_t k = 0; k < 13; ++k) v[k] = uint8_t((v[k] + c * sp6.basis[b][k]) % 5);
      }
      auto cl = closeEnd13({v});
      dimHist[cl.basis.size()]++;
      // Check if cl is already equal to or contains a recorded minimal candidate
      bool known = false;
      for (const auto &ms : minSubs) {
        if (ms.basis.size() == cl.basis.size() && ms.contains(v)) { known = true; break; }
      }
      if (!known && cl.basis.size() <= 4) minSubs.push_back(cl);
    }
  };
  std::map<size_t, int> n6SubCounts, u6SubCounts;
  std::vector<F5Space<13>> n6Small, u6Small;
  sweep6D(N6, n6SubCounts, n6Small);
  sweep6D(U6, u6SubCounts, u6Small);
  assert(n6SubCounts[1] == 4 && n6SubCounts[3] == 124 && n6SubCounts[4] == 496 && n6SubCounts[6] == 15000);
  assert(u6SubCounts[4] == 624 && u6SubCounts[6] == 15000 && u6Small.size() == 1);
  const auto &U4 = u6Small[0];
  assert(U4.basis.size() == 4);
  for (const auto &ms : n6Small) {
    if (ms.basis.size() <= 3) {
      for (const auto &u : ms.basis) assert(S4.contains(u));
    }
  }
  // Check ker(all 126 singular maps) cap Q_13^{IA}: any minimal nonzero submodule W of Q_13 either has
  // rho(W) != 0 for some singular rho (so 0 != rho(W) <= W cap U_6 => W <= U_6 => W = U_4), or has
  // (g - 1)W != 0 for some IA automorphism g (so 0 != (g - 1)W <= W cap N_6 => W <= N_6 => W in {S_1, S_3}),
  // or lies inside ker(all singular) cap Q_13^{IA}!
  F5Space<13> dualKer;
  for (size_t ri = 6; ri < rulesAll.size(); ++ri) {
    for (size_t c = 0; c < 13; ++c) {
      std::array<uint8_t, 13> eq{};
      for (size_t r = 0; r < 13; ++r) eq[r] = matsAll[ri][r][c];
      dualKer.insert(eq);
    }
  }
  for (size_t mi : {size_t(3), size_t(4), size_t(5)}) {
    for (size_t c = 0; c < 13; ++c) {
      std::array<uint8_t, 13> eq{};
      for (size_t r = 0; r < 13; ++r) eq[r] = uint8_t((matsAll[mi][r][c] + (r == c ? 4 : 0)) % 5);
      dualKer.insert(eq);
    }
  }
  // Close dualKer under Aut(L_3) transpose so dualKer^perp is the exact largest End(F_2)-submodule
  // annihilated by all singular endomorphisms and fixed pointwise by all IA automorphisms!
  for (size_t qi = 0; qi < dualKer.basis.size(); ++qi) {
    auto curEq = dualKer.basis[qi];
    for (size_t ai = 0; ai < 6; ++ai) {
      std::array<uint8_t, 13> nxtEq{};
      for (size_t i = 0; i < 13; ++i) {
        int s = 0;
        for (size_t j = 0; j < 13; ++j) s += matsAll[ai][i][j] * curEq[j];
        nxtEq[i] = uint8_t(s % 5);
      }
      dualKer.insert(nxtEq);
    }
  }
  int maxKerDim = 13 - int(dualKer.basis.size());
  // Verify M_10 = U_6 (+) S_4 (dim 10) lies inside dualKer^perp, proving dualKer^perp == M_10!
  for (const auto &v : M10.basis) {
    for (const auto &eq : dualKer.basis) {
      int dot = 0;
      for (size_t i = 0; i < 13; ++i) dot += v[i] * eq[i];
      assert(dot % 5 == 0);
    }
  }
  assert(maxKerDim == 10);
  // Every minimal nonzero End(F_2)-submodule W of Q_13 satisfies all singular maps == 0 and IA == id
  // (otherwise 0 != rho(W) <= W cap U_6 or 0 != (g-1)W <= W cap N_6 yields W <= M_10 via U_4 or S_4),
  // hence W <= dualKer^perp = M_10 = U_6 (+) S_4, where soc(U_6) = U_4 (dim 4) and soc(S_4) = S_3 (+) S_1
  // (dims 3, 1) have pairwise distinct dimensions (4, 3, 1) => soc(Q_13) = U_4 (+) S_3 (+) S_1 (dim 8)!
  assertClosedAll132(M12);
  assertClosedAll132(N6);
  assertClosedAll132(S4);
  assertClosedAll132(S1);
  assertClosedAll132(S3);
  assertClosedAll132(U6);
  assertClosedAll132(U4);
  assertClosedAll132(M10);

  std::cout << "  [1D] Verified exact Q_13 = V_up / V_714 End(F_2)-lattice across all 132 rules (matrix span dim = " << matsBasis.size() << "):\n"
            << "       3-drop IA filtration = [13 -> 6 (N_6) -> 4 (S_4) -> 0] (nonabelian 5^6 IA kernel),\n"
            << "       M_12 = ker(Z_0) = U_6 (+) N_6 (6 + 6 = 12), M_10 = U_6 (+) S_4 (6 + 4 = 10),\n"
            << "       N_6 15,624-vec cyclic dims: d1=4 d3=124 d4=496 d6=15000 (soc(N_6) = S_4 = S_1 (+) S_3, N_6/S_4 simple 2D),\n"
            << "       U_6 15,624-vec cyclic dims: d4=624 d6=15000 (soc(U_6) = U_4 simple 4D, U_6/U_4 simple 2D),\n"
            << "       global soc(Q_13) = U_4 (+) S_1 (+) S_3 (dim 8 = 4 + 1 + 3)\n";
}

// ============================================================================
// PART 2 & PART 3: Symbolic HWW Central31 Collector, 37/39 ker(Z_0 |_W),
//                  22-Root omega Decomposition, & Universal H_univ = 1,781,749
// ============================================================================

constexpr int kHwwN = 34;
constexpr int kHwwM = kHwwN * (kHwwN + 1) / 2; // 595
inline int pairIdx(int j, int i) {
  assert(0 < i && i <= j && j <= kHwwN);
  return j * (j - 1) / 2 + i - 1;
}

using HWord = std::vector<int>;
using HV = std::array<int, kHwwN + 1>;
using HRow = std::array<int, kHwwM>;

HWord lettersToHWord(const std::string &s) {
  HWord w;
  w.reserve(s.size());
  for (char c : s) {
    int i = (c == 'x' || c == 'a') ? 1 : (c == 'X' || c == 'A') ? -1 : (c == 'y' || c == 'b') ? 2 : (c == 'Y' || c == 'B') ? -2 : 0;
    assert(i != 0);
    w.push_back(i);
  }
  return w;
}

HWord invHWord(HWord w) {
  std::reverse(w.begin(), w.end());
  for (int &x : w) x = -x;
  return w;
}

HWord concatHWord(HWord w, const HWord &v) {
  w.insert(w.end(), v.begin(), v.end());
  return w;
}

HWord powHWord(const HWord &w, int t) {
  if (t < 0) return powHWord(invHWord(w), -t);
  HWord v;
  v.reserve(w.size() * size_t(t));
  for (int j = 0; j < t; ++j) v.insert(v.end(), w.begin(), w.end());
  return v;
}

struct CentralCollector {
  struct Col {
    HV e{};
    HRow r{};
    void push(int i) {
      if (i < 0) {
        for (int l = 0; l < 4; ++l) push(-i);
        r[pairIdx(-i, -i)]--;
        return;
      }
      bool c = (e[i] == 4);
      int p = kHwwN + 1;
      for (int j = i + 1; j <= kHwwN; ++j) {
        if (e[j]) {
          r[pairIdx(j, i)] += e[j];
          if (!rel[j][i].empty()) p = std::min(p, j);
        }
      }
      e[i] = (e[i] + 1) % 5;
      if (c) r[pairIdx(i, i)]++;
      if (p > kHwwN) return;
      HV a = e;
      for (int j = p; j <= kHwwN; ++j) e[j] = 0;
      for (int j = p; j <= kHwwN; ++j) {
        for (int k = 0; k < a[j]; ++k) {
          push(j);
          for (int z : rel[j][i]) push(z);
        }
      }
    }
    Col() = default;
    explicit Col(const HWord &w, int j = 0, int i = 0) {
      if (i) r[pairIdx(j, i)]++;
      for (int k : w) push(k);
    }
  };

  std::array<HRow, kHwwM> basis{};
  int rank0 = 0;
  int checked = 0;
  int mInv[31][31]{};

  bool addRow(HRow a) {
    for (int j = 0; j < kHwwM; ++j) a[j] = mod5(a[j]);
    for (int j = 0; j < kHwwM; ++j) {
      if (a[j]) {
        int s = a[j];
        HRow &b = basis[j];
        if (!b[j]) {
          for (int k = j; k < kHwwM; ++k) b[k] = (a[k] * kInv5[s]) % 5;
          ++rank0;
          return true;
        }
        for (int k = j; k < kHwwM; ++k) a[k] = (a[k] + (5 - s) * b[k]) % 5;
      }
    }
    return false;
  }

  void eqCol(const Col &u, const Col &v) {
    assert(u.e == v.e);
    HRow d{};
    for (int j = 0; j < kHwwM; ++j) d[j] = u.r[j] - v.r[j];
    addRow(d);
    ++checked;
  }

  using Vec31 = std::array<uint8_t, 31>;

  Vec31 raw31(const HWord &w) const {
    Col v(w);
    assert(v.e == HV{});
    HRow a = v.r;
    for (int k = 0; k < kHwwM; ++k) a[k] = mod5(a[k]);
    Vec31 out{};
    int ptr = 0;
    for (int k = 0; k < kHwwM; ++k) {
      if (!basis[k][k]) {
        out[ptr++] = uint8_t(a[k]);
        continue;
      }
      int s = a[k];
      if (s) {
        for (int j = k; j < kHwwM; ++j) a[j] = (a[j] + (5 - s) * basis[k][j]) % 5;
      }
    }
    assert(ptr == 31);
    return out;
  }

  Vec31 graded31(const HWord &w) const {
    auto r = raw31(w);
    Vec31 g{};
    for (int j = 0; j < 31; ++j) {
      int s = 0;
      for (int i = 0; i < 31; ++i) s += r[i] * mInv[i][j];
      g[j] = uint8_t(s % 5);
    }
    return g;
  }

  Vec31 fifthGraded(const HWord &u) const {
    return graded31(powHWord(u, 5));
  }

  void init(const std::string &repoRoot) {
    bool seen[kHwwN + 1]{};
    int def = 0;
    for (int i = 1; i <= kHwwN; ++i) {
      for (int j = i + 1; j <= kHwwN; ++j) {
        if (rel[j][i].size() == 1) {
          int g = rel[j][i][0];
          if (g > 34 || seen[g]) continue;
          seen[g] = true;
          HRow r{};
          r[pairIdx(j, i)] = 1;
          addRow(r);
          ++def;
        }
      }
    }
    assert(def == 32);
    for (int i = 1; i <= kHwwN; ++i) {
      eqCol(Col(HWord{i}, i, i), Col(HWord{i}, i, i));
      for (int j = i + 1; j <= kHwwN; ++j) {
        HWord ji = {i, j};
        ji.insert(ji.end(), rel[j][i].begin(), rel[j][i].end());
        eqCol(Col(HWord{j}, i, i), Col(concatHWord(ji, HWord(4, i)), j, i));
        eqCol(Col(HWord{i}, j, j), Col(concatHWord(HWord(4, j), ji), j, i));
        for (int k = j + 1; k <= kHwwN; ++k) {
          HWord jk = {j, k};
          jk.insert(jk.end(), rel[k][j].begin(), rel[k][j].end());
          jk.push_back(i);
          eqCol(Col(jk, k, j), Col(concatHWord(HWord{k}, ji), j, i));
        }
      }
    }
    assert(checked == 7140 && rank0 == 562);
    assert(addRow(Col(HWord(5, 1)).r) && addRow(Col(HWord(5, 2)).r));
    assert(kHwwM - rank0 == 31);

    // Read the 31 graded basis roots from Star/Law/Basis.check.
    std::ifstream bIn(repoRoot + "/research/burnside-rank/Star/Law/Basis.check");
    assert(bIn.good());
    std::vector<std::string> b31;
    std::string ln;
    while (std::getline(bIn, ln)) {
      std::istringstream iss(ln);
      std::string tag, w;
      int idxNum = 0;
      if ((iss >> tag >> idxNum >> w) && tag == "basis" && idxNum > 564) {
        b31.push_back(w);
      }
    }
    assert(b31.size() == 31);

    int aug[31][62]{};
    for (int r = 0; r < 31; ++r) {
      auto rv = raw31(powHWord(lettersToHWord(b31[r]), 5));
      for (int c = 0; c < 31; ++c) aug[r][c] = rv[c];
      aug[r][31 + r] = 1;
    }
    for (int col = 0; col < 31; ++col) {
      int piv = -1;
      for (int r = col; r < 31; ++r) if (aug[r][col]) { piv = r; break; }
      assert(piv >= 0);
      for (int c = 0; c < 62; ++c) std::swap(aug[col][c], aug[piv][c]);
      int sc = kInv5[aug[col][col]];
      for (int c = col; c < 62; ++c) aug[col][c] = (aug[col][c] * sc) % 5;
      for (int r = 0; r < 31; ++r) {
        if (r != col && aug[r][col]) {
          int f = aug[r][col];
          for (int c = col; c < 62; ++c) aug[r][c] = (aug[r][c] + 5 - (f * aug[col][c]) % 5) % 5;
        }
      }
    }
    for (int r = 0; r < 31; ++r) {
      for (int c = 0; c < 31; ++c) mInv[r][c] = aug[r][31 + c];
    }
  }
};

std::string codeToWord(const std::string &code) {
  std::string w;
  for (size_t h = 0; h < code.size(); ++h) {
    int a = code[h] - '0';
    assert(1 <= a && a <= 4);
    char ch = "abAB"[(h % 2) + (a > 2 ? 2 : 0)];
    w += std::string(size_t(std::min(a, 5 - a)), ch);
  }
  return w;
}

std::string wordToDigits(const std::string &w) {
  std::string d;
  size_t i = 0;
  while (i < w.size()) {
    bool isY = (w[i] == 'b' || w[i] == 'B' || w[i] == 'y' || w[i] == 'Y');
    int s = 0;
    while (i < w.size() && ((w[i] == 'b' || w[i] == 'B' || w[i] == 'y' || w[i] == 'Y') == isY)) {
      bool low = (w[i] >= 'a' && w[i] <= 'z');
      s += low ? 1 : -1;
      ++i;
    }
    s = mod5(s);
    assert(s != 0);
    d.push_back(char('0' + s));
  }
  return d;
}

std::pair<std::string, int> signedCode(const std::string &w) {
  auto rot = [](const std::string &s, size_t k) { return s.substr(k) + s.substr(0, k); };
  std::string t(w.rbegin(), w.rend());
  for (char &c : t) c = char('0' + (5 - (c - '0')));
  std::string p = w;
  for (size_t i = 0; i < w.size(); i += 2) p = std::min(p, rot(w, i));
  std::string q = rot(t, 1);
  for (size_t i = 1; i < t.size(); i += 2) q = std::min(q, rot(t, i));
  assert(p != q);
  return (p < q) ? std::make_pair(p, 1) : std::make_pair(q, 4); // 4 == -1 mod 5
}

// Normalize phi(abAB) = phi(1144) = +1 (since evalBchWord("BAba")[2] = +1, evalBchWord("abAB")[2] = 4 = -1 mod 5).
int phiZ0OfCode(const std::string &code) {
  auto b = evalBchWord(codeToWord(code));
  return (b[0] == 0 && b[1] == 0) ? mod5(-b[2]) : 0;
}

void runPart2(const std::string &repoRoot, const CentralCollector &cc) {
  std::cout << "=== Part 2: 37 / 39 ker(Z_0 |_W) Short-Defect Hyperplane & 22-Root omega Decomposition ===\n";

  // Read the 31 Basis.check words and extract the 29 listed short classes of syllable length <= 4.
  std::ifstream bIn(repoRoot + "/research/burnside-rank/Star/Law/Basis.check");
  std::vector<std::string> b31;
  std::string ln;
  while (std::getline(bIn, ln)) {
    std::istringstream iss(ln);
    std::string tag, w;
    int idxNum = 0;
    if ((iss >> tag >> idxNum >> w) && tag == "basis" && idxNum > 564) b31.push_back(w);
  }
  assert(b31.size() == 31);

  std::set<std::string> filledSet;
  for (const auto &z : b31) {
    std::string u = wordToDigits(z);
    if (u.size() <= 4) filledSet.insert(signedCode(u).first);
  }
  assert(filledSet.size() == 29);

  std::vector<std::string> words68, filled29, missing39;
  for (int d : {2, 4}) {
    int tot = 1 << (2 * d);
    for (int g = 0; g < tot; ++g) {
      std::string code;
      for (int h = 0; h < d; ++h) code.push_back(char('1' + ((g >> (2 * h)) & 3)));
      if (d == 4 && code.substr(0, 2) == code.substr(2, 2)) continue;
      if (signedCode(code).first == code) {
        words68.push_back(code);
        if (filledSet.count(code)) filled29.push_back(code);
        else missing39.push_back(code);
      }
    }
  }
  std::sort(words68.begin(), words68.end());
  std::sort(filled29.begin(), filled29.end());
  std::sort(missing39.begin(), missing39.end());
  assert(words68.size() == 68 && filled29.size() == 29 && missing39.size() == 39);

  // Check nonzero-phi short classes among the 68.
  std::vector<std::pair<std::string, int>> nzPhi;
  for (const auto &c : words68) {
    int phi = phiZ0OfCode(c);
    if (phi != 0) nzPhi.push_back({c, phi});
  }
  assert(nzPhi.size() == 4);
  assert(nzPhi[0].first == "1144" && nzPhi[1].first == "1243" &&
         nzPhi[2].first == "2134" && nzPhi[3].first == "2233");

  // Compute the 39 basis defects d_w in F_5^68 = ker(F_68 -> C_R) and evaluate Z_0(d_w)!
  std::map<std::string, CentralCollector::Vec31> row68;
  for (const auto &c : words68) row68[c] = cc.fifthGraded(lettersToHWord(codeToWord(c)));

  // Build RREF of filled29 in 31 + 68 = 99 cols.
  F5Space<99> eq29;
  for (const auto &w : filled29) {
    std::array<uint8_t, 99> r{};
    for (int j = 0; j < 31; ++j) r[j] = row68[w][j];
    size_t wi = size_t(std::find(words68.begin(), words68.end(), w) - words68.begin());
    r[31 + wi] = 1;
    eq29.insert(r);
  }
  assert(eq29.basis.size() == 29);

  int kerZ0Count = 0;
  std::map<std::string, std::array<uint8_t, 68>> defect68;
  std::map<std::string, int> nzDefects;
  for (const auto &w : missing39) {
    std::array<uint8_t, 99> a{};
    for (int j = 0; j < 31; ++j) a[j] = row68[w][j];
    size_t wi = size_t(std::find(words68.begin(), words68.end(), w) - words68.begin());
    a[31 + wi] = 1;
    a = eq29.reduce(a);
    for (int j = 0; j < 31; ++j) assert(a[j] == 0);
    std::array<uint8_t, 68> dw{};
    int z0 = 0;
    for (size_t j = 0; j < 68; ++j) {
      dw[j] = a[31 + j];
      if (dw[j]) z0 = (z0 + dw[j] * phiZ0OfCode(words68[j])) % 5;
    }
    defect68[w] = dw;
    if (z0 == 0) ++kerZ0Count;
    else nzDefects[w] = z0;
  }
  assert(kerZ0Count == 37 && nzDefects.size() == 2);
  assert(nzDefects["1243"] == 4 && nzDefects["2233"] == 3);

  // Verify G-action (32 power/exchange automorphisms of D) keeps E_+ + F_5[G] d_1223 (dim 35) inside 38D ker(Z_0 |_W)!
  auto transport68 = [&](int pa, int pb, int flip, const std::array<uint8_t, 68> &v) {
    std::array<uint8_t, 68> out{};
    for (size_t i = 0; i < 68; ++i) {
      if (!v[i]) continue;
      std::string z = words68[i];
      for (size_t k = 0; k < z.size(); ++k) {
        int mult = (k % 2 == 1) ? pb : pa;
        z[k] = char('0' + (((z[k] - '0') * mult) % 5));
      }
      if (flip) z = z.substr(1) + z.substr(0, 1);
      auto [u, sgn] = signedCode(z);
      size_t ui = size_t(std::find(words68.begin(), words68.end(), u) - words68.begin());
      out[ui] = uint8_t((out[ui] + v[i] * sgn) % 5);
    }
    return out;
  };

  F5Space<68> spanEplusA;
  auto addGOrbit = [&](const std::array<uint8_t, 68> &seed) {
    for (int pa = 1; pa <= 4; ++pa) {
      for (int pb = 1; pb <= 4; ++pb) {
        for (int f = 0; f <= 1; ++f) {
          auto img = transport68(pa, pb, f, seed);
          int z0 = 0;
          for (size_t j = 0; j < 68; ++j) if (img[j]) z0 = (z0 + img[j] * phiZ0OfCode(words68[j])) % 5;
          assert(z0 == 0);
          spanEplusA.insert(img);
        }
      }
    }
  };
  // Elementary relation e_1112 + e_1121, 2444 twist defect, and d_1223!
  {
    std::array<uint8_t, 68> elem{};
    elem[size_t(std::find(words68.begin(), words68.end(), "1112") - words68.begin())] = 1;
    elem[size_t(std::find(words68.begin(), words68.end(), "1121") - words68.begin())] = 1;
    addGOrbit(elem);
    assert(spanEplusA.basis.size() == 8);
    // Row 2444 from Star/Twists/Products.txt:
    std::ifstream twIn(repoRoot + "/research/burnside-rank/Star/Twists/Products.txt");
    std::string rline;
    bool got2444 = false;
    while (std::getline(twIn, rline)) {
      std::istringstream iss(rline);
      std::string lbl;
      int cnt = 0, cut = 0;
      iss >> lbl >> cnt >> cut;
      if (lbl != "2444") continue;
      std::array<uint8_t, 68> rel2444{};
      auto [tu, tsgn] = signedCode("2444");
      rel2444[size_t(std::find(words68.begin(), words68.end(), tu) - words68.begin())] = uint8_t(tsgn);
      std::string rw;
      while (iss >> rw) {
        std::string cr = dRed(xyToAb(rw));
        while (cr.size() >= 2 && hasBothBases(cr)) {
          char b0 = (cr.front() == 'a' || cr.front() == 'A') ? 'a' : 'b';
          char b1 = (cr.back() == 'a' || cr.back() == 'A') ? 'a' : 'b';
          if (b0 != b1) break;
          cr = dRed(cr.substr(1) + cr.substr(0, 1));
        }
        while (!cr.empty() && (cr.front() == 'b' || cr.front() == 'B')) {
          cr = cr.substr(1) + cr.substr(0, 1);
        }
        auto [ru, rsgn] = signedCode(wordToDigits(cr));
        size_t ri = size_t(std::find(words68.begin(), words68.end(), ru) - words68.begin());
        assert(ri < 68);
        rel2444[ri] = uint8_t((rel2444[ri] + 5 - rsgn) % 5);
      }
      addGOrbit(rel2444);
      got2444 = true;
      break;
    }
    assert(got2444 && spanEplusA.basis.size() == 16);
    addGOrbit(defect68["1223"]);
    assert(spanEplusA.basis.size() == 35);
  }
  // Also confirm that d_1223 + d_1243 has Z_0 = 0 + 4 = 4 != 0, so Z_0 |_W does NOT descend modulo
  // Orbit.md's 38D subspace E_+ + F_5[G](d_1223 + d_1243); ker(Z_0 |_W) is a distinct 38D G-hyperplane!
  {
    int zSum = 0;
    for (size_t j = 0; j < 68; ++j) {
      int c = (defect68["1223"][j] + defect68["1243"][j]) % 5;
      if (c) zSum = (zSum + c * phiZ0OfCode(words68[j])) % 5;
    }
    assert(zSum == 4);
  }
  std::cout << "  [2A] Verified 68 short classes (4 with phi != 0: 1144, 2134, 1243, 2233),\n"
            << "       37 / 39 basis defects in ker(Z_0 |_W) (only d_1243: Z_0=4 and d_2233: Z_0=3 nonzero),\n"
            << "       and dim(E_+ + F_5[G] d_1223) = 35 strictly inside 38D ker(Z_0 |_W)\n";

  // [2B] Explicit 22-root length-<=6 nonzero-vector fifth-power decomposition of (abAB)^5 and Lean's
  // omegaF2 = [b, a]^5 = (BAba)^5 (since ab * BAba * BA = baBA = (abAB)^-1, [(BAba)^5]_{C_R} = -[(abAB)^5]_{C_R}).
  assert(freeRed(std::string("ab") + "BAba" + "BA") == invStr("abAB"));
  const std::vector<std::pair<std::string, int>> decomp22 = {
      {"11", 4}, {"14", 2},
      {"12", 3}, {"21", 3}, {"24", 3},
      {"1114", 2}, {"22", 2}, {"23", 3},
      {"1112", 2}, {"1113", 3}, {"1124", 1}, {"1131", 1}, {"1134", 4},
      {"1142", 2}, {"1143", 4}, {"1241", 2}, {"1314", 3}, {"1421", 1},
      {"111144", 4}, {"1133", 3}, {"114144", 4}, {"1234", 3}
  };
  assert(decomp22.size() == 22);
  CentralCollector::Vec31 sumVec{}, negSumVec{};
  int maxLetterLen = 0;
  for (const auto &[code, coeff] : decomp22) {
    std::string w = codeToWord(code);
    maxLetterLen = std::max(maxLetterLen, int(w.size()));
    auto b = evalBchWord(w);
    assert(!(b[0] == 0 && b[1] == 0)); // Strictly nonzero abelianization mod 5!
    auto gv = cc.fifthGraded(lettersToHWord(w));
    int negCoeff = (5 - coeff) % 5;
    for (int q = 0; q < 31; ++q) {
      sumVec[q] = uint8_t((sumVec[q] + coeff * gv[q]) % 5);
      negSumVec[q] = uint8_t((negSumVec[q] + negCoeff * gv[q]) % 5);
    }
  }
  assert(maxLetterLen == 6);
  auto abABVec = cc.fifthGraded(lettersToHWord("abAB"));
  auto leanOmegaVec = cc.fifthGraded(lettersToHWord("BAba"));
  assert(sumVec == abABVec && negSumVec == leanOmegaVec);
  std::cout << "  [2B] Verified explicit 22-root length-<=6 nonzero-vector fifth-power decompositions of\n"
            << "       (abAB)^5 and Lean's omegaF2 = (BAba)^5 = -(abAB)^5 in C_R ~= F_5^31\n";
}

struct Key31 {
  uint64_t lo, hi;
  bool operator==(const Key31 &o) const { return lo == o.lo && hi == o.hi; }
};
struct Hash31 {
  size_t operator()(const Key31 &k) const {
    return size_t(k.lo * 0x9e3779b97f4a7c15ULL ^ (k.hi * 0xbf58476d1ce4e5b9ULL));
  }
};
Key31 pack31(const CentralCollector::Vec31 &v) {
  uint64_t lo = 0, hi = 0;
  for (int i = 0; i < 16; ++i) lo |= uint64_t(v[i]) << (3 * i);
  for (int i = 16; i < 31; ++i) hi |= uint64_t(v[i]) << (3 * (i - 16));
  return {lo, hi};
}
CentralCollector::Vec31 unpack31(const Key31 &k) {
  CentralCollector::Vec31 v{};
  for (int i = 0; i < 16; ++i) v[i] = uint8_t((k.lo >> (3 * i)) & 7);
  for (int i = 16; i < 31; ++i) v[i] = uint8_t((k.hi >> (3 * (i - 16))) & 7);
  return v;
}
uint32_t key10Heavy(const CentralCollector::Vec31 &v) {
  uint32_t h = 0;
  for (int i = 21; i < 31; ++i) h = h * 5 + v[i];
  return h;
}

void runPart3(const std::string &repoRoot, const CentralCollector &cc) {
  std::cout << "=== Part 3: Universal Central31 Fifth-Power Image |H_univ| = 1,781,749 & k_min^{E_R}(J_2) = 3 ===\n";

  // Verify graded slot cutoffs across all D-reduced cyclic root types of lengths 1..5.
  auto typesOfLen = [](int len) {
    std::set<std::string> ans;
    int tot = 1 << (2 * len);
    const char *alph = "abAB";
    for (int mask = 0; mask < tot; ++mask) {
      std::string w(size_t(len), ' ');
      int mm = mask;
      for (int k = 0; k < len; ++k) { w[k] = alph[mm & 3]; mm >>= 2; }
      bool bad = false;
      for (int k = 0; k < len; ++k) {
        char c0 = w[k], c1 = w[(k + 1) % len], c2 = w[(k + 2) % len];
        if (invChar(c0) == c1 || (len >= 3 && c0 == c1 && c1 == c2)) { bad = true; break; }
      }
      if (bad) continue;
      std::string wi = invStr(w), best = w;
      for (const std::string &cand : {w, wi}) {
        for (int k = 0; k < len; ++k) best = std::min(best, cand.substr(size_t(k)) + cand.substr(0, size_t(k)));
      }
      ans.insert(best);
    }
    return std::vector<std::string>(ans.begin(), ans.end());
  };

  for (int len = 1; len <= 5; ++len) {
    auto ts = typesOfLen(len);
    int cut = (len == 1 ? 0 : len == 2 ? 2 : len == 3 ? 6 : len == 4 ? 11 : 21);
    for (const auto &w : ts) {
      auto gv = cc.fifthGraded(lettersToHWord(w));
      for (int q = cut; q < 31; ++q) assert(gv[q] == 0);
    }
  }
  auto t4 = typesOfLen(4), t5 = typesOfLen(5);
  assert(t4.size() == 7 && t5.size() == 16);

  // [3A.1] Verify exact lower central series grading of HWW's 34 generators:
  // gr_1..gr_12(R) = (2, 1, 2, 3, 2, 4, 4, 4, 6, 3, 2, 1), gamma_13(R) = {1} => gamma_14(E_R) = {1}.
  // Note: g_33 is NOT central in R ([g_33, g_1] = g_34); rather, gamma_10(R) = <g_29..g_34> lies in the
  // kernel of t -> w^-5 (w t)^5 because [t, w, w, w, w] in gamma_{10+4}(E_R) = gamma_14(E_R) = {1}.
  {
    auto rMul = [](const HV &a, const HV &b) {
      CentralCollector::Col c;
      c.e = a;
      for (int k = 1; k <= kHwwN; ++k) for (int r = 0; r < b[k]; ++r) c.push(k);
      return c.e;
    };
    auto rInv = [&](HV a) {
      HV inv{};
      while (true) {
        int p = 0;
        for (int k = 1; k <= kHwwN; ++k) if (a[k]) { p = k; break; }
        if (!p) break;
        HV step{};
        step[p] = (5 - a[p]) % 5;
        inv = rMul(inv, step);
        a = rMul(a, step);
      }
      return inv;
    };
    auto rComm = [&](const HV &u, const HV &v) {
      return rMul(rMul(rInv(u), rInv(v)), rMul(u, v));
    };
    // Close each gamma_c(R) as a normal subgroup generated by [gamma_{c-1}, {g_1, g_2}].
    const std::array<int, 13> expStart = {0, 1, 3, 4, 6, 9, 11, 15, 19, 23, 29, 32, 34};
    std::vector<int> curGens(34);
    for (int i = 0; i < 34; ++i) curGens[size_t(i)] = i + 1;
    for (int c = 1; c <= 13; ++c) {
      // Close curGens under R-conjugation and subgroup ops via echelon pivots in {1..34}.
      std::array<HV, 35> piv{};
      std::array<bool, 35> has{};
      std::vector<HV> q;
      auto reduceSub = [&](HV x) {
        for (int k = 1; k <= kHwwN; ++k) {
          if (x[k] && has[size_t(k)]) {
            int need = (5 - x[k]) % 5;
            for (int r = 0; r < need; ++r) x = rMul(x, piv[size_t(k)]);
          }
        }
        return x;
      };
      auto addSub = [&](HV x) {
        x = reduceSub(x);
        int p = 0;
        for (int k = 1; k <= kHwwN; ++k) if (x[k]) { p = k; break; }
        if (!p) return;
        int inv = kInv5[x[p]];
        HV xp{};
        for (int r = 0; r < inv; ++r) xp = rMul(xp, x);
        assert(xp[p] == 1);
        piv[size_t(p)] = xp;
        has[size_t(p)] = true;
        q.push_back(xp);
      };
      for (int g : curGens) { HV v{}; v[g] = 1; addSub(v); }
      for (size_t qi = 0; qi < q.size(); ++qi) {
        HV u = q[qi];
        for (int g = 1; g <= 2; ++g) {
          HV vg{}; vg[g] = 1;
          addSub(rComm(u, vg));
        }
        for (size_t qj = 0; qj < qi; ++qj) addSub(rComm(u, q[qj]));
      }
      if (c <= 12) {
        for (int k = 1; k <= kHwwN; ++k) assert(has[size_t(k)] == (k >= expStart[size_t(c)]));
      } else {
        for (int k = 1; k <= kHwwN; ++k) assert(!has[size_t(k)]);
      }
      // Next class seeds: [pivots of gamma_c, {g_1, g_2}]
      std::vector<HV> nxtSeeds;
      for (int k = 1; k <= kHwwN; ++k) {
        if (!has[size_t(k)]) continue;
        for (int g = 1; g <= 2; ++g) {
          HV vg{}; vg[g] = 1;
          nxtSeeds.push_back(rComm(piv[size_t(k)], vg));
        }
      }
      curGens.clear();
      // Insert nxtSeeds directly in next iteration by storing first; simpler: check rel[k][1], rel[k][2]
      std::array<HV, 35> pivN{};
      std::array<bool, 35> hasN{};
      if (c <= 12) {
        for (const auto &s : nxtSeeds) {
          HV x = s;
          for (int k = 1; k <= kHwwN; ++k) {
            if (x[k] && hasN[size_t(k)]) {
              int need = (5 - x[k]) % 5;
              for (int r = 0; r < need; ++r) x = rMul(x, pivN[size_t(k)]);
            }
          }
          int p = 0;
          for (int k = 1; k <= kHwwN; ++k) if (x[k]) { p = k; break; }
          if (p) {
            int inv = kInv5[x[p]];
            HV xp{};
            for (int r = 0; r < inv; ++r) xp = rMul(xp, x);
            pivN[size_t(p)] = xp;
            hasN[size_t(p)] = true;
            curGens.push_back(p);
          }
        }
      }
    }
    assert(!rel[33][1].empty() && rel[33][1][0] == 34); // g_33 is NOT central in R!
  }

  // [3A.2] Fast Q_5 = R(2,5) / gamma_6(R(2,5)) (|Q_5| = 5^10 = 9,765,625) arithmetic & canonical
  // conjugacy-class partition: 600 * 15,625 + 500 * 625 + 78,125 = 9,765,625 = 5^10!
  using Q5 = std::array<uint8_t, 11>; // 1..10
  auto pushQ5 = [](auto &self, Q5 &e, int i) -> void {
    int p = 11;
    for (int j = i + 1; j <= 10; ++j) {
      if (e[size_t(j)]) {
        for (int z : rel[j][i]) if (z <= 10) { p = std::min(p, j); break; }
      }
    }
    e[size_t(i)] = uint8_t((e[size_t(i)] + 1) % 5);
    if (p > 10) return;
    Q5 a = e;
    for (int j = p; j <= 10; ++j) e[size_t(j)] = 0;
    for (int j = p; j <= 10; ++j) {
      for (int k = 0; k < a[size_t(j)]; ++k) {
        self(self, e, j);
        for (int z : rel[j][i]) if (z <= 10) self(self, e, z);
      }
    }
  };
  auto mulQ5 = [&](Q5 a, const Q5 &b) {
    for (int k = 1; k <= 10; ++k) for (int r = 0; r < b[size_t(k)]; ++r) pushQ5(pushQ5, a, k);
    return a;
  };
  auto invQ5 = [&](Q5 a) {
    Q5 inv{};
    while (true) {
      int p = 0;
      for (int k = 1; k <= 10; ++k) if (a[size_t(k)]) { p = k; break; }
      if (!p) break;
      Q5 step{};
      step[size_t(p)] = uint8_t((5 - a[size_t(p)]) % 5);
      inv = mulQ5(inv, step);
      a = mulQ5(a, step);
    }
    return inv;
  };
  auto conjQ5 = [&](const Q5 &x, const Q5 &h) {
    return mulQ5(mulQ5(h, x), invQ5(h));
  };
  // Compute exact lexicographically minimal Q_5-conjugate and |C_{Q_5}(x)| via the 4-layer decomposition
  // h = h_4 * h_3 * h_2 * h_1 * z (z in gamma_5(Q_5) <= Z(Q_5), |Z| >= 25).
  auto canonAndCentQ5 = [&](const Q5 &x) -> std::pair<Q5, int> {
    std::vector<Q5> c1;
    uint8_t best3 = 9;
    for (int a1 = 0; a1 < 5; ++a1) {
      for (int a2 = 0; a2 < 5; ++a2) {
        Q5 h1{}; h1[1] = uint8_t(a1); h1[2] = uint8_t(a2);
        Q5 y = conjQ5(x, h1);
        if (y[3] < best3) { best3 = y[3]; c1.clear(); c1.push_back(y); }
        else if (y[3] == best3) c1.push_back(y);
      }
    }
    std::vector<Q5> c2;
    std::pair<uint8_t, uint8_t> best45 = {9, 9};
    for (const auto &y1 : c1) {
      for (int a3 = 0; a3 < 5; ++a3) {
        Q5 h2{}; h2[3] = uint8_t(a3);
        Q5 y = conjQ5(y1, h2);
        std::pair<uint8_t, uint8_t> k45 = {y[4], y[5]};
        if (k45 < best45) { best45 = k45; c2.clear(); c2.push_back(y); }
        else if (k45 == best45) c2.push_back(y);
      }
    }
    std::vector<Q5> c3;
    std::array<uint8_t, 3> best678 = {9, 9, 9};
    for (const auto &y2 : c2) {
      for (int a4 = 0; a4 < 5; ++a4) {
        for (int a5 = 0; a5 < 5; ++a5) {
          Q5 h3{}; h3[4] = uint8_t(a4); h3[5] = uint8_t(a5);
          Q5 y = conjQ5(y2, h3);
          std::array<uint8_t, 3> k678 = {y[6], y[7], y[8]};
          if (k678 < best678) { best678 = k678; c3.clear(); c3.push_back(y); }
          else if (k678 == best678) c3.push_back(y);
        }
      }
    }
    bool inGamma2 = (x[1] == 0 && x[2] == 0);
    if (inGamma2) {
      // [gamma_4, gamma_2] <= gamma_6 = 1 in Q_5, so h_4 acts trivially on y3!
      Q5 bestY = c3.front();
      int cnt = 0;
      for (const auto &y3 : c3) {
        if (y3 < bestY) { bestY = y3; cnt = 1; }
        else if (y3 == bestY) ++cnt;
      }
      return {bestY, cnt * 125 * 25};
    }
    Q5 bestY = {};
    bool hasBest = false;
    int cnt = 0;
    for (const auto &y3 : c3) {
      for (int a6 = 0; a6 < 5; ++a6) {
        for (int a7 = 0; a7 < 5; ++a7) {
          for (int a8 = 0; a8 < 5; ++a8) {
            Q5 h4{}; h4[6] = uint8_t(a6); h4[7] = uint8_t(a7); h4[8] = uint8_t(a8);
            Q5 y = conjQ5(y3, h4);
            if (!hasBest || y < bestY) { bestY = y; hasBest = true; cnt = 1; }
            else if (y == bestY) ++cnt;
          }
        }
      }
    }
    return {bestY, cnt * 25};
  };

  auto commS = [](const std::string &u, const std::string &v) { return invStr(u) + invStr(v) + u + v; };
  std::string s1 = "a", s2 = "b", s3 = commS(s2, s1), s5 = commS(s3, s2), s8 = commS(s5, s2);
  auto substS = [](const std::string &w, const std::string &sa, const std::string &sb) {
    std::string sai = invStr(sa), sbi = invStr(sb), out;
    for (char c : w) out += (c == 'a' ? sa : c == 'b' ? sb : c == 'A' ? sai : sbi);
    return out;
  };
  auto normHWord = [](const std::string &w) {
    CentralCollector::Col c(lettersToHWord(w));
    HWord nw;
    for (int k = 1; k <= kHwwN; ++k) for (int r = 0; r < c.e[k]; ++r) nw.push_back(k);
    return nw;
  };
  auto hwordToQ5 = [](const HWord &w) {
    CentralCollector::Col c(w);
    Q5 q{};
    for (int k = 1; k <= 10; ++k) q[size_t(k)] = uint8_t(c.e[k]);
    return q;
  };
  const std::vector<std::pair<std::string, std::string>> slAut = {
      {"a", "b"}, {"ab", "b"}, {"abb", "b"}, {"abbb", "b"}, {"abbbb", "b"}, {"b", "A"}
  };

  std::unordered_set<Key31, Hash31> univSet;
  univSet.reserve(2100000);

  // Zero-vector cosets of Q_5:
  // (1) gamma_3(E_R)^5 = {1} identically (covering all 5^7 = 78,125 cosets of gamma_3(Q_5)).
  for (int g = 4; g <= 34; ++g) assert(cc.fifthGraded({g}) == CentralCollector::Vec31{});
  auto om = cc.fifthGraded({3});
  for (int l = 9; l <= 34; ++l) assert(cc.fifthGraded({3, l}) == om);
  // (2) gamma_2(Q_5) \ gamma_3(Q_5) (5^8 - 5^7 = 312,500 cosets): verify the 500 words g_3^z g_6^{c0} g_7^{c1} g_8^{c2}
  // (z in 1..4) form 500 pairwise distinct canonical Q_5-conjugacy classes of size 625 each (500 * 625 = 312,500),
  // and directly evaluate cc.fifthGraded(w) across all 625 words z in 0..4 (125 zeroes at z=0 + 500 distinct = 501)!
  std::set<Q5> zeroCanonQ5;
  int64_t zeroNonG3Cosets = 0;
  for (int z = 0; z < 5; ++z) {
    for (int c0 = 0; c0 < 5; ++c0) {
      for (int c1 = 0; c1 < 5; ++c1) {
        for (int c2 = 0; c2 < 5; ++c2) {
          HWord w(size_t(z), 3);
          w.insert(w.end(), size_t(c0), 6);
          w.insert(w.end(), size_t(c1), 7);
          w.insert(w.end(), size_t(c2), 8);
          auto actual = cc.fifthGraded(w);
          if (z == 0) assert(actual == CentralCollector::Vec31{});
          else {
            Q5 q{}; q[3] = uint8_t(z); q[6] = uint8_t(c0); q[7] = uint8_t(c1); q[8] = uint8_t(c2);
            auto [cq, centSz] = canonAndCentQ5(q);
            assert(cq == q && centSz == 15625); // class size = 5^10 / 15,625 = 625
            assert(zeroCanonQ5.insert(cq).second);
            zeroNonG3Cosets += 9765625 / centSz;
          }
          univSet.insert(pack31(actual));
        }
      }
    }
  }
  assert(zeroCanonQ5.size() == 500 && zeroNonG3Cosets == 312500);
  assert(univSet.size() == 501);

  // Nonzero-vector cosets of Q_5 (5^10 - 5^8 = 9,375,000 cosets):
  // Verify the 150 * 4 = 600 words x_{sl, i5, i8}^s form 600 pairwise distinct canonical Q_5-classes
  // of size 15,625 each (|C_{Q_5}(x)| = 625, 600 * 15,625 = 9,375,000), and verify gamma_6 homomorphism
  // linearity + gamma_10 kernel triviality ([t, w, w, w, w] in gamma_14(E_R) = {1}).
  struct WitnessSpec {
    int sl, i5, i8, s;
    std::vector<std::pair<int, int>> g6Terms; // (gen in 11..28, coeff in 1..4)
  };
  std::unordered_map<Key31, WitnessSpec, Hash31> sampleSpec;
  std::set<Q5> nzCanonQ5;
  int64_t nzCoveredCosets = 0;
  int maxFiberDim = 0;

  for (int sl = 0; sl < 6; ++sl) {
    for (int i5 = 0; i5 < 5; ++i5) {
      for (int i8 = 0; i8 < 5; ++i8) {
        std::string w0 = s1 + repeatStr(s5, i5) + repeatStr(s8, i8);
        HWord xs = normHWord(substS(w0, slAut[size_t(sl)].first, slAut[size_t(sl)].second));
        Q5 qxs = hwordToQ5(xs);
        Q5 qpow{};
        for (int s = 1; s <= 4; ++s) {
          qpow = mulQ5(qpow, qxs);
          auto [cq, centSz] = canonAndCentQ5(qpow);
          assert(centSz == 625); // class size = 5^10 / 625 = 15,625
          assert(nzCanonQ5.insert(cq).second);
          nzCoveredCosets += 9765625 / centSz;
        }

        auto bx = cc.fifthGraded(xs);
        for (int l = 29; l <= 34; ++l) {
          HWord xl = xs;
          xl.push_back(l);
          assert(cc.fifthGraded(xl) == bx);
        }

        // Extract independent gamma_6 shift basis vectors together with concrete realizing generators!
        std::array<CentralCollector::Vec31, 19> rawDelta{}; // l - 10 for l in 11..28
        for (int l = 11; l <= 28; ++l) {
          HWord xl = xs;
          xl.push_back(l);
          auto bxl = cc.fifthGraded(xl);
          for (int q = 0; q < 31; ++q) rawDelta[size_t(l - 10)][q] = uint8_t((bxl[q] + 5 - bx[q]) % 5);
        }
        // Spot-check exact two-term additivity fifthGraded(xs * g_a * g_b) - bx == delta_a + delta_b on representative fibers
        if (i5 == 0 && i8 == 0) {
          for (int l1 = 11; l1 <= 16; ++l1) {
            for (int l2 = l1; l2 <= 18; ++l2) {
              HWord x12 = xs;
              x12.push_back(l1);
              x12.push_back(l2);
              auto b12 = cc.fifthGraded(x12);
              for (int q = 0; q < 31; ++q) {
                assert((bx[q] + rawDelta[size_t(l1 - 10)][q] + rawDelta[size_t(l2 - 10)][q]) % 5 == b12[q]);
              }
            }
          }
        }

        std::vector<CentralCollector::Vec31> sp;
        std::vector<int> spGen;
        std::vector<int> spPiv;
        for (int l = 11; l <= 28; ++l) {
          auto d = rawDelta[size_t(l - 10)];
          for (size_t bi = 0; bi < sp.size(); ++bi) {
            int piv = spPiv[bi];
            if (d[piv]) {
              int f = d[piv];
              for (int q = piv; q < 31; ++q) d[q] = uint8_t((d[q] + 5 - (f * sp[bi][q]) % 5) % 5);
            }
          }
          int np = -1;
          for (int q = 0; q < 31; ++q) if (d[q]) { np = q; break; }
          if (np >= 0) {
            // Keep unscaled rawDelta[l - 10] as basis generator so c * rawDelta is literally g_l^c!
            sp.push_back(rawDelta[size_t(l - 10)]);
            spGen.push_back(l);
            // Re-build echelon pivots cleanly:
            spPiv.push_back(np);
          }
        }
        // Wait: if we keep unscaled rawDelta in sp, our elimination loop above assumed sp[bi][spPiv[bi]] == 1!
        // Let's check independence cleanly with F5Space<31> while storing the raw generators!
        sp.clear();
        spGen.clear();
        F5Space<31> fiberEch;
        for (int l = 11; l <= 28; ++l) {
          if (fiberEch.insert(rawDelta[size_t(l - 10)])) {
            sp.push_back(rawDelta[size_t(l - 10)]);
            spGen.push_back(l);
          }
        }
        int nb = int(sp.size());
        maxFiberDim = std::max(maxFiberDim, nb);
        assert(nb <= 5);
        int tot = 1;
        for (int b = 0; b < nb; ++b) tot *= 5;
        for (int mask = 0; mask < tot; ++mask) {
          auto pt = bx;
          int mm = mask;
          std::vector<std::pair<int, int>> terms;
          for (int b = 0; b < nb; ++b) {
            int c = mm % 5;
            mm /= 5;
            if (c) {
              terms.push_back({spGen[size_t(b)], c});
              for (int q = 0; q < 31; ++q) pt[q] = uint8_t((pt[q] + c * sp[size_t(b)][q]) % 5);
            }
          }
          for (int s = 1; s <= 4; ++s) {
            CentralCollector::Vec31 spt{};
            for (int q = 0; q < 31; ++q) spt[q] = uint8_t((pt[q] * s) % 5);
            Key31 pk = pack31(spt);
            if (univSet.insert(pk).second) {
              sampleSpec[pk] = {sl, i5, i8, s, terms};
            }
          }
        }
      }
    }
  }
  assert(nzCanonQ5.size() == 600 && nzCoveredCosets == 9375000);
  assert(nzCoveredCosets + zeroNonG3Cosets + 78125 == 9765625); // 100% of |Q_5| = 5^10!
  assert(univSet.size() == 1781749);

  std::vector<CentralCollector::Vec31> univ;
  univ.reserve(univSet.size());
  std::unordered_map<uint32_t, std::vector<int>> byH10;
  byH10.reserve(20000);
  for (const auto &k : univSet) {
    int id = int(univ.size());
    auto v = unpack31(k);
    univ.push_back(v);
    byH10[key10Heavy(v)].push_back(id);
  }
  assert(byH10.size() == 13181);
  std::cout << "  [3A] Verified Q_5 = R/gamma_6 partition (600*15,625 + 500*625 + 78,125 = 9,765,625 = 5^10),\n"
            << "       501 zero-vector fifths, and exact universal Central31 fifth-power set across all of F_2:\n"
            << "       |H_univ| = " << univ.size() << " (max gamma_6 fiber dim = " << maxFiberDim
            << "), distinct 10-slot heavy keys = " << byH10.size() << " / 9,765,625\n";

  // [3B] Exact k=1, k=2, k=3 threshold for J_2 in E_R + direct pure-F_2 3-root witness verification!
  const std::string j2Str = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
  auto j2 = cc.graded31(lettersToHWord(j2Str));
  assert(univSet.count(pack31(j2)) == 0); // k = 1: 0 solutions!

  int k2Solutions = 0;
  for (const auto &v1 : univ) {
    CentralCollector::Vec31 need{};
    for (int q = 0; q < 31; ++q) need[q] = uint8_t((j2[q] + 5 - v1[q]) % 5);
    if (univSet.count(pack31(need))) ++k2Solutions;
  }
  assert(k2Solutions == 0); // k = 2: 0 solutions across all of F_2!

  uint32_t j2H10 = key10Heavy(j2);
  assert(byH10.count(j2H10) && byH10[j2H10].size() == 4129);

  // Build pure-F_2 words collecting to unit gamma_6 generators modulo gamma_10 for witness lifting!
  std::array<std::string, 35> rawGenF2;
  rawGenF2[1] = "a";
  rawGenF2[2] = "b";
  for (int g = 3; g <= 34; ++g) {
    bool found = false;
    for (int i = 1; i <= 34 && !found; ++i) {
      for (int j = i + 1; j <= 34 && !found; ++j) {
        if (rel[j][i].size() == 1 && rel[j][i][0] == g && !rawGenF2[size_t(j)].empty() && !rawGenF2[size_t(i)].empty()) {
          rawGenF2[size_t(g)] = freeRed(commS(rawGenF2[size_t(j)], rawGenF2[size_t(i)]));
          CentralCollector::Col c(lettersToHWord(rawGenF2[size_t(g)]));
          for (int k = 1; k < g; ++k) assert(c.e[k] == 0);
          assert(c.e[g] == 1);
          found = true;
        }
      }
    }
    assert(found);
  }
  // Upper-triangular back-substitution from 28 down to 11 so pureG6[l] has e[l]=1 and e[k]=0 for all k <= 28, k != l!
  std::array<std::string, 29> pureG6;
  for (int l = 28; l >= 11; --l) {
    std::string w = rawGenF2[size_t(l)];
    for (int m = l + 1; m <= 28; ++m) {
      CentralCollector::Col c(lettersToHWord(w));
      if (c.e[m]) {
        int need = (5 - c.e[m]) % 5;
        w = freeRed(w + repeatStr(pureG6[size_t(m)], need));
      }
    }
    CentralCollector::Col cf(lettersToHWord(w));
    for (int k = 1; k <= 28; ++k) assert(cf.e[k] == (k == l ? 1 : 0));
    pureG6[size_t(l)] = std::move(w);
  }

  std::ifstream bIn(repoRoot + "/research/burnside-rank/Star/Law/Basis.check");
  std::vector<std::string> b31;
  {
    std::string ln;
    while (std::getline(bIn, ln)) {
      std::istringstream iss(ln);
      std::string tag, w;
      int idxNum = 0;
      if ((iss >> tag >> idxNum >> w) && tag == "basis" && idxNum > 564) b31.push_back(xyToAb(w));
    }
  }
  assert(b31.size() == 31);

  int zeroLen5Matches = 0;
  int minExtraLightCells = 999, minExtraLightPerim = 9999;
  std::string witnessU1, witnessU2, witnessU3, witnessU1Recipe;
  for (int id1 : byH10[j2H10]) {
    CentralCollector::Vec31 rem{};
    bool l5Zero = true;
    for (int q = 0; q < 31; ++q) {
      rem[q] = uint8_t((j2[q] + 5 - univ[size_t(id1)][q]) % 5);
      if (q >= 11 && q < 21 && rem[q] != 0) l5Zero = false;
    }
    if (!l5Zero) continue;
    ++zeroLen5Matches;
    int cells = 0, perim = 0;
    for (int s = 0; s < 2; ++s) if (rem[s]) { int w = std::min(int(rem[s]), 5 - int(rem[s])); cells += w; perim += 10 * w; }
    for (int s = 2; s < 6; ++s) if (rem[s]) { int w = std::min(int(rem[s]), 5 - int(rem[s])); cells += w; perim += 15 * w; }
    for (int s = 6; s < 11; ++s) if (rem[s]) { int w = std::min(int(rem[s]), 5 - int(rem[s])); cells += w; perim += 20 * w; }
    if (cells < minExtraLightCells || (cells == minExtraLightCells && perim < minExtraLightPerim)) {
      minExtraLightCells = cells;
      minExtraLightPerim = perim;
      if (cells == 2) {
        Key31 k1 = pack31(univ[size_t(id1)]);
        assert(sampleSpec.count(k1) == 1);
        const auto &sp = sampleSpec[k1];
        std::ostringstream rec;
        rec << "sl=" << sp.sl << " i5=" << sp.i5 << " i8=" << sp.i8 << " s=" << sp.s << " g6=[";
        for (size_t ti = 0; ti < sp.g6Terms.size(); ++ti) {
          if (ti) rec << ",";
          rec << "g" << sp.g6Terms[ti].first << "^" << sp.g6Terms[ti].second;
        }
        rec << "]";
        witnessU1Recipe = rec.str();
        std::string w0 = s1 + repeatStr(s5, sp.i5) + repeatStr(s8, sp.i8);
        std::string baseF2 = freeRed(substS(w0, slAut[size_t(sp.sl)].first, slAut[size_t(sp.sl)].second));
        for (auto [gl, coeff] : sp.g6Terms) baseF2 = freeRed(baseF2 + repeatStr(pureG6[size_t(gl)], coeff));
        witnessU1 = freeRed(repeatStr(baseF2, sp.s));
        std::vector<std::string> lights;
        for (int s = 0; s < 11; ++s) {
          if (!rem[s]) continue;
          assert(rem[s] == 1 || rem[s] == 4);
          lights.push_back(rem[s] == 1 ? b31[size_t(s)] : invStr(b31[size_t(s)]));
        }
        assert(lights.size() == 2);
        witnessU2 = lights[0];
        witnessU3 = lights[1];
      }
    }
  }
  assert(zeroLen5Matches == 1 && minExtraLightCells == 2 && minExtraLightPerim == 40);
  assert(!witnessU1.empty() && !witnessU2.empty() && !witnessU3.empty());
  // Direct substitution check in the collector: [u1^5]_{C_R} + [u2^5]_{C_R} + [u3^5]_{C_R} == [J_2]_{C_R}!
  {
    auto v1 = cc.fifthGraded(lettersToHWord(witnessU1));
    auto v2 = cc.fifthGraded(lettersToHWord(witnessU2));
    auto v3 = cc.fifthGraded(lettersToHWord(witnessU3));
    for (int q = 11; q < 31; ++q) assert(v1[q] == j2[q]);
    for (int q = 0; q < 31; ++q) assert((v1[q] + v2[q] + v3[q]) % 5 == j2[q]);
  }
  std::cout << "  [3B] Certified exact universal Central31 factorization threshold k_min^{E_R}(J_2) = 3:\n"
            << "       k = 1: 0 solutions ([J_2] notin H_univ; 4,129 heavy-10 matches),\n"
            << "       k = 2: 0 solutions ([J_2] notin H_univ + H_univ across all 1,781,749 pairs),\n"
            << "       k = 3: directly verified 3-root pure-F_2 witness (|u_1| = " << witnessU1.size()
            << " [" << witnessU1Recipe << "], u_2 = " << witnessU2 << ", u_3 = " << witnessU3 << ")\n";
}

} // namespace

int main() {
  auto t0 = std::chrono::steady_clock::now();
  std::string repoRoot = findRepoRoot();
  readTable();

  runPart1(repoRoot);

  CentralCollector cc;
  cc.init(repoRoot);
  runPart2(repoRoot, cc);
  runPart3(repoRoot, cc);

  auto t1 = std::chrono::steady_clock::now();
  double sec = std::chrono::duration<double>(t1 - t0).count();
  std::cout << "ALL Z0EquivarianceAndClass3Audit CHECKS PASSED in " << sec << " s.\n";
  return 0;
}
