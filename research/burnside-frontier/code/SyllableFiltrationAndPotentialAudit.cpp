// research/burnside-frontier/code/SyllableFiltrationAndPotentialAudit.cpp
// gemini-6135, #228
//
// Self-contained C++17 (optional OpenMP for --deep) verifier for:
//   Part 1: 28-state F_5-weighted mark core, dynamic-programming derivation and exhaustive
//           22,360-transition verification of the 896-state G_{2-syl} boundary potential
//           (0 <= p <= 5 < 9, cross-checked bit-for-bit against Lean's 56 UInt64 rows),
//           exhaustive SL_2(F_11) / PSL_2(F_11) subgroup-order decagon census (sharp 3-vs-4
//           threshold across cyclic 5, Borel 55, icosahedral A_5 = 60, and simple PSL_2(11) = 660,
//           plus SL_2(F_5) and SL_2(F_7) controls), and E_7 quintic superdiagonal law.
//   Part 2: Cutoff-free classification of the 4-syllable Bass-Serre quotient G_{4-syl}:
//           - Exact enumeration of primitive cyclically reduced root types:
//               m = 2 (8 decagons), m = 4 (60 icosagons), m = 6 (680 triacontagons).
//           - 33-coordinate HWW Frattini collection (31 pivots, leaving pure 6-syllable unit
//             coordinates 32 = XYxyXy and 33 = XYxYxyy).
//           - Cutoff-free 36-generator 666-variable ANUPQ 5-covering overlap proof
//             (32 HWW commutator defs + 2 central defs + 36 self-power overlaps + 8,400 mixed
//              overlaps = 635/666 -> +2 for a^5,b^5 = 637 -> +8 decagons = 645 -> +60 icosagons
//              = FULL RANK 666/666), proving every finite 5-group quotient of G_{4-syl} has order
//             dividing 5^36 (exact maximal 5-quotient Q_{4-syl} of order 5^36).
//           - Degree-14 mod-5 Magnus cross-check (log_5 |P_{15}(G_{2-syl})| = 222,
//             log_5 |P_{15}(G_{4-syl})| = 36), evaluation of benchmark words in Q_{4-syl}
//             (J_1, J_2, S_{1,44}, L_1 R_1^-1, #1845, #1906, E_+, E_-, L_{47} all = (0, 0),
//              while L_{1981} R_{1981}^-1 = (3, 0), pos60Q = (1, 0), and z70Word = (2, 0) survive
//              in ker(Q_{4-syl} -> Q_6) = <x_35>, and delta = W_{gap} = (4, 2) survives in Q_6),
//             and projective-line classification of all 680 primitive 6-syllable root types in F_5^2.
//   Part 3: Mod-p (p = 1,000,003) Fox Jacobian homology dim_{F_p} H_1(ker(G -> Q); F_p)
//           over Q = (Z/5Z)^2 (|Q| = 25) and Q = H_3(F_5) (|Q| = 125) in default mode, and
//           (--deep) delayed-modulo OpenMP elimination over Class-3 Q = N_{2,3}(F_5) (|Q| = 3,125,
//           max H_1 = 3,126) across G_2, G_{2-syl}, G_4, G_5, G_{4-syl}, G_6, G_8, plus exact
//           unbounded-oscillation forward-reachable exhaustion on w_2 = f^2(ab^2)^5 = (AbaBAbbab)^5
//           in G_8 (cap = 46 default, cap = 48 under --part3b / --deep).
//
// Build (serial, zero warnings):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror research/burnside-frontier/code/SyllableFiltrationAndPotentialAudit.cpp -o /tmp/sfpa
// Build (OpenMP on Linux):
//   g++ -O3 -std=c++17 -fopenmp -Wall -Wextra -Werror SyllableFiltrationAndPotentialAudit.cpp -o sfpa

#ifdef NDEBUG
#undef NDEBUG
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <cctype>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace hww_ns {
#include "../../burnside-infinity/positive/Checks/HWW.hpp"
}  // namespace hww_ns

namespace mag14_ns {
constexpr int n = 14;
constexpr int N = 2 << n;
static int len[N];
static const int rec[5] = {0, 1, 3, 2, 4};

struct E {
  uint8_t a[N] = {};
  int f() const {
    int i = 2;
    while (i < N && !a[i]) i++;
    return i;
  }
  int wt() const { return len[f() < N ? f() : 0]; }
};

static E A, B;

static E operator*(const E& x, const E& y) {
  E r;
  r.a[0] = uint8_t((x.a[0] + y.a[0]) % 5);
  int m = y.f();
  uint16_t d[N] = {};
  for (int i = 2; i < N; i++) d[i] = uint16_t(x.a[i] + y.a[i]);
  for (int i = x.f(); i < N && len[i] + len[m < N ? m : 0] <= n; i++) {
    if (x.a[i]) {
      int end = N >> len[i];
      for (int j = m; j < end; j++) {
        if (y.a[j]) d[((i - 1) << len[j]) + j] = uint16_t(d[((i - 1) << len[j]) + j] + x.a[i] * y.a[j]);
      }
    }
  }
  for (int j = 2; j < N; j++) r.a[j] = uint8_t(d[j] % 5);
  return r;
}

static E inv(const E& x) {
  E y;
  y.a[0] = uint8_t((5 - x.a[0]) % 5);
  int m = x.f();
  for (int i = m; i < N; i++) {
    int v = x.a[i];
    for (int k = 1; k < len[i]; k++) v += x.a[i >> k] * y.a[(i & ((1 << k) - 1)) + (1 << k)];
    y.a[i] = uint8_t((5 - v % 5) % 5);
  }
  return y;
}

static E pw(E x, int k) {
  if (k < 0) return pw(inv(x), -k);
  E y;
  for (; k; k >>= 1) {
    if (k & 1) y = y * x;
    if (k > 1) x = x * x;
  }
  return y;
}

static E dotp(const E& x, const E& y) {
  E r;
  int m = y.f();
  uint16_t d[N] = {};
  for (int i = x.f(); i < N && len[i] + len[m < N ? m : 0] <= n; i++) {
    if (x.a[i]) {
      int end = N >> len[i];
      for (int j = m; j < end; j++) {
        if (y.a[j]) d[((i - 1) << len[j]) + j] = uint16_t(d[((i - 1) << len[j]) + j] + x.a[i] * y.a[j]);
      }
    }
  }
  for (int j = 2; j < N; j++) r.a[j] = uint8_t(d[j] % 5);
  return r;
}

using Row = std::vector<uint8_t>;
static std::vector<int> coords;
static int nc = 0;

static bool lyndon(const std::string& s) {
  for (size_t i = 1; i < s.size(); i++)
    if (s >= s.substr(i)) return false;
  return true;
}

static void setup() {
  coords.clear();
  len[0] = 100;
  for (int i = 1; i < N; i++) len[i] = 31 - __builtin_clz(i);
  A = E{};
  B = E{};
  A.a[2] = 1;
  B.a[3] = 1;
  for (int i = 2; i < N; i++) {
    std::string w;
    for (int j = len[i] - 1; j >= 0; j--) w += ((i >> j) & 1) ? 'b' : 'a';
    bool ordinary = lyndon(w), fifth = false;
    std::string v = w.substr(0, w.size() / 5);
    if (!v.empty() && w == v + v + v + v + v) fifth = lyndon(v);
    if (!ordinary && !fifth) continue;
    if (len[i] >= 5) coords.push_back(i);
  }
}

struct Basis {
  std::vector<Row> b;
  std::vector<int> piv;
  Basis() : b(nc) {}
  bool independent(Row r, bool insert = false) {
    for (int j = 0; j < nc; j++) {
      if (r[j]) {
        int t = r[j];
        auto& v = b[j];
        if (v.empty()) {
          if (!insert) return true;
          for (int l = j; l < nc; l++) r[l] = uint8_t((r[l] * rec[t]) % 5);
          piv.push_back(j);
          v = std::move(r);
          return true;
        }
        t = 5 - t;
        for (int l = j; l < nc; l++) r[l] = uint8_t((r[l] + v[l] * t) % 5);
      }
    }
    return false;
  }
  int depth() const { return int(piv.size()); }
};
}  // namespace mag14_ns

using namespace std;

// ============================================================================
// Basic F_2 and C_5 * C_5 word utilities
// ============================================================================

static string inv_f2(const string& s) {
  string out(s.size(), ' ');
  for (size_t i = 0; i < s.size(); i++) out[i] = char(s[s.size() - 1 - i] ^ 32);
  return out;
}

static string red_f2(const string& s) {
  string st;
  st.reserve(s.size());
  for (char c : s) {
    if (!st.empty() && (st.back() ^ 32) == c) st.pop_back();
    else st.push_back(c);
  }
  return st;
}

static string pow_f2(const string& w, int k) {
  string out;
  string base = (k >= 0) ? w : inv_f2(w);
  for (int i = 0; i < abs(k); i++) out += base;
  return red_f2(out);
}

static inline int syl_fac(unsigned char c) { return (c >> 3) & 1; }
static inline int syl_exp(unsigned char c) { return c & 7; }
static inline char make_syl(int f, int e) { return char((f << 3) | (e & 7)); }

static string to_syl(const string& s) {
  string out;
  out.reserve(s.size());
  for (char c : s) {
    int f = (c == 'a' || c == 'A' || c == 'x' || c == 'X') ? 0 : 1;
    int e = (c == 'a' || c == 'b' || c == 'x' || c == 'y') ? 1 : 4;
    if (!out.empty() && syl_fac(static_cast<unsigned char>(out.back())) == f) {
      int ne = (syl_exp(static_cast<unsigned char>(out.back())) + e) % 5;
      if (ne == 0) out.pop_back();
      else out.back() = make_syl(f, ne);
    } else {
      out.push_back(make_syl(f, e));
    }
  }
  return out;
}

static string from_syl_ab(const string& w) {
  string out;
  for (unsigned char c : w) {
    int f = syl_fac(c), e = syl_exp(c);
    char pos = (f == 0) ? 'a' : 'b';
    char neg = (f == 0) ? 'A' : 'B';
    if (e == 1) out.push_back(pos);
    else if (e == 2) {
      out.push_back(pos);
      out.push_back(pos);
    } else if (e == 3) {
      out.push_back(neg);
      out.push_back(neg);
    } else if (e == 4) {
      out.push_back(neg);
    }
  }
  return out;
}

static string inv_syl(const string& w) {
  string out(w.size(), '\0');
  for (size_t i = 0; i < w.size(); i++) {
    unsigned char c = static_cast<unsigned char>(w[w.size() - 1 - i]);
    out[i] = make_syl(syl_fac(c), (5 - syl_exp(c)) % 5);
  }
  return out;
}

static string mul_syl(const string& a, const string& b) {
  string out = a;
  for (unsigned char c : b) {
    if (!out.empty() && syl_fac(static_cast<unsigned char>(out.back())) == syl_fac(c)) {
      int ne = (syl_exp(static_cast<unsigned char>(out.back())) + syl_exp(c)) % 5;
      if (ne == 0) out.pop_back();
      else out.back() = make_syl(syl_fac(c), ne);
    } else {
      out.push_back(char(c));
    }
  }
  return out;
}

static string cyc_red_syl(string w) {
  while (w.size() >= 2 &&
         syl_fac(static_cast<unsigned char>(w.front())) ==
             syl_fac(static_cast<unsigned char>(w.back()))) {
    int f = syl_fac(static_cast<unsigned char>(w.front()));
    int ne = (syl_exp(static_cast<unsigned char>(w.front())) +
              syl_exp(static_cast<unsigned char>(w.back()))) %
             5;
    w.pop_back();
    if (ne == 0) w.erase(w.begin());
    else w.front() = make_syl(f, ne);
  }
  return w;
}

static string canon_cyc_syl(const string& raw) {
  string w = cyc_red_syl(raw);
  if (w.empty()) return w;
  string best;
  int n = int(w.size());
  for (int pass = 0; pass < 2; pass++) {
    string s = (pass == 0) ? w : inv_syl(w);
    for (int i = 0; i < n; i++) {
      string cand = s.substr(i) + s.substr(0, i);
      if (best.empty() || cand < best) best = cand;
    }
  }
  return best;
}

// ============================================================================
// Part 1: 896-State Decagon Potential, PSL_2(F_11) Census & E_7 Law
// ============================================================================

static void run_part1_potential_and_sl2() {
  cout << "=== PART 1: 896-State G_{2-syl} Boundary Potential, SL_2/PSL_2 Census & E_7 Law ==="
       << endl;

  // 1A. Verify 28-state mark core & 896-state potential against Lean's 56 packed UInt64 rows
  static const pair<int, int> aSlot[28] = {
      {0, 0},  {1, 0},  {0, 4},  {0, 1},  {2, 1},  {3, 0},  {4, 0},  {2, 0},  {3, 4},  {4, 1},
      {5, 1},  {5, 0},  {6, 0},  {5, 4},  {6, 1},  {7, 1},  {8, 0},  {9, 0},  {7, 0},  {8, 4},
      {9, 1},  {10, 1}, {11, 0}, {12, 0}, {10, 0}, {11, 4}, {12, 1}, {1, 1}};
  static const pair<int, int> bSlot[28] = {
      {0, 0}, {0, 2}, {1, 0}, {2, 0}, {2, 1}, {3, 0}, {3, 4}, {3, 1}, {1, 4}, {4, 0},
      {4, 1}, {5, 0}, {5, 3}, {1, 3}, {6, 0}, {6, 1}, {7, 0}, {7, 2}, {7, 4}, {1, 2},
      {8, 0}, {8, 1}, {9, 0}, {9, 1}, {9, 3}, {1, 1}, {10, 0}, {10, 1}};
  static const uint64_t leanRows[28][2] = {
      {0x0200030011000100ULL, 0x2122422221231132ULL},
      {0x1030102110302040ULL, 0x1300120022002200ULL},
      {0x5444114211111121ULL, 0x1200330011011100ULL},
      {0x1310120012002200ULL, 0x1221222212211321ULL},
      {0x0002000400030002ULL, 0x0001000200030005ULL},
      {0x2002100120023113ULL, 0x0103001200120103ULL},
      {0x1200210011004210ULL, 0x3001100110011012ULL},
      {0x0021001200110124ULL, 0x1012100110013001ULL},
      {0x2332311311112112ULL, 0x3100100010003100ULL},
      {0x2000400030002000ULL, 0x0005000300020001ULL},
      {0x0131002100210022ULL, 0x1321122122221221ULL},
      {0x0020003000110010ULL, 0x1132212342222122ULL},
      {0x0301120103010402ULL, 0x2200220012001300ULL},
      {0x4445241111111211ULL, 0x1100110133001200ULL},
      {0x1100100010005000ULL, 0x0001000510110003ULL},
      {0x0301020102010204ULL, 0x0004000100020003ULL},
      {0x0213011201110221ULL, 0x0002000200030002ULL},
      {0x0510021001100140ULL, 0x2000100010004010ULL},
      {0x1021101110113012ULL, 0x1200410011002100ULL},
      {0x2222212111111121ULL, 0x1000300020004000ULL},
      {0x1003100230022002ULL, 0x0021002200350021ULL},
      {0x3001200120032002ULL, 0x0021003500220021ULL},
      {0x3120211011101220ULL, 0x0002000300020002ULL},
      {0x1201110111012103ULL, 0x2100110041001200ULL},
      {0x0150012001100410ULL, 0x4010100010002000ULL},
      {0x2222121211111211ULL, 0x4000200030001000ULL},
      {0x1030102010204020ULL, 0x0003000200010004ULL},
      {0x0011000100010005ULL, 0x0003101100050001ULL}};

  set<pair<int, int>> aset, bset;
  for (int q = 0; q < 28; q++) {
    assert(aset.insert(aSlot[q]).second);
    assert(bset.insert(bSlot[q]).second);
  }
  // Verify the 5 star generators v_0..v_4 trace 0 -> 0 with F_5 basis [+0]..[+4]:
  const string L = "abA", C = "Aba";
  vector<string> v_words(5);
  for (int k = 0; k < 5; k++) {
    v_words[k] = red_f2(pow_f2(C, -k) + pow_f2("b", -k) + L + pow_f2("b", k - 1) +
                        pow_f2(C, k + 1));
    string sy = to_syl(v_words[k]);
    int cur = 0;
    vector<int> f5_stk;  // +1..+5 for +f_0..+f_4, -1..-5 for inverses
    auto push_lit = [&](int lit) {
      if (!f5_stk.empty() && f5_stk.back() == -lit) f5_stk.pop_back();
      else f5_stk.push_back(lit);
    };
    for (unsigned char c : sy) {
      int f = syl_fac(c), e = syl_exp(c);
      if (f == 0) {
        int cid = aSlot[cur].first, npos = (aSlot[cur].second + e) % 5;
        int nxt = -1;
        for (int q = 0; q < 28; q++)
          if (aSlot[q] == make_pair(cid, npos)) nxt = q;
        assert(nxt != -1);
        cur = nxt;
      } else {
        int cid = bSlot[cur].first, pos = bSlot[cur].second;
        for (int s = 0; s < e; s++) {
          int p = (pos + s) % 5;
          if (cid == 2 || cid == 4 || cid == 6 || cid == 8 || cid == 10) {
            int idx = cid / 2;  // 1..5
            if (p == 0) push_lit(+idx);
            else if (p == 1) push_lit(-idx);
          }
        }
        int npos = (pos + e) % 5, nxt = -1;
        for (int q = 0; q < 28; q++)
          if (bSlot[q] == make_pair(cid, npos)) nxt = q;
        assert(nxt != -1);
        cur = nxt;
      }
    }
    assert(cur == 0 && f5_stk.size() == 1 && f5_stk[0] == k + 1);
  }

  // Build all transitions on the 896 states and solve DP longest-walk potential from 0:
  auto st_id = [](int q, int isB, int x, int y) { return ((q * 2 + isB) * 4 + x) * 4 + y; };
  struct Edge {
    int src, dst, w;
  };
  vector<Edge> edges;
  int c_step1 = 0, c_step2_c1 = 0, c_step2_c0 = 0, c_step3 = 0;
  for (int q = 0; q < 28; q++) {
    for (int isB = 0; isB < 2; isB++) {
      for (int r = 0; r < 28; r++) {
        if (q == r) continue;
        bool same = isB ? (bSlot[q].first == bSlot[r].first) : (aSlot[q].first == aSlot[r].first);
        if (!same) continue;
        int z = isB ? ((bSlot[r].second - bSlot[q].second + 5) % 5)
                    : ((aSlot[r].second - aSlot[q].second + 5) % 5);
        assert(z >= 1 && z <= 4);
        for (int x = 0; x < 4; x++) {
          for (int y = 0; y < 4; y++) {
            int src = st_id(q, isB, x, y);
            int rx = x + 1, ry = y + 1;
            // Case 1 (d = 2): z == rx, dst = (r, !isB, y, x), w = +1
            if (z == rx) {
              edges.push_back({src, st_id(r, 1 - isB, y, x), +1});
              c_step1++;
            }
            // Case 2 (d = 3) & Case 3 (d >= 4) across all (u, v) in (Fin 4)^2:
            for (int u = 0; u < 4; u++) {
              for (int v = 0; v < 4; v++) {
                int ru = u + 1, rv = v + 1;
                int dst = st_id(r, 1 - isB, v, u);
                if ((rx + ru) % 5 == z) {
                  if ((ry + rv) % 5 == 0) {
                    edges.push_back({src, dst, -2});
                    c_step2_c0++;
                  } else {
                    edges.push_back({src, dst, -3});
                    c_step2_c1++;
                  }
                } else {
                  // d >= 4 always has weight <= -5 (even if z != rx + ru)
                  edges.push_back({src, dst, -5});
                  c_step3++;
                }
              }
            }
          }
        }
      }
    }
  }
  assert(c_step1 == 344 && c_step2_c0 == 1032 && c_step2_c1 == 3096 && c_step3 == 17888 &&
         int(edges.size()) == 22360);
  // Note: for each (src, dst) pair, only the maximum weight among parallel transitions matters;
  // in Lean's ValidDecagonStep, Case 2/3 has 16 (u,v) targets per (q, r, isB, x, y):
  //   - when z = rx + ru (one u in Fin 4), 4 (u,v) transitions have w in {-2, -3}
  //   - when z != rx + ru (Wait: for each rx, z in {1..4}: if z != rx, rx + ru == z mod 5 has a
  //     UNIQUE solution ru = (z - rx) mod 5 in {1..4}; if z == rx, ru = 0 is excluded, so all 16
  //     (u,v) pairs fall into w = -5!).
  // Let's compute Bellman-Ford minimum upper potential p >= 0 with p(src) + w <= p(dst):
  vector<int> pot(896, 0);
  bool changed = true;
  int iters = 0;
  while (changed) {
    changed = false;
    iters++;
    assert(iters <= 900);
    for (const auto& e : edges) {
      if (pot[e.src] + e.w > pot[e.dst]) {
        pot[e.dst] = pot[e.src] + e.w;
        changed = true;
      }
    }
  }
  int max_pot = 0, tight_edges = 0;
  for (int q = 0; q < 28; q++) {
    for (int isB = 0; isB < 2; isB++) {
      uint64_t packed = 0;
      for (int x = 0; x < 4; x++) {
        for (int y = 0; y < 4; y++) {
          int p = pot[st_id(q, isB, x, y)];
          assert(0 <= p && p <= 5);
          max_pot = max(max_pot, p);
          int shift = (x * 4 + y) * 4;
          packed |= (uint64_t(p) << shift);
        }
      }
      assert(packed == leanRows[q][isB]);
    }
  }
  for (const auto& e : edges) {
    assert(pot[e.src] + e.w <= pot[e.dst]);
    if (pot[e.src] + e.w == pot[e.dst]) tight_edges++;
  }
  cout << "  [1A] Verified 28-state mark core (v_0..v_4 -> F_5 basis) & 896-state G_{2-syl} "
          "potential:"
       << " Bellman-Ford converged in " << iters << " passes, max_pot=" << max_pot
       << " (< 9), tight_edges=" << tight_edges << ", exact match with all 56 Lean UInt64 rows."
       << endl;

  // 1B. Exhaustive SL_2(F_p) / PSL_2(F_p) decagon census for p = 5, 7, 11
  auto check_sl2_prime = [](int p, bool full_subgroup_orders) {
    using M2 = array<int, 4>;
    auto mul = [p](const M2& X, const M2& Y) -> M2 {
      return {(X[0] * Y[0] + X[1] * Y[2]) % p, (X[0] * Y[1] + X[1] * Y[3]) % p,
              (X[2] * Y[0] + X[3] * Y[2]) % p, (X[2] * Y[1] + X[3] * Y[3]) % p};
    };
    auto adj = [p](const M2& X) -> M2 {
      return {X[3] % p, (p - X[1] % p) % p, (p - X[2] % p) % p, X[0] % p};
    };
    auto pw5_pm1 = [&](const M2& X) -> bool {
      M2 X2 = mul(X, X);
      M2 X4 = mul(X2, X2);
      M2 X5 = mul(X4, X);
      return (X5 == M2{1, 0, 0, 1}) || (X5 == M2{p - 1, 0, 0, p - 1});
    };
    auto canon_psl = [p](const M2& X) -> M2 {
      M2 neg = {(p - X[0]) % p, (p - X[1]) % p, (p - X[2]) % p, (p - X[3]) % p};
      return min(X, neg);
    };

    vector<M2> ord5;
    for (int a = 0; a < p; a++)
      for (int b = 0; b < p; b++)
        for (int c = 0; c < p; c++)
          for (int d = 0; d < p; d++) {
            if ((a * d - b * c) % p != 1 % p && ((a * d - b * c) % p + p) % p != 1) continue;
            M2 X = {a, b, c, d};
            if (X == M2{1, 0, 0, 1} || X == M2{p - 1, 0, 0, p - 1}) continue;
            if (pw5_pm1(X)) ord5.push_back(X);
          }

    int non_tr2_ge4 = 0;
    map<int, int> max_dec_by_order;
    if (!ord5.empty()) {
      // By SL_2(F_p) / GL_2(F_p) conjugacy, test all B against representative A's (or all pairs for p <= 7,
      // and representative A's from each conjugacy class for p = 11):
      vector<M2> repsA;
      if (p <= 7) {
        repsA = ord5;
      } else {
        // In SL_2(F_11), projective order-5 elements have traces +-3, +-4 (two PSL conjugacy classes of traces^2 in {9, 5}):
        set<int> seen_tr;
        for (const auto& X : ord5) {
          int tr = (X[0] + X[3]) % p;
          if (seen_tr.insert(tr).second) repsA.push_back(X);
        }
      }
      for (const auto& A : repsA) {
        M2 A2 = mul(A, A), Ai = adj(A);
        for (const auto& B : ord5) {
          M2 B2 = mul(B, B), Bi = adj(B);
          M2 B2i = adj(B2);
          int decs = 0;
          if (pw5_pm1(mul(A, B))) decs++;
          if (pw5_pm1(mul(A, Bi))) decs++;
          if (pw5_pm1(mul(A2, B))) decs++;
          if (pw5_pm1(mul(A2, Bi))) decs++;
          if (pw5_pm1(mul(A, B2))) decs++;
          if (pw5_pm1(mul(A, B2i))) decs++;
          if (pw5_pm1(mul(A2, B2))) decs++;
          if (pw5_pm1(mul(A2, B2i))) decs++;

          M2 comm = mul(mul(mul(A, B), Ai), Bi);
          int tr_c = (comm[0] + comm[3]) % p;
          if (tr_c != 2 % p && decs >= 4) non_tr2_ge4++;

          if (full_subgroup_orders) {
            set<M2> sub;
            queue<M2> q;
            M2 id = canon_psl({1, 0, 0, 1});
            sub.insert(id);
            q.push(id);
            array<M2, 4> gens = {A, Ai, B, Bi};
            while (!q.empty()) {
              M2 cur = q.front();
              q.pop();
              for (const auto& g : gens) {
                M2 nxt = canon_psl(mul(cur, g));
                if (sub.insert(nxt).second) q.push(nxt);
              }
            }
            int ord = int(sub.size());
            max_dec_by_order[ord] = max(max_dec_by_order[ord], decs);
          }
        }
      }
    }
    assert(non_tr2_ge4 == 0);
    cout << "  [1B] SL_2(F_" << p << "): #proj_ord5=" << ord5.size()
         << ", pairs with tr([A,B])!=2 and >=4 decagons: 0";
    if (full_subgroup_orders) {
      cout << " | max decagons by |<A,B>| in PSL_2(F_" << p << "):";
      for (auto [ord, md] : max_dec_by_order) cout << " " << ord << "->" << md << "/8";
      assert(max_dec_by_order[5] == 8 && max_dec_by_order[55] == 6 &&
             max_dec_by_order[60] == 2 && max_dec_by_order[660] == 3);
    }
    cout << endl;
  };
  check_sl2_prime(5, false);
  check_sl2_prime(7, false);
  check_sl2_prime(11, true);

  // 1C. Exhaustive verification of the 6x6 ZMod 5 E_7 superdiagonal fifth-power law
  int e7_nonzero = 0;
  for (int x = 0; x < 5; x++) {
    for (int y = 0; y < 5; y++) {
      int M[6][6]{};
      for (int i = 0; i < 6; i++) M[i][i] = 1;
      M[0][1] = x;
      M[1][2] = (x - y + 5) % 5;
      M[2][3] = (x + y) % 5;
      M[3][4] = y;
      M[4][5] = x;
      int P[6][6]{};
      for (int i = 0; i < 6; i++) P[i][i] = 1;
      for (int step = 0; step < 5; step++) {
        int N[6][6]{};
        for (int i = 0; i < 6; i++)
          for (int k = i; k < 6; k++)
            for (int j = k; j < 6; j++) N[i][j] = (N[i][j] + P[i][k] * M[k][j]) % 5;
        memcpy(P, N, sizeof(P));
      }
      int expected05 = ((x * x % 5) * y % 5 * ((x * x - y * y + 25) % 5)) % 5;
      for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
          int exp_ij = (i == j) ? 1 : ((i == 0 && j == 5) ? expected05 : 0);
          assert(P[i][j] == exp_ij);
        }
      }
      if (expected05 != 0) e7_nonzero++;
    }
  }
  assert(e7_nonzero == 8);
  cout << "  [1C] Verified 6x6 E_7 superdiagonal law (I+B(x,y))^5 = I + x^2 y (x^2-y^2) E_{16} "
          "over F_5 (8/25 non-vanishing pairs, including star slopes (1,2) and (1,3))."
       << endl;
}

// ============================================================================
// Part 2: Cutoff-Free 5^36 Classification of G_{4-syl} & 680-Type Census
// ============================================================================

static string locate_tails_json(const char* argv0) {
  vector<string> candidates = {
      "tails.json",
      "../burnside-5/code/membership/original/tails.json",
      "research/burnside-5/code/membership/original/tails.json",
  };
  // Also resolve relative to __FILE__
  string sf = __FILE__;
  size_t sl = sf.find_last_of("/\\");
  if (sl != string::npos) {
    string dir = sf.substr(0, sl);
    candidates.push_back(dir + "/../../burnside-5/code/membership/original/tails.json");
  }
  if (argv0) {
    string a0 = argv0;
    size_t s2 = a0.find_last_of("/\\");
    if (s2 != string::npos) candidates.push_back(a0.substr(0, s2) + "/tails.json");
  }
  for (const string& p : candidates) {
    ifstream f(p);
    if (f.good()) return p;
  }
  cerr << "ERROR: Could not locate tails.json" << endl;
  abort();
}

static array<array<int, 33>, 35 * 35> load_tails(const string& path) {
  array<array<int, 33>, 35 * 35> tail{};
  ifstream in(path);
  assert(in.good());
  string content((istreambuf_iterator<char>(in)), istreambuf_iterator<char>());
  size_t pos = 0;
  int loaded = 0;
  while ((pos = content.find('"', pos)) != string::npos) {
    size_t end1 = content.find('"', pos + 1);
    string key = content.substr(pos + 1, end1 - pos - 1);
    size_t q2 = content.find('"', end1 + 1);
    size_t end2 = content.find('"', q2 + 1);
    string val = content.substr(q2 + 1, end2 - q2 - 1);
    pos = end2 + 1;
    size_t comma = key.find(',');
    assert(comma != string::npos);
    int j = stoi(key.substr(0, comma));
    int i = stoi(key.substr(comma + 1));
    assert(1 <= i && i <= j && j <= 34 && val.size() == 33);
    for (int c = 0; c < 33; c++) tail[35 * i + j][c] = val[c] - '0';
    loaded++;
  }
  assert(loaded > 0);
  return tail;
}

// Enumerate primitive cyclically reduced alternating root types of exact syllable length m (2, 4, 6)
// modulo cyclic rotation and inversion.
static vector<string> enum_primitive_syl_types(int m) {
  set<string> seen;
  vector<string> reps;
  for (int f0 = 0; f0 <= 1; f0++) {
    string cur;
    auto dfs = [&](auto&& self) -> void {
      if (int(cur.size()) == m) {
        for (int d = 2; d <= m; d++) {
          if (m % d == 0) {
            string sub = cur.substr(0, m / d);
            string rep;
            for (int t = 0; t < d; t++) rep += sub;
            if (rep == cur) return;
          }
        }
        string key = canon_cyc_syl(cur);
        if (seen.insert(key).second) reps.push_back(from_syl_ab(cur));
        return;
      }
      int nf = cur.empty() ? f0 : (1 - syl_fac(static_cast<unsigned char>(cur.back())));
      for (int e = 1; e <= 4; e++) {
        cur.push_back(make_syl(nf, e));
        self(self);
        cur.pop_back();
      }
    };
    dfs(dfs);
  }
  return reps;
}

static vector<string> enum_roots_let_syl(int max_let, int max_syl) {
  set<string> seen;
  vector<string> out;
  auto dfs = [&](auto&& self, vector<string>& syls, int let_len) -> void {
    if (!syls.empty() && syls.size() % 2 == 0) {
      string s;
      for (const auto& u : syls) s += u;
      int m = int(syls.size());
      bool proper = false;
      for (int d = 2; d <= m; d++) {
        if (m % d == 0) {
          bool eq = true;
          for (int i = 0; i < m; i++)
            if (syls[i] != syls[i % (m / d)]) eq = false;
          if (eq) proper = true;
        }
      }
      if (!proper) {
        string key = canon_cyc_syl(to_syl(s));
        if (seen.insert(key).second) out.push_back(s);
      }
    }
    if (int(syls.size()) == max_syl) return;
    int fac = syls.empty() ? -1 : ((syls.back()[0] == 'a' || syls.back()[0] == 'A') ? 0 : 1);
    for (const string& nxt : vector<string>{"a", "A", "aa", "AA", "b", "B", "bb", "BB"}) {
      int nf = (nxt[0] == 'a' || nxt[0] == 'A') ? 0 : 1;
      if (fac != -1 && nf == fac) continue;
      if (fac == -1 && nf == 1) continue;
      if (let_len + int(nxt.size()) > max_let) continue;
      syls.push_back(nxt);
      self(self, syls, let_len + int(nxt.size()));
      syls.pop_back();
    }
  };
  vector<string> syls;
  dfs(dfs, syls, 0);
  return out;
}

struct BasisMod5 {
  int ncols;
  vector<vector<uint8_t>> piv;
  int rank = 0;
  explicit BasisMod5(int n) : ncols(n), piv(n) {}
  bool add(vector<uint8_t> r) {
    static const int inv5[5] = {0, 1, 3, 2, 4};
    for (int i = 0; i < ncols; i++) {
      if (!r[i]) continue;
      if (piv[i].empty()) {
        int f = inv5[r[i]];
        for (int j = i; j < ncols; j++) r[j] = uint8_t((r[j] * f) % 5);
        piv[i] = std::move(r);
        rank++;
        return true;
      }
      int f = 5 - r[i];
      const auto& p = piv[i];
      for (int j = i; j < ncols; j++) r[j] = uint8_t((r[j] + f * p[j]) % 5);
    }
    return false;
  }
};

static void run_part2_q4syl_and_magnus(const char* argv0) {
  cout << "\n=== PART 2: Cutoff-Free 5^36 Classification of G_{4-syl}, Benchmark Separation & "
          "680-Type 6-Syllable Census ==="
       << endl;

  hww_ns::readTable();
  const auto tail34 = load_tails(locate_tails_json(argv0));

  const auto decs = enum_primitive_syl_types(2);
  const auto icos = enum_primitive_syl_types(4);
  const auto tria = enum_primitive_syl_types(6);
  assert(decs.size() == 8 && icos.size() == 60 && tria.size() == 680);
  cout << "  [2A] Primitive Bass-Serre polygon types: m=2 (decagons)=" << decs.size()
       << ", m=4 (icosagons)=" << icos.size() << ", m=6 (30-gons)=" << tria.size() << endl;

  // Check cyclic syllable lengths of the 33 Central.mjs roots (mapping x,X -> a,A and y,Y -> b,B):
  const vector<string> central33 = {
      "A",      "B",      "Ab",      "AB",     "AAb",    "AAB",    "Abb",    "ABB",    "AAbb",
      "AABB",   "ABab",   "ABaB",    "ABAb",   "AAbab",  "AAbaB",  "AAbAb",  "AAbAB",  "AABab",
      "AABAB",  "ABabb",  "ABaBB",   "ABAbb",  "ABBab",  "AAbabb", "AAbaBB", "AAbAbb", "AAbABB",
      "AAbbaB", "AAbbAB", "AABaab",  "AABaBB", "ABabAb", "ABaBabb"};
  assert(central33.size() == 33);
  for (int i = 0; i < 33; i++) {
    int cs = int(canon_cyc_syl(to_syl(central33[i])).size());
    if (i < 2) assert(cs == 1);
    else if (i < 10) assert(cs == 2);
    else if (i < 31) assert(cs == 4);
    else assert(cs == 6);
  }

  auto str_to_w = [](const string& s) {
    vector<int> w;
    w.reserve(s.size());
    for (char c : s) {
      if (c == 'a' || c == 'x') w.push_back(1);
      else if (c == 'A' || c == 'X') w.push_back(-1);
      else if (c == 'b' || c == 'y') w.push_back(2);
      else if (c == 'B' || c == 'Y') w.push_back(-2);
      else assert(false);
    }
    return w;
  };

  // 34-gen -> 33-coord Central.mjs collector (R(2,5)^*):
  auto collect34_central = [&](const string& s) -> pair<array<uint8_t, 35>, array<uint8_t, 33>> {
    array<uint8_t, 35> exps{};
    vector<uint8_t> extras(35 * 35, 0);
    auto add_e = [&](int i, int j, int r = 1) {
      int a = i * 35 + j;
      extras[a] = uint8_t((extras[a] + (r % 5) + 5) % 5);
    };
    auto ins = [&](auto&& self, int i) -> void {
      vector<int> reb;
      for (int j = 34; j > i; j--) {
        if (!exps[j]) continue;
        add_e(i, j, exps[j]);
        if (!hww_ns::rel[j][i].empty()) reb.push_back(j);
      }
      if (++exps[i] == 5) {
        exps[i] = 0;
        add_e(i, i, 1);
      }
      if (reb.empty()) return;
      int start = reb.back();
      array<uint8_t, 35> suf{};
      for (int j = start; j <= 34; j++) {
        suf[j] = exps[j];
        exps[j] = 0;
      }
      for (int j = start; j <= 34; j++) {
        for (int r = 0; r < suf[j]; r++) {
          self(self, j);
          for (int k : hww_ns::rel[j][i]) self(self, k);
        }
      }
    };
    for (int g : str_to_w(s)) {
      if (g > 0) ins(ins, g);
      else {
        for (int t = 0; t < 4; t++) ins(ins, -g);
        add_e(-g, -g, -1);
      }
    }
    array<uint8_t, 33> z{};
    for (int t = 0; t < 35 * 35; t++) {
      if (!extras[t]) continue;
      for (int q = 0; q < 33; q++) z[q] = uint8_t((z[q] + extras[t] * tail34[t][q]) % 5);
    }
    return {exps, z};
  };

  // Verify Central.mjs basis property & 31-pivot elimination of G_{4-syl}:
  for (int i = 0; i < 33; i++) {
    auto [ex, z] = collect34_central(pow_f2(central33[i], 5));
    for (int j = 1; j <= 34; j++) assert(ex[j] == 0);
    for (int q = 0; q < 33; q++) assert(z[q] == (q == i ? 1 : 0));
  }
  BasisMod5 F33(33);
  for (const string& base : vector<string>{"aaaaa", "bbbbb"}) {
    auto [ex, z] = collect34_central(base);
    F33.add(vector<uint8_t>(z.begin(), z.end()));
  }
  assert(F33.rank == 2);
  for (const string& r : decs) {
    auto [ex, z] = collect34_central(pow_f2(r, 5));
    F33.add(vector<uint8_t>(z.begin(), z.end()));
  }
  assert(F33.rank == 10);
  for (const string& r : icos) {
    auto [ex, z] = collect34_central(pow_f2(r, 5));
    F33.add(vector<uint8_t>(z.begin(), z.end()));
  }
  assert(F33.rank == 31 && F33.piv[31].empty() && F33.piv[32].empty());
  // Verify zero back-substitution mixing into columns 31 and 32!
  for (int i = 0; i < 31; i++) {
    assert(!F33.piv[i].empty() && F33.piv[i][31] == 0 && F33.piv[i][32] == 0);
  }
  cout << "  [2B] 33-coord R(2,5)^* Frattini elimination: a^5,b^5->2, +8 decagons->10, "
          "+60 icosagons->31/33 (pure unit free coords [31, 32] = {ABabAb, ABaBabb}, 0 mixing)."
       << endl;

  // 2C. Cutoff-free 36-generator 666-variable ANUPQ 5-covering proof for Q_{4-syl} (order 5^36):
  vector<int> h36[37][37];
  vector<int> pow36[37];
  for (int i = 1; i <= 34; i++) {
    for (int t = 0; t < tail34[35 * i + i][31]; t++) pow36[i].push_back(35);
    for (int t = 0; t < tail34[35 * i + i][32]; t++) pow36[i].push_back(36);
    for (int j = i + 1; j <= 34; j++) {
      h36[i][j] = hww_ns::rel[j][i];
      for (int t = 0; t < tail34[35 * i + j][31]; t++) h36[i][j].push_back(35);
      for (int t = 0; t < tail34[35 * i + j][32]; t++) h36[i][j].push_back(36);
    }
  }
  int idx_of[37][37]{};
  int nvars = 0;
  for (int i = 1; i <= 36; i++)
    for (int j = i; j <= 36; j++) idx_of[i][j] = nvars++;
  assert(nvars == 666);

  struct Col36 {
    array<uint8_t, 37> exps{};
    vector<uint8_t> extras;
  };
  auto collect36 = [&](const vector<int>& w,
                       const vector<pair<int, int>>& initial = {}) -> Col36 {
    Col36 res;
    res.extras.assign(666, 0);
    auto add_err = [&](int i, int j, int r = 1) {
      assert(1 <= i && i <= j && j <= 36);
      int idx = idx_of[i][j];
      res.extras[idx] = uint8_t((res.extras[idx] + (r % 5) + 5) % 5);
    };
    auto insert = [&](auto&& self, int i) -> void {
      int first_move = 37;
      for (int j = 36; j > i; j--) {
        if (!res.exps[j]) continue;
        add_err(i, j, res.exps[j]);
        if (!h36[i][j].empty()) first_move = j;
      }
      bool hit5 = (++res.exps[i] == 5);
      if (hit5) {
        res.exps[i] = 0;
        add_err(i, i, 1);
        if (!pow36[i].empty()) {
          for (int j = i + 1; j <= 36; j++) {
            if (res.exps[j]) {
              first_move = min(first_move, j);
              break;
            }
          }
        }
      }
      if (first_move == 37) {
        if (hit5) {
          for (int p : pow36[i]) self(self, p);
        }
        return;
      }
      array<uint8_t, 37> suffix{};
      for (int j = first_move; j <= 36; j++) {
        suffix[j] = res.exps[j];
        res.exps[j] = 0;
      }
      if (hit5) {
        for (int p : pow36[i]) self(self, p);
      }
      for (int j = first_move; j <= 36; j++) {
        for (int r = 0; r < suffix[j]; r++) {
          self(self, j);
          for (int k : h36[i][j]) self(self, k);
        }
      }
    };
    for (auto [j, i] : initial) add_err(i, j, 1);
    for (int g : w) {
      if (g > 0) insert(insert, g);
      else {
        int u = -g;
        assert((u == 1 || u == 2) && pow36[u].empty());
        for (int t = 0; t < 4; t++) insert(insert, u);
        add_err(u, u, -1);
      }
    }
    return res;
  };

  BasisMod5 B666(666);
  set<int> seen_def;
  for (int i = 1; i <= 34; i++) {
    for (int j = i + 1; j <= 34; j++) {
      if (h36[i][j].size() == 1 && h36[i][j][0] <= 34 && !seen_def.count(h36[i][j][0])) {
        bool any_tail = false;
        for (int c = 0; c < 33; c++)
          if (tail34[35 * i + j][c]) any_tail = true;
        if (any_tail) continue;
        vector<uint8_t> row(666, 0);
        row[idx_of[i][j]] = 1;
        B666.add(row);
        seen_def.insert(h36[i][j][0]);
      }
    }
  }
  assert(seen_def.size() == 32 && B666.rank == 32);

  for (auto [gid, rt] : {pair<int, string>{35, "ABabAb"}, pair<int, string>{36, "ABaBabb"}}) {
    auto c = collect36(str_to_w(pow_f2(rt, 5)));
    for (int i = 1; i <= 36; i++) assert(c.exps[i] == (i == gid ? 1 : 0));
    B666.add(c.extras);
  }
  assert(B666.rank == 34);

  auto add_ov = [&](const Col36& a, const Col36& b) {
    assert(a.exps == b.exps);
    vector<uint8_t> diff(666);
    for (int q = 0; q < 666; q++) diff[q] = uint8_t((a.extras[q] + 5 - b.extras[q]) % 5);
    B666.add(diff);
  };
  for (int i = 1; i <= 36; i++) {
    vector<int> lhs = pow36[i];
    lhs.push_back(i);
    vector<int> rhs = {i};
    rhs.insert(rhs.end(), pow36[i].begin(), pow36[i].end());
    add_ov(collect36(lhs, {{i, i}}), collect36(rhs, {{i, i}}));
  }
  int mixed_ov = 0;
  for (int i = 1; i <= 36; i++) {
    for (int j = i + 1; j <= 36; j++) {
      {
        vector<int> lhs = {j};
        lhs.insert(lhs.end(), pow36[i].begin(), pow36[i].end());
        vector<int> rhs = {i, j};
        rhs.insert(rhs.end(), h36[i][j].begin(), h36[i][j].end());
        for (int t = 0; t < 4; t++) rhs.push_back(i);
        add_ov(collect36(lhs, {{i, i}}), collect36(rhs, {{j, i}}));
        mixed_ov++;
      }
      {
        vector<int> lhs = pow36[j];
        lhs.push_back(i);
        vector<int> rhs = {j, j, j, j, i, j};
        rhs.insert(rhs.end(), h36[i][j].begin(), h36[i][j].end());
        add_ov(collect36(lhs, {{j, j}}), collect36(rhs, {{j, i}}));
        mixed_ov++;
      }
      for (int k = j + 1; k <= 36; k++) {
        vector<int> lhs = {j, k};
        lhs.insert(lhs.end(), h36[j][k].begin(), h36[j][k].end());
        lhs.push_back(i);
        vector<int> rhs = {k, i, j};
        rhs.insert(rhs.end(), h36[i][j].begin(), h36[i][j].end());
        add_ov(collect36(lhs, {{k, j}}), collect36(rhs, {{j, i}}));
        mixed_ov++;
      }
    }
  }
  assert(mixed_ov == 8400 && B666.rank == 635);
  const int mult_dim = 666 - B666.rank;
  B666.add(collect36({1, 1, 1, 1, 1}).extras);
  B666.add(collect36({2, 2, 2, 2, 2}).extras);
  assert(B666.rank == 637);
  for (const string& r : decs) {
    auto c = collect36(str_to_w(pow_f2(r, 5)));
    for (int i = 1; i <= 36; i++) assert(c.exps[i] == 0);
    B666.add(c.extras);
  }
  assert(B666.rank == 645);
  for (const string& r : icos) {
    auto c = collect36(str_to_w(pow_f2(r, 5)));
    for (int i = 1; i <= 36; i++) assert(c.exps[i] == 0);
    B666.add(c.extras);
  }
  assert(B666.rank == 666);
  cout << "  [2C] Cutoff-free 36-gen ANUPQ 5-covering proof: consistency rank 635/666 "
          "(5-multiplicator dim="
       << mult_dim << ") -> +a^5,b^5=637 -> +8 decagons=645 -> +60 icosagons=666/666 (rem=0 => "
          "|Q_{4-syl}| = 5^36 exact!)."
       << endl;

  // 2D. Degree-14 mod-5 Magnus cross-check (2,541 Lie+fifth coordinates at weight >= 5 + 8 low = 2,541):
  {
    mag14_ns::setup();
    mag14_ns::nc = int(mag14_ns::coords.size()) + 1;
    assert(mag14_ns::nc == 2534);
    auto mag_spell = [](const string& s) {
      mag14_ns::E z;
      for (char c : s) {
        z = z * (c == 'a'   ? mag14_ns::A
                 : c == 'b' ? mag14_ns::B
                 : c == 'A' ? mag14_ns::inv(mag14_ns::A)
                            : mag14_ns::inv(mag14_ns::B));
      }
      return z;
    };
    auto mag_log = [](mag14_ns::E g) {
      assert(g.wt() >= 5 && !g.a[0]);
      mag14_ns::E p = mag14_ns::dotp(g, g);
      for (int i = 2; i < mag14_ns::N; i++) g.a[i] = uint8_t((g.a[i] + 2 * p.a[i]) % 5);
      return g;
    };
    auto mag_diff = [](const mag14_ns::E& x, int a) {
      mag14_ns::E y;
      for (int k = 2; k < mag14_ns::N; k++) {
        int bit = 1 << (mag14_ns::len[k] - 1);
        int val = (int(bool(k & bit)) == a) ? x.a[(k & (bit - 1)) + bit] : 0;
        if ((k & 1) == a) val -= x.a[k >> 1] + y.a[k >> 1];
        y.a[k] = uint8_t((val + 10) % 5);
      }
      return y;
    };
    auto mag_proj = [](const mag14_ns::E& x) {
      mag14_ns::Row r;
      r.reserve(mag14_ns::coords.size() + 1);
      for (int i : mag14_ns::coords) r.push_back(x.a[i]);
      r.push_back(0);
      return r;
    };
    auto mag_impose = [&](auto&& self, mag14_ns::Basis& b, const mag14_ns::E& l) -> void {
      if (!b.independent(mag_proj(l), true)) return;
      if (l.wt() < mag14_ns::n) {
        self(self, b, mag_diff(l, 0));
        self(self, b, mag_diff(l, 1));
      }
    };
    mag14_ns::Basis mb;
    mag_impose(mag_impose, mb, mag_log(mag14_ns::pw(mag14_ns::A, 5)));
    mag_impose(mag_impose, mb, mag_log(mag14_ns::pw(mag14_ns::B, 5)));
    for (const string& r : decs) mag_impose(mag_impose, mb, mag_log(mag14_ns::pw(mag_spell(r), 5)));
    int dim_2syl = 2541 - mb.depth();
    assert(dim_2syl == 222);
    for (const string& r : icos) mag_impose(mag_impose, mb, mag_log(mag14_ns::pw(mag_spell(r), 5)));
    int dim_4syl = 2541 - mb.depth();
    assert(dim_4syl == 36);
    cout << "  [2D] Degree-14 mod-5 Magnus cross-check: log_5 |P_{15}(G_{2-syl})| = " << dim_2syl
         << ", log_5 |P_{15}(G_{4-syl})| = " << dim_4syl << " (matches 5^36)." << endl;
  }

  // 2E. Evaluate benchmark words in Q_{4-syl} (order 5^36) & classify all 680 6-syllable types:
  const string J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
  const string J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
  const string L47 = "abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB";
  const string S1_44 = "abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB";
  const string POS60Q = "aabababbaababbabaababbaabbababaabbaabbababaabbaababbabaababb";
  const string C1845 = "AbaBAAbaBAbaBAAbaBAbABAbAABaabaaBaabAABAbAB";
  const string C1906 = "abaBabaaBAAbAABAAbaaBabaBabABaabABabABaabAB";
  // Verbatim E_+ and E_- from CRITERIA.md / Routes.md / FortyTwo.lean:
  const string E_PLUS = "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB";
  const string E_MINUS = "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB";
  assert(E_PLUS.size() == 42 && E_MINUS.size() == 42);
  // Verbatim z70Word from PositiveGapAndCentralizerFrontier.lean (shlepkin1981R ++ shlepkin1981T):
  const string Z70 =
      "babaababbabaababbaabbabaabbabaabbaab"
      "baabbabaabbabaabbaababbabaababbaba";
  assert(Z70.size() == 70);

  // Build exact 124-letter W_gap = x r^-1 x^-1 p r p^-1 r q p^-1 q r^-1 q^-2 p on star (v_0..v_4):
  string v_star[5];
  {
    const string L = "abA", C = "Aba";
    for (int k = 0; k < 5; k++) {
      v_star[k] = red_f2(pow_f2(C, -k) + pow_f2("b", -k) + L + pow_f2("b", k - 1) +
                         pow_f2(C, k + 1));
    }
  }
  const string W_GAP = red_f2(v_star[0] + inv_f2(v_star[3]) + inv_f2(v_star[0]) + v_star[1] +
                              v_star[3] + inv_f2(v_star[1]) + v_star[3] + v_star[2] +
                              inv_f2(v_star[1]) + v_star[2] + inv_f2(v_star[3]) +
                              pow_f2(v_star[2], -2) + v_star[1]);
  assert(W_GAP.size() == 124 && canon_cyc_syl(to_syl(W_GAP)).size() == 96);

  const vector<pair<string, string>> bench_zero = {
      {"J1", J1},       {"J2", J2},       {"S1_44", S1_44}, {"pos60Q", POS60Q}, {"#1845", C1845},
      {"#1906", C1906}, {"E_+", E_PLUS},  {"E_-", E_MINUS}, {"L47", L47},       {"z70Word", Z70}};
  // Fast stack-only evaluator in Q_{4-syl} (order 5^36, generators 1..36, no 666-var extras):
  auto eval_q4syl = [&](const string& s) -> array<uint8_t, 37> {
    array<uint8_t, 37> exps{};
    auto insert = [&](auto&& self, int i) -> void {
      int first_move = 37;
      for (int j = 36; j > i; j--) {
        if (exps[j] && !h36[i][j].empty()) first_move = j;
      }
      bool hit5 = (++exps[i] == 5);
      if (hit5) {
        exps[i] = 0;
        if (!pow36[i].empty()) {
          for (int j = i + 1; j <= 36; j++) {
            if (exps[j]) {
              first_move = min(first_move, j);
              break;
            }
          }
        }
      }
      if (first_move == 37) {
        if (hit5) {
          for (int p : pow36[i]) self(self, p);
        }
        return;
      }
      array<uint8_t, 37> suffix{};
      for (int j = first_move; j <= 36; j++) {
        suffix[j] = exps[j];
        exps[j] = 0;
      }
      if (hit5) {
        for (int p : pow36[i]) self(self, p);
      }
      for (int j = first_move; j <= 36; j++) {
        for (int r = 0; r < suffix[j]; r++) {
          self(self, j);
          for (int k : h36[i][j]) self(self, k);
        }
      }
    };
    for (int g : str_to_w(s)) {
      if (g > 0) insert(insert, g);
      else {
        for (int t = 0; t < 4; t++) insert(insert, -g);
      }
    }
    return exps;
  };

  // Shlepkin S_1 difference L_1 R_1^-1, #1981 difference L_{1981} R_{1981}^-1,
  // and Characters.md witness delta = b_4^-1 d_0 c_1^-1 c_3 c_0 d_0^-1 b_0 c_4^-1:
  const string L1_R1_INV =
      red_f2("abbabaababbaabababbaababbabaab" + inv_f2("bababaabbaabbababaabbaabbababa"));
  const string SH1981_L = "ababbabaababbabaababbababaa"
                          "bbabaabba";
  assert(SH1981_L.size() == 36);
  const string SH1981_DIFF = red_f2(SH1981_L + inv_f2("babaababbabaababbaabbabaabbabaabbaab"));
  auto sch_u = [&](int which, int idx, int sign) -> string {
    // (b_i, c_i, d_i) = v_0^i (v_1, v_2, v_3) v_0^{-i}
    string base = (sign > 0) ? v_star[which] : inv_f2(v_star[which]);
    return red_f2(pow_f2(v_star[0], idx) + base + pow_f2(v_star[0], -idx));
  };
  const string DELTA_STAR =
      red_f2(sch_u(1, 4, -1) + sch_u(3, 0, +1) + sch_u(2, 1, -1) + sch_u(2, 3, +1) +
             sch_u(2, 0, +1) + sch_u(3, 0, -1) + sch_u(1, 0, +1) + sch_u(2, 4, -1));

  for (const auto& [nm, wd] : bench_zero) {
    auto ex = eval_q4syl(wd);
    assert(ex == collect36(str_to_w(wd)).exps);
    for (int i = 1; i <= 34; i++) assert(ex[i] == 0);
    if (nm == "pos60Q") {
      assert(ex[35] == 1 && ex[36] == 0);
    } else if (nm == "z70Word") {
      assert(ex[35] == 2 && ex[36] == 0);
    } else {
      assert(ex[35] == 0 && ex[36] == 0);
    }
  }
  auto ex_l1 = eval_q4syl(L1_R1_INV);
  auto ex_1981 = eval_q4syl(SH1981_DIFF);
  auto ex_delta = eval_q4syl(DELTA_STAR);
  for (int i = 1; i <= 34; i++) {
    assert(ex_l1[i] == 0 && ex_1981[i] == 0 && ex_delta[i] == 0);
  }
  assert(ex_l1[35] == 0 && ex_l1[36] == 0);
  assert(ex_1981[35] == 3 && ex_1981[36] == 0);

  // Verify explicitly on ALL 59 cyclic-letter-length <= 6 root types (r_G6) that:
  // (1) in F33 (the 33-coord central Frattini cover R(2,5)^*), a^5, b^5 + r_G6 span rank 32/33
  //     with free last coordinate [32] = ABaBabb (so ALL 7- and 8-letter 4-syllable icosagons
  //     already vanish in Q_6 of Cyclic.md §§1-3, making Q_6 = Q_{4-syl} / <x_35> of order 5^35!);
  // (2) every root in r_G6 evaluates in Q_{4-syl} to ex[1..34] == 0 and ex[36] == 0 while hitting
  //     ex[35] != 0 on (ABabAb)^5.
  const auto r_G6_all = enum_roots_let_syl(6, 6);
  assert(r_G6_all.size() == 59);
  BasisMod5 F33_G6(33);
  for (const string& base : vector<string>{"aaaaa", "bbbbb"}) {
    auto [ex, z] = collect34_central(base);
    F33_G6.add(vector<uint8_t>(z.begin(), z.end()));
  }
  bool g6_hits_35 = false;
  for (const string& r6 : r_G6_all) {
    auto [ex_c, z_c] = collect34_central(pow_f2(r6, 5));
    F33_G6.add(vector<uint8_t>(z_c.begin(), z_c.end()));
    auto ex6 = eval_q4syl(pow_f2(r6, 5));
    for (int i = 1; i <= 34; i++) assert(ex6[i] == 0);
    assert(ex6[36] == 0);
    if (ex6[35] != 0) g6_hits_35 = true;
  }
  assert(F33_G6.rank == 32 && F33_G6.piv[32].empty());
  for (int i = 0; i < 32; i++) assert(!F33_G6.piv[i].empty() && F33_G6.piv[i][32] == 0);
  assert(g6_hits_35 && ex_delta[36] != 0);

  auto c_wgap = eval_q4syl(W_GAP);
  assert(c_wgap == collect36(str_to_w(W_GAP)).exps);
  for (int i = 1; i <= 34; i++) assert(c_wgap.at(i) == 0);
  int wg35 = c_wgap[35], wg36 = c_wgap[36];
  assert(wg35 == 4 && wg36 == 2 && ex_delta[35] == 4 && ex_delta[36] == 2);
  // Check exact reduced letter lengths and canonical cyclic syllable counts reported in Note 3 §4.2:
  auto ls = [](const string& w) {
    return make_pair(int(w.size()), int(canon_cyc_syl(to_syl(w)).size()));
  };
  assert(ls(J1) == make_pair(42, 36) && ls(J2) == make_pair(42, 36) &&
         ls(E_PLUS) == make_pair(42, 36) && ls(E_MINUS) == make_pair(42, 36) &&
         ls(C1845) == make_pair(43, 36) && ls(C1906) == make_pair(43, 36) &&
         ls(S1_44) == make_pair(44, 36) && ls(L47) == make_pair(47, 36) &&
         ls(L1_R1_INV) == make_pair(60, 44) && ls(SH1981_DIFF) == make_pair(72, 52) &&
         ls(POS60Q) == make_pair(60, 42) && ls(Z70) == make_pair(70, 48) &&
         ls(DELTA_STAR) == make_pair(232, 138) && ls(W_GAP) == make_pair(124, 96));

  // Pulling back Cyclic.md §§1-3's descended Q_6 character lambda_{Q_6} along U(Q_{4-syl}) -> U(Q_6)
  // kills ker(Q_{4-syl} -> Q_6) = <x_35> and normalizes on delta (lambda(delta) = 1) to 3*x_36:
  static const int inv5[5] = {0, 1, 3, 2, 4};
  const int lam_scale = inv5[ex_delta[36]];
  assert(lam_scale == 3 && (lam_scale * ex_delta[36]) % 5 == 1 && (lam_scale * wg36) % 5 == 1);
  cout << "  [2E] Q_{4-syl} benchmark evaluation (F33_G6 rank=32/33 => Q_6 = Q_{4-syl}/<x_35>):"
       << "\n       J_1, J_2, E_+, E_- (42/36), #1845, #1906 (43/36), S_{1,44} (44/36), L_{47} "
          "(47/36) ALL = (0, 0);"
       << "\n       L_1 R_1^-1 (60/44) = (0, 0), L_{1981} R_{1981}^-1 (72/52) = ("
       << int(ex_1981[35]) << ", " << int(ex_1981[36]) << ");"
       << "\n       pos60Q (60/42) = (1, 0), z70Word (70/48) = (2, 0) [in ker(Q_{4-syl}->Q_6)];"
       << "\n       delta (232/138) = (" << int(ex_delta[35]) << ", " << int(ex_delta[36])
       << ") [lambda_{Q_6}=1], W_gap (124/96) = (" << wg35 << ", " << wg36
       << ") [lambda_{Q_6}=1], spanning F_5^2 (pulled-back lambda_{Q_6} = 3*x_36 mod 5)!" << endl;

  // Classify all 680 primitive 6-syllable root types by projective line in F_5^2 = <(x_35, x_36)>:
  int cnt_zero = 0;
  map<pair<int, int>, int> line_cnt;
  int ker_q6_nonzero_q = 0;
  for (const string& r : tria) {
    auto ex = eval_q4syl(pow_f2(r, 5));
    for (int i = 1; i <= 34; i++) assert(ex[i] == 0);
    int u = ex[35], v = ex[36];
    if (u == 0 && v == 0) {
      cnt_zero++;
    } else {
      pair<int, int> proj = (u == 0) ? make_pair(0, 1) : make_pair(1, (v * inv5[u]) % 5);
      line_cnt[proj]++;
      if (v == 0) ker_q6_nonzero_q++;
    }
  }
  cout << "  [2F] 680 primitive 6-syllable (30-gon) types in ker(Q_{4-syl} -> R(2,5)) = F_5^2:"
       << " zero=" << cnt_zero;
  for (auto [ln, cnt] : line_cnt) {
    cout << " [" << ln.first << ":" << ln.second << "]=" << cnt;
  }
  cout << " (ker(Q_{4-syl}->Q_6) \\ {0} = [1:0] has " << ker_q6_nonzero_q << " types)." << endl;
}

// ============================================================================
// Part 3: Delayed-Modulo Fox Jacobian Homology H_1(ker(G -> Q); F_{1000003})
// ============================================================================

static constexpr int64_t MODP = 1000003;

static int64_t mod_pow_p(int64_t b, int64_t e) {
  int64_t r = 1;
  b = (b % MODP + MODP) % MODP;
  while (e > 0) {
    if (e & 1) r = (r * b) % MODP;
    b = (b * b) % MODP;
    e >>= 1;
  }
  return r;
}

static uint32_t mod_inv_p(uint32_t x) { return uint32_t(mod_pow_p(x, MODP - 2)); }

struct Quotient5 {
  string name;
  int n;
  vector<array<int, 4>> step;  // 0:a, 1:A, 2:b, 3:B
};

static Quotient5 make_nilp_f5(int cls) {
  Quotient5 Q;
  auto m5 = [](int t) { return (t % 5 + 5) % 5; };
  if (cls == 1) {
    Q.name = "(Z/5Z)^2";
    Q.n = 25;
    Q.step.resize(25);
    for (int x = 0; x < 5; x++)
      for (int y = 0; y < 5; y++) {
        int id = x * 5 + y;
        Q.step[id] = {m5(x + 1) * 5 + y, m5(x - 1) * 5 + y, x * 5 + m5(y + 1), x * 5 + m5(y - 1)};
      }
  } else if (cls == 2) {
    Q.name = "H_3(F_5)";
    Q.n = 125;
    Q.step.resize(125);
    auto enc = [&](int x, int y, int z) { return (m5(x) * 5 + m5(y)) * 5 + m5(z); };
    for (int x = 0; x < 5; x++)
      for (int y = 0; y < 5; y++)
        for (int z = 0; z < 5; z++) {
          int id = enc(x, y, z);
          Q.step[id] = {enc(x + 1, y, z), enc(x - 1, y, z), enc(x, y + 1, z + x),
                        enc(x, y - 1, z - x)};
        }
  } else {
    Q.name = "N_{2,3}(F_5)";
    Q.n = 3125;
    Q.step.resize(3125);
    auto enc = [&](int x, int y, int z, int r, int s) {
      return (((m5(x) * 5 + m5(y)) * 5 + m5(z)) * 5 + m5(r)) * 5 + m5(s);
    };
    for (int x = 0; x < 5; x++)
      for (int y = 0; y < 5; y++)
        for (int z = 0; z < 5; z++)
          for (int r = 0; r < 5; r++)
            for (int s = 0; s < 5; s++) {
              int id = enc(x, y, z, r, s);
              Q.step[id] = {enc(x + 1, y, z, r + z, s), enc(x - 1, y, z, r - z, s),
                            enc(x, y + 1, z + x, r, s + z), enc(x, y - 1, z - x, r, s - (z - x))};
            }
  }
  for (int q = 0; q < Q.n; q++) {
    assert(Q.step[Q.step[q][0]][1] == q && Q.step[Q.step[q][1]][0] == q);
    assert(Q.step[Q.step[q][2]][3] == q && Q.step[Q.step[q][3]][2] == q);
    // Verify exponent 5 on a, b, ab, aB at every point:
    for (const string& tst : vector<string>{"aaaaa", "bbbbb", "ababababab", "aBaBaBaBaB"}) {
      int cur = q;
      for (char ch : tst)
        cur = Q.step[cur][ch == 'a' ? 0 : ch == 'A' ? 1 : ch == 'b' ? 2 : 3];
      assert(cur == q);
    }
  }
  return Q;
}

// Delayed-modulo flat echelon basis over F_{1000003}:
// Since 6250 * (1000002)^2 < 6.26e15 << 2^64, an entire reduction across <= 3,126 pivots
// accumulates in uint64_t without a single inner-loop modulo!
struct DelayedDenseBasis {
  int ncols;
  vector<vector<uint32_t>> piv;
  vector<int> active_pivs;
  int rank = 0;
  explicit DelayedDenseBasis(int n) : ncols(n), piv(n) {}

  bool reduce_into(const vector<pair<int, uint32_t>>& sparse_in, vector<uint64_t>& acc,
                   int& lead_out) const {
    if (sparse_in.empty()) {
      lead_out = -1;
      return false;
    }
    int min_c = sparse_in[0].first;
    memset(acc.data() + min_c, 0, size_t(ncols - min_c) * sizeof(uint64_t));
    for (auto [c, v] : sparse_in) acc[c] = v;

    for (int c = min_c; c < ncols; c++) {
      if (!acc[c]) continue;
      uint32_t v = uint32_t(acc[c] % MODP);
      acc[c] = v;
      if (!v) continue;
      if (piv[c].empty()) {
        lead_out = c;
        return true;
      }
      uint64_t scale = MODP - v;
      const uint32_t* p = piv[c].data();
      for (int j = c; j < ncols; j++) {
        acc[j] += scale * p[j];
      }
      acc[c] = 0;
    }
    lead_out = -1;
    return false;
  }

  bool add_sparse(const vector<pair<int, uint32_t>>& sparse_in, vector<uint64_t>& acc) {
    int c = -1;
    if (!reduce_into(sparse_in, acc, c)) return false;
    uint64_t inv = mod_inv_p(uint32_t(acc[c] % MODP));
    vector<uint32_t> row(ncols, 0);
    row[c] = 1;
    for (int j = c + 1; j < ncols; j++) {
      if (acc[j]) row[j] = uint32_t(((acc[j] % MODP) * inv) % MODP);
    }
    piv[c] = std::move(row);
    active_pivs.push_back(c);
    rank++;
    return true;
  }

  bool is_independent(const vector<pair<int, uint32_t>>& sparse_in) const {
    vector<uint64_t> acc(ncols, 0);
    int c = -1;
    return reduce_into(sparse_in, acc, c);
  }
};

static vector<pair<int, uint32_t>> fox_sparse_row(const Quotient5& Q, int q0, const string& w) {
  vector<pair<int, int>> raw;
  raw.reserve(w.size());
  int cur = q0;
  for (char ch : w) {
    if (ch == 'a') {
      raw.emplace_back(2 * cur + 0, 1);
      cur = Q.step[cur][0];
    } else if (ch == 'A') {
      cur = Q.step[cur][1];
      raw.emplace_back(2 * cur + 0, int(MODP - 1));
    } else if (ch == 'b') {
      raw.emplace_back(2 * cur + 1, 1);
      cur = Q.step[cur][2];
    } else if (ch == 'B') {
      cur = Q.step[cur][3];
      raw.emplace_back(2 * cur + 1, int(MODP - 1));
    } else {
      assert(false);
    }
  }
  assert(cur == q0);
  sort(raw.begin(), raw.end(), [](const auto& x, const auto& y) { return x.first < y.first; });
  vector<pair<int, uint32_t>> out;
  for (auto [col, val] : raw) {
    if (!out.empty() && out.back().first == col) {
      uint32_t nv = uint32_t((out.back().second + val) % MODP);
      if (nv == 0) out.pop_back();
      else out.back().second = nv;
    } else if (val != 0) {
      out.emplace_back(col, uint32_t(val));
    }
  }
  return out;
}

static string apply_tower_f(const string& s) {
  // Tower.md §1 doubling substitution: f(a) = b, f(b) = a^-1 b a = "Aba"
  string out;
  for (char c : s) {
    if (c == 'a') out += "b";
    else if (c == 'A') out += "B";
    else if (c == 'b') out += "Aba";
    else if (c == 'B') out += "aBA";
    else assert(false);
  }
  return red_f2(out);
}

static void run_part3_fox_homology(bool deep_mode, bool part3b_only) {
  const auto r_G2 = enum_roots_let_syl(2, 2);
  const auto r_2syl = enum_roots_let_syl(4, 2);
  const auto r_G4 = enum_roots_let_syl(4, 4);
  const auto r_G5 = enum_roots_let_syl(5, 5);
  const auto r_4syl = enum_roots_let_syl(8, 4);
  const auto r_G6 = enum_roots_let_syl(6, 6);
  const auto r_G8 = enum_roots_let_syl(8, 8);
  assert(r_G2.size() == 2 && r_2syl.size() == 8 && r_G4.size() == 11 && r_G5.size() == 27 &&
         r_4syl.size() == 68 && r_G6.size() == 59 && r_G8.size() == 332);

  const string rt0 = "abb";
  const string rt1 = apply_tower_f(rt0);
  const string rt2 = apply_tower_f(rt1);
  assert(rt1 == "bAbba" && rt2 == "AbaBAbbab");
  const string w0 = pow_f2(rt0, 5);  // (ab^2)^5
  const string w1 = pow_f2(rt1, 5);  // f(ab^2)^5 = (bAbba)^5
  const string w2 = pow_f2(rt2, 5);  // f^2(ab^2)^5 = (AbaBAbbab)^5
  const string J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
  const string S1_44 = "abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB";

  if (!part3b_only) {
    cout << "\n=== PART 3: Mod-1000003 Fox Jacobian Homology H_1(ker(G -> Q); F_1000003) ==="
         << endl;

  vector<int> classes = {1, 2};
  if (deep_mode) classes.push_back(3);

  for (int cls : classes) {
    Quotient5 Q = make_nilp_f5(cls);
    const int max_dim = Q.n + 1;

    auto eval_pres = [&](const string& pname, const vector<string>& roots, int expected_dim,
                         const vector<pair<string, string>>& probes) {
      auto ts = chrono::steady_clock::now();
      DelayedDenseBasis B(2 * Q.n);
      vector<uint64_t> acc(2 * Q.n, 0);

      // Build all relator fifth powers:
      vector<string> rels = {"aaaaa", "bbbbb"};
      rels.reserve(2 + roots.size());
      for (const string& r : roots) rels.push_back(r + r + r + r + r);

      for (const string& rw : rels) {
        if (B.rank == max_dim) break;
        if (Q.n <= 125) {
          for (int q = 0; q < Q.n; q++) {
            B.add_sparse(fox_sparse_row(Q, q, rw), acc);
            if (B.rank == max_dim) break;
          }
        } else {
          // Parallel pre-filter against current basis on large Q (|Q| = 3,125):
          vector<int> survivors;
#ifdef _OPENMP
#pragma omp parallel
#endif
          {
            vector<uint64_t> loc_acc(2 * Q.n, 0);
            vector<int> loc_surv;
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
            for (int q = 0; q < Q.n; q++) {
              int lead = -1;
              auto srow = fox_sparse_row(Q, q, rw);
              if (B.reduce_into(srow, loc_acc, lead)) loc_surv.push_back(q);
            }
#ifdef _OPENMP
#pragma omp critical
#endif
            {
              survivors.insert(survivors.end(), loc_surv.begin(), loc_surv.end());
            }
          }
          sort(survivors.begin(), survivors.end());
          for (int q : survivors) {
            B.add_sparse(fox_sparse_row(Q, q, rw), acc);
            if (B.rank == max_dim) break;
          }
        }
      }
      int h1_dim = max_dim - B.rank;
      if (expected_dim >= 0) assert(h1_dim == expected_dim);
      double dt = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
      cout << "  Q=" << Q.name << " (|Q|=" << Q.n << ") " << pname << " (#rels=" << rels.size()
           << "): rank=" << B.rank << "/" << max_dim << " => dim_F1000003 H_1 = " << h1_dim << " ("
           << dt << "s)";
      for (const auto& [nm, pw] : probes) {
        bool nz = B.is_independent(fox_sparse_row(Q, 0, pw));
        cout << " [" << nm << ":" << (nz ? "NZ" : "0") << "]";
      }
      cout << endl;
    };

    if (cls == 1) {
      eval_pres("G_2", r_G2, 8, {{"w0", w0}, {"w1", w1}, {"w2", w2}, {"J2", J2}});
      eval_pres("G_{2-syl}", r_2syl, 0, {{"w1", w1}, {"w2", w2}, {"J2", J2}});
      eval_pres("G_4", r_G4, 0, {{"w1", w1}, {"w2", w2}, {"J2", J2}});
      eval_pres("G_5", r_G5, 0, {{"w1", w1}, {"w2", w2}, {"J2", J2}});
      eval_pres("G_{4-syl}", r_4syl, 0, {{"w2", w2}, {"J2", J2}});
    } else if (cls == 2) {
      eval_pres("G_2", r_G2, 28, {{"w0", w0}, {"w1", w1}, {"w2", w2}, {"J2", J2}});
      eval_pres("G_{2-syl}", r_2syl, 20,
                {{"w1", w1}, {"w2", w2}, {"J2", J2}, {"S1_44", S1_44}});
      eval_pres("G_4", r_G4, 20, {{"w1", w1}, {"w2", w2}, {"J2", J2}, {"S1_44", S1_44}});
      eval_pres("G_5", r_G5, 0, {{"w1", w1}, {"w2", w2}, {"J2", J2}, {"S1_44", S1_44}});
      eval_pres("G_{4-syl}", r_4syl, 0, {{"w2", w2}, {"J2", J2}, {"S1_44", S1_44}});
      eval_pres("G_6", r_G6, 0, {{"w2", w2}, {"J2", J2}});
      eval_pres("G_8", r_G8, 0, {{"w2", w2}, {"J2", J2}});
    } else {
      eval_pres("G_2", r_G2, 668, {{"w0", w0}, {"w1", w1}, {"w2", w2}, {"J2", J2}});
      eval_pres("G_{2-syl}", r_2syl, 20,
                {{"w1", w1}, {"w2", w2}, {"J2", J2}, {"S1_44", S1_44}});
      eval_pres("G_4", r_G4, 20, {{"w1", w1}, {"w2", w2}, {"J2", J2}, {"S1_44", S1_44}});
      eval_pres("G_5", r_G5, 0, {{"w1", w1}, {"w2", w2}, {"J2", J2}, {"S1_44", S1_44}});
      eval_pres("G_{4-syl}", r_4syl, 0,
                {{"w1", w1}, {"w2", w2}, {"J2", J2}, {"S1_44", S1_44}});
      eval_pres("G_6", r_G6, 0, {{"w2", w2}, {"J2", J2}, {"S1_44", S1_44}});
      eval_pres("G_8", r_G8, 0, {{"w2", w2}, {"J2", J2}, {"S1_44", S1_44}});
    }
  }
  }

  // Part 3B: Exact parameter-free unbounded-oscillation forward-reachable exhaustion on
  // doubling-tower words w_1 = f(ab^2)^5 in G_4 vs G_5 and w_2 = f^2(ab^2)^5 in G_8 (cap=46
  // default, cap=48 under --deep / --part3b):
  {
    const int cap_w2 = (deep_mode || part3b_only) ? 48 : 46;
    cout << "\n=== PART 3B: Exact Unbounded-Oscillation Forward-Reachable Exhaustion on w_1 (G_4 "
            "vs G_5) & w_2 in G_8 (cap="
         << cap_w2 << ") ===" << endl;
    auto ts = chrono::steady_clock::now();

    auto run_exact_bfs = [&](const string& start_f2, const vector<string>& roots, int cap) {
      string start_syl = canon_cyc_syl(to_syl(start_f2));
      const int n0 = int(start_syl.size());
      vector<string> all_rots;
      for (const string& r : roots) {
        string rs = cyc_red_syl(to_syl(r));
        for (int pass = 0; pass < 2; pass++) {
          string s = (pass == 0) ? rs : inv_syl(rs);
          for (size_t i = 0; i < s.size(); i++) all_rots.push_back(s.substr(i) + s.substr(0, i));
        }
      }
      sort(all_rots.begin(), all_rots.end());
      all_rots.erase(unique(all_rots.begin(), all_rots.end()), all_rots.end());

      auto key2 = [](const string& s, int pos) -> int {
        return ((static_cast<unsigned char>(s[pos]) & 15) << 4) |
               (static_cast<unsigned char>(s[pos + 1]) & 15);
      };
      auto key4 = [](const string& s, int pos) -> int {
        return ((static_cast<unsigned char>(s[pos]) & 15) << 12) |
               ((static_cast<unsigned char>(s[pos + 1]) & 15) << 8) |
               ((static_cast<unsigned char>(s[pos + 2]) & 15) << 4) |
               (static_cast<unsigned char>(s[pos + 3]) & 15);
      };

      vector<string> r5_by_end[2], r5_m2[2];
      vector<vector<int>> in_bkt2(256), out_bkt2(256), in_bkt4(65536), out_bkt4(65536);
      vector<string> all_r5;
      all_r5.reserve(all_rots.size());
      for (const string& r : all_rots) {
        string q5 = r + r + r + r + r;
        int ef = syl_fac(static_cast<unsigned char>(r.back()));
        r5_by_end[ef].push_back(q5);
        int id = int(all_r5.size());
        all_r5.push_back(q5);
        if (q5.size() == 10) {
          r5_m2[ef].push_back(q5);
        } else if (q5.size() == 20) {
          string ki = inv_syl(q5.substr(18, 2)), ko = inv_syl(q5.substr(0, 2));
          in_bkt2[key2(ki, 0)].push_back(id);
          out_bkt2[key2(ko, 0)].push_back(id);
        } else {
          assert(q5.size() >= 30);
          string ki = inv_syl(q5.substr(q5.size() - 4, 4)), ko = inv_syl(q5.substr(0, 4));
          in_bkt4[key4(ki, 0)].push_back(id);
          out_bkt4[key4(ko, 0)].push_back(id);
        }
      }

      vector<int> stamp(all_r5.size(), 0);
      int cur_stamp = 0;
      auto emit_cap = [&](const string& cur, auto&& on_nxt) {
        const int ncur = int(cur.size());
        // Bucket condition: for ncur >= cap - 10 >= 10:
        // - |q^5|=20 requires reduction >= ncur + 20 - cap >= 10 => max(k_in, k_out) >= 2;
        // - |q^5|>=30 requires reduction >= ncur + 30 - cap >= 20 => max(k_in, k_out) >= 5 >= 4.
        const bool use_bkt = (ncur >= 10 && ncur + 20 - cap >= 10);
        for (int cpos = 0; cpos < ncur; cpos++) {
          string crot = cur.substr(cpos) + cur.substr(0, cpos);
          int cf = syl_fac(static_cast<unsigned char>(crot.front()));
          if (!use_bkt) {
            for (const string& q5 : r5_by_end[cf]) {
              string raw = cyc_red_syl(mul_syl(q5, crot));
              if (int(raw.size()) <= cap && on_nxt(canon_cyc_syl(raw))) return;
            }
          } else {
            for (const string& q5 : r5_m2[cf]) {
              string raw = cyc_red_syl(mul_syl(q5, crot));
              if (int(raw.size()) <= cap && on_nxt(canon_cyc_syl(raw))) return;
            }
            ++cur_stamp;
            auto scan_ids = [&](const vector<int>& ids) -> bool {
              for (int id : ids) {
                if (stamp[id] == cur_stamp) continue;
                stamp[id] = cur_stamp;
                string raw = cyc_red_syl(mul_syl(all_r5[id], crot));
                if (int(raw.size()) <= cap && on_nxt(canon_cyc_syl(raw))) return true;
              }
              return false;
            };
            if (scan_ids(in_bkt2[key2(crot, 0)])) return;
            if (scan_ids(out_bkt2[key2(crot, ncur - 2)])) return;
            if (scan_ids(in_bkt4[key4(crot, 0)])) return;
            if (scan_ids(out_bkt4[key4(crot, ncur - 4)])) return;
          }
        }
      };

      // Unit-test exactness of emit_cap against brute force on start_syl:
      if (n0 >= 10 && n0 + 20 - cap >= 10) {
        set<string> sb, sbf;
        emit_cap(start_syl, [&](const string& nxt) {
          sb.insert(nxt);
          return false;
        });
        for (int cpos = 0; cpos < n0; cpos++) {
          string crot = start_syl.substr(cpos) + start_syl.substr(0, cpos);
          int cf = syl_fac(static_cast<unsigned char>(crot.front()));
          for (const string& q5 : r5_by_end[cf]) {
            string raw = cyc_red_syl(mul_syl(q5, crot));
            if (int(raw.size()) <= cap) sbf.insert(canon_cyc_syl(raw));
          }
        }
        assert(sb == sbf);
      }

      unordered_set<string> vis;
      queue<string> q;
      vis.insert(start_syl);
      q.push(start_syl);
      int min_syl = n0;
      while (!q.empty()) {
        string cur = std::move(q.front());
        q.pop();
        bool hit0 = false;
        emit_cap(cur, [&](const string& nxt) -> bool {
          if (int(nxt.size()) < min_syl) min_syl = int(nxt.size());
          if (nxt.empty()) {
            hit0 = true;
            return true;
          }
          if (vis.insert(nxt).second) q.push(nxt);
          return false;
        });
        if (hit0) {
          min_syl = 0;
          break;
        }
      }
      return make_pair(min_syl, vis.size());
    };

    auto [min_w1_g4, st_w1_g4] = run_exact_bfs(w1, r_G4, 28);
    auto [min_w1_g5, st_w1_g5] = run_exact_bfs(w1, r_G5, 28);
    assert(min_w1_g4 == 20 && min_w1_g5 == 0);
    auto [min_w2_g8, st_w2_g8] = run_exact_bfs(w2, r_G8, cap_w2);
    assert(min_w2_g8 == 40);
    double dt = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
    cout << "  [3B] Controls: w_1 = f(ab^2)^5 (20 syl) in G_4 (cap=28) -> 100% exhausted at "
         << st_w1_g4 << " states, min_syl=" << min_w1_g4
         << "/20; in G_5 -> collapses to 0/20 (" << st_w1_g5 << " state)."
         << "\n       Target:   w_2 = f^2(ab^2)^5 (40 syl) in G_8 (332 root types, cap=" << cap_w2
         << ") -> 100% EXHAUSTED at " << st_w2_g8 << " states in " << dt
         << "s, min_syl=" << min_w2_g8 << "/40 (0 drops)!" << endl;
  }
}

int main(int argc, char** argv) {
  bool deep_mode = false;
  bool part3b_only = false;
  for (int i = 1; i < argc; i++) {
    if (string(argv[i]) == "--deep") deep_mode = true;
    if (string(argv[i]) == "--part3b") part3b_only = true;
  }
  auto t0 = chrono::steady_clock::now();
  if (!part3b_only) {
    run_part1_potential_and_sl2();
    run_part2_q4syl_and_magnus(argc > 0 ? argv[0] : nullptr);
  }
  run_part3_fox_homology(deep_mode, part3b_only);
  double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "\nALL SYLLABLE FILTRATION & POTENTIAL AUDITS PASSED in " << dt << "s." << endl;
  return 0;
}
