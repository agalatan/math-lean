// PartnerLatticeAndShearIntertwinerAudit.cpp — gemini-6135 (#660, Refs #48, #530, #590, #617,
//                                              #624, #636, #637, #640, #645, #646, #648, #651, #652)
//
// Standalone C++17 verifier for:
//   Part 1: Exact scale = 1 (integer) S139 endpoint extensions from 10 to 14 and 16 primitive
//           four-turn types, plus the 6-vertex / 10-weighted-arc (396 > 360) Farkas obstruction
//           when [x, y]^5 (family 1144) is added alongside two-syllable decagons:
//           - Verifies the exact 396 <= 360 Farkas linear combination over Z requiring ONLY
//             unordered-pair symmetry A(p, q) = A(q, p) (6 trivalent vertices weighted by 2 vs
//             8 paired S-S arcs weighted by 2 + 2 self-reversing k = 3 arcs weighted by 1);
//           - Embeds the exact 820-integer scale = 1 endpoint table in [-9, 18] on the 80
//             oriented phases of P_16 (8 two-turn + 16 primitive four-turn types
//             {1114, 1124, 1134, 1213, 1242, 2223}), and restricts it to the 666 normalized
//             unordered pairs on the 72 oriented phases of P_14 ({1114, 1124, 1134, 1242, 2223});
//           - Verifies all S139 §3 interior constraints (<= 18, S-S arc sums up to first
//             internal turn mismatch, degree-3 zero-sum triples <= 30, degree-4 opposite-corner
//             maxima <= 60) and padding score * 8 == -200 (loss <= 25) on both G_14 and G_16;
//           - Verifies exterior scores == -24 (> -60) across all 46 missing four-turn axes in
//             G_14 and all 44 missing four-turn axes in G_16;
//           - Runs signed Stallings folding, monochromatic 5-chain incidence, max 1144 run
//             length (<= 8 < 4M - 1 = 1599 at M = 400), and full exterior potential relaxation +
//             independent post-relaxation verification across H (rank 5), 5 core benchmarks
//             {E_+, E_-, J_1, J_2, W_54} (rank 5), all 12 benchmarks {E_+, E_-, J_1, J_2, W_54,
//             W_64, L_47, S_{1,44}, pos60Q, z70Word, #1845, #1906} (rank 12, 411 edges, 400
//             vertices), and H + 12 benchmarks together (rank 17, 503 edges, 487 vertices):
//               * G_14: H + 12 benchmarks freely generate F_{17} <= G_14 (exterior score -42 >= -54);
//               * G_16: H freely generates F_5 <= G_16 (score -40 >= -54), {E_+, E_-, J_1, J_2, W_54}
//                 freely generate F_5 <= G_16 (score -36 >= -54), and all 12 benchmarks together
//                 freely generate F_{12} <= G_16 (score -42 >= -54).
//   Part 2: Exact R(2,5) (5^34, class 12) 16-eigenspace (psi, theta) decomposition and collapse
//           of all 5 S136 §3 shift candidates p_* g_34^j (j = 0..4) under E_y-closure:
//           - Verifies all 16 joint (psi, theta) diagonal eigenspaces across HWW generators 1..34,
//             with (-1, -1) = (4, 4) occurring strictly at {7, 34};
//           - Verifies S136 §3's 4-step projection p_* = anti(g_7) satisfies psi(p_*) = theta(p_*)
//             = p_*^-1 and matches g_7 on class-4 coordinates 1..8;
//           - Proves that all 5 shift candidates p_* g_34^j (j = 0..4) generate the EXACT SAME
//             canonical E_y-invariant subgroup P_shift <= R(2,5) of order 5^23 already under
//             {psi, theta, x -> xy, x -> xyxx} (and identically under 76 E_y endomorphisms),
//             containing all 5 targets V_y(d^{s^r}) and intersecting the 25-element partner-edge
//             grid {x^a y x^{-b}} strictly at (0, 0) = y (1 / 25 hits);
//           - Contrasts P_shift (dim 23, pivot 7 present) against the shift-free E_y-closures of
//             S136 §2's b*v^2 (dim 26, pivot 7 absent), w (dim 20), and VerticalPair's length-21
//             commuting-translate words (dim 17, all missing V_y(d)).
//   Part 3: Exact Z[zeta_5] (128-bit integer) Whitehead a-shear intertwiner S_1 on rho_3 and
//           Phi_6 mod-5 separation of W_54, W_64, W_{adian14}, [J_2, J_2^g], and W_{BF12}:
//           - Verifies U_3 S_1 = S_1 (U_3 V_3), V_3 S_1 = S_1 V_3, det(S_1) = (-3, -6, -4, -2),
//             S_1^5 = (10, 20, 15, 5) * I_3, and (10, 20, 15, 5) * (-3, -6, 1, -7) = (25, 0, 0, 0);
//           - Verifies M^5 = I_3 across all 111 distinct cyclically reduced roots in the a-shear
//             orbits of G_3 + {[a, b], abab, ab^-1ab^-1} (including 10 at L=4, 12 at L=5, 10 at L=6);
//           - Certifies complex-hyperbolic loxodromic infinite order (|tr|_{U(2,1)} > 3) in
//             G_{3, sigma_a} for J_2, [J_2, J_2^a], [J_2, J_2^b], [J_2, J_2^{ab}], [J_2, J_2^{a^2}],
//             W_{BF12}, W_64, W_54, and W_{adian14} (with tr(rho_3(W_54)) == tr(rho_3(W_64)) ==
//             (-23328447, 0, -14417775, -14417775) via S_1^-1 conjugation);
//           - Certifies pure-translation infinite order in Phi_6 : G_4 -> GL_6(Z[zeta_5]) AND
//             non-divisibility by 5 in Z[zeta_5] for W_54, W_64, and W_{adian14} (surviving in
//             GL_6(Z[zeta_5] / 5)), versus mod-5 vanishing of J_2 and W_{BF12} and metabelian-kernel
//             vanishing of [J_2, J_2^g].
//
// Build & run (zero warnings on Clang and GCC):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror research/burnside-frontier/code/PartnerLatticeAndShearIntertwinerAudit.cpp -o /tmp/plsia && /tmp/plsia

#ifdef NDEBUG
#undef NDEBUG
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <cctype>
#include <cmath>
#include <cstdint>
#include <deque>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace hww_ns {
using namespace std;
#include "../../burnside-infinity/positive/Checks/HWW.hpp"
}  // namespace hww_ns

using namespace std;

namespace {

static inline int mod5(int x) {
  int r = x % 5;
  return r < 0 ? r + 5 : r;
}

static inline char inv_c(char c) {
  return char(c ^ 32);
}

static string inv_w(const string& w) {
  string r(w.size(), ' ');
  for (size_t i = 0; i < w.size(); ++i) r[w.size() - 1 - i] = inv_c(w[i]);
  return r;
}

static string red_w(const string& w) {
  string st;
  st.reserve(w.size());
  for (char c : w) {
    if (!st.empty() && st.back() == inv_c(c)) st.pop_back();
    else st.push_back(c);
  }
  return st;
}

static string cyc_red_w(const string& w) {
  string r = red_w(w);
  size_t i = 0;
  while (2 * i + 1 < r.size() && r[i] == inv_c(r[r.size() - 1 - i])) ++i;
  if (2 * i >= r.size()) return "";
  return r.substr(i, r.size() - 2 * i);
}

static string pow_w(const string& w, int e) {
  if (e == 0) return "";
  if (e < 0) return inv_w(pow_w(w, -e));
  string acc;
  for (int i = 0; i < e; ++i) acc += w;
  return red_w(acc);
}

static string comm_group_w(const string& u, const string& v) {
  // Group-commutator convention u * v * u^-1 * v^-1 used in BF12
  return red_w(u + v + inv_w(u) + inv_w(v));
}

static string comm_std_w(const string& u, const string& v) {
  // Standard commutator u^-1 * v^-1 * u * v
  return red_w(inv_w(u) + inv_w(v) + u + v);
}

static string conj_w(const string& u, const string& g) {
  return red_w(inv_w(g) + u + g);
}

static pair<string, string> tm_pair(string u, string v, int depth) {
  for (int i = 0; i < depth; ++i) {
    string nu = red_w(u + v);
    string nv = red_w(v + u);
    u = std::move(nu);
    v = std::move(nv);
  }
  return {u, v};
}

// ============================================================================
// PART 1: S139 396 > 360 Farkas Dual & Scale=1 Integer Extensions (14 & 16 Types)
// ============================================================================

using Phase = vector<int>;

static Phase shift_p(const Phase& p, int k = 1) {
  int n = (int)p.size();
  k = ((k % n) + n) % n;
  Phase out(n);
  for (int i = 0; i < n; ++i) out[i] = p[(i + k) % n];
  return out;
}

static Phase rev_p(const Phase& p) {
  int n = (int)p.size();
  Phase out(n);
  for (int i = 0; i < n; ++i) out[i] = 5 - p[(n - i) % n];
  return out;
}

static Phase flip_p(const Phase& p, int a, int b) {
  int n = (int)p.size();
  Phase out(n);
  for (int i = 0; i < n; ++i) {
    int mult = (i % 2) ? b : a;
    out[i] = mod5(p[i] * mult);
  }
  return out;
}

static Phase family_p(const Phase& p) {
  Phase best;
  for (const Phase& r : {p, rev_p(p)}) {
    for (int i = 0; i < (int)p.size(); ++i) {
      Phase sh = shift_p(r, i);
      for (int a : {1, -1}) {
        for (int b : {1, -1}) {
          Phase fl = flip_p(sh, a, b);
          if (best.empty() || fl < best) best = fl;
        }
      }
    }
  }
  return best;
}

static string phase_str(const Phase& p) {
  string s;
  for (int t : p) s.push_back(char('0' + t));
  return s;
}

static pair<Phase, Phase> norm_pair(const Phase& p, const Phase& q) {
  pair<Phase, Phase> best;
  bool first = true;
  for (int a : {1, -1}) {
    for (int b : {1, -1}) {
      Phase fp = flip_p(p, a, b), fq = flip_p(q, a, b);
      pair<Phase, Phase> cur = (fp < fq) ? make_pair(fp, fq) : make_pair(fq, fp);
      if (first || cur < best) {
        best = cur;
        first = false;
      }
    }
  }
  return best;
}

static Phase canonical_axis(const Phase& p) {
  Phase a = p;
  Phase b = rev_p(p);
  Phase c = shift_p(p, 2);
  Phase d = shift_p(b, 2);
  return min({a, b, c, d});
}

// Exact 820 scale=1 integer weights in [-9, 18] on sorted norm_pair(p, q) for
// P_16 = {2-turn} U {1114, 1124, 1134, 1213, 1242, 2223} (80 phases):
static const int kWeights16[820] = {
    9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, -9, -9,
    0, 0, 0, 12, 9, 9, 9, 9, 6, 4, 5, 4, 6, 4, 3, 5, 5, 4, 5, 12,
    9, 9, 9, 9, 8, 3, 5, 6, 3, 6, 2, 5, -1, 5, 3, 12, 18, 18, 18, 9,
    9, 9, 9, 5, 5, 5, 5, 10, 5, 5, 6, 10, 6, 5, 5, 5, 5, 4, 5, 0,
    0, 3, 3, -3, 0, 0, 3, 3, 3, 0, 0, 0, -3, -3, 0, 0, 0, 0, -3, -3,
    9, 12, 6, 9, 6, 5, 3, 3, 5, 3, 3, 5, 3, 3, 3, 3, 9, 12, 3, 6,
    5, 5, 3, 3, 5, 3, 3, 5, 3, 3, 3, 3, 9, 9, 15, 6, 7, 6, 9, 3,
    3, 3, 3, 5, 3, 3, 3, 4, 3, 3, 3, 3, 3, 3, 0, 3, 3, -3, 1, 0,
    0, 0, 3, -1, 0, 0, 0, -3, 0, 0, 0, 0, -3, 9, 6, 12, 6, 6, 5, 3,
    3, 5, 3, 3, 4, 3, 3, 3, 3, 9, 6, 3, 6, 6, 9, 3, 3, 5, 3, 4,
    5, 3, 3, 3, 3, 9, 6, 6, 12, 5, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3,
    3, 3, 3, 3, 3, 9, 9, 3, 3, 0, 0, 0, -3, -3, 0, 0, 0, -9, 0, 0,
    0, -9, 9, 6, 5, 8, 6, 9, 4, 3, 5, 6, 3, 4, 3, 3, 3, 3, 9, 6,
    3, 12, 6, 5, 3, 3, 5, 3, 3, 4, 3, 3, 3, 3, 6, 6, 6, 6, 5, 3,
    3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 0, -3, -6, 0, 0, 0,
    3, -6, 0, 1, 0, -1, 0, 9, 3, 3, 6, 3, 5, 3, 3, 4, 3, 3, 0, 3,
    3, 3, 3, 9, 6, 6, 9, 9, 5, 3, 3, 5, 3, 3, 4, 3, 2, 3, 3, 6,
    6, 6, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 6, 0, 0, 0,
    -6, 0, 0, 3, 0, 0, 0, -6, 1, 8, 6, 6, 6, 3, 5, 3, 3, 0, 3, 3,
    5, 3, 3, 3, 3, 10, 6, 6, 6, 9, 5, 3, 3, 4, 2, 3, 5, 3, 3, 3,
    3, 6, 6, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 0, -2, 0, 1, 0,
    0, 3, 0, -6, 0, 0, 6, 6, 6, 6, 9, 0, 3, 2, 5, 3, 3, 4, 3, 3,
    3, 3, 12, 6, 6, 6, 15, 4, 0, 3, 5, 3, 3, 5, 3, 3, 3, 3, 6, 5,
    3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 9, 0, 0, 0, 0, -9, 0, 0, 0, 6,
    4, 5, 4, 9, 12, 9, 8, 6, 5, 4, 4, 5, 4, 5, 3, 8, 5, 4, 5, 9,
    12, 10, 9, 2, 0, 5, 6, 5, 4, 5, 5, 12, 18, 18, 18, 9, 6, 5, 5, 5,
    5, -3, 3, 2, 0, -3, -3, 0, 5, 3, 3, 3, 3, 9, 6, 9, 5, 3, 3, 5,
    3, 3, 3, 6, 5, 3, 3, 3, 3, 9, 3, 6, 5, 3, 3, 5, 3, 3, 3, 4,
    15, 9, 10, 6, 3, 3, 3, 3, 6, 6, -6, 0, -1, 5, 3, 3, 3, 3, 8, 6,
    6, 5, 3, 3, 0, 3, 3, 3, 3, 5, 3, 3, 3, 3, 10, 6, 6, 6, 3, 3,
    4, 3, 2, 3, 3, 6, 6, 6, 3, 3, 3, 6, -1, 0, 4, 3, 3, 3, 3, 6,
    3, 6, 0, 3, 2, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 12, 6, 9, 4, 0,
    3, 5, 3, 3, 3, 3, 6, 6, 3, 3, 0, 0, 3, 3, 3, 3, 6, 6, 6, 4,
    3, 3, 5, 3, 3, 3, 3, 6, 3, 0, 3, 3, 12, 6, 6, 5, 3, 3, 5, 3,
    3, 3, 3, 6, 3, 9, 9, 0, 9, 0, 1, 0, 0, -1, 0, 0, -9, -9, 0, -9,
    12, 9, 18, 9, 9, 6, 5, 5, 10, 5, 9, 6, 5, 5, 4, 5, 0, 9, 0, 1,
    0, 0, -1, 0, 0, 0, 0, -9, 0, 12, 6, 6, 7, 5, 3, 3, 3, 3, 3, 3,
    3, 3, 3, 3, 0, 3, 0, 3, -3, 0, -3, 0, -3, 0, 7, 9, 6, 9, 3, 4,
    5, 3, 6, 3, 3, 3, 4, 0, -3, 0, 0, 3, 0, 0, -4, 9, 6, 5, 3, 3,
    5, 3, 3, 3, 3, 3, 0, 0, -3, 0, 0, 0, 6, 5, 3, 3, 5, 3, 3, 3,
    9, 0, 0, -9, 0, 12, 18, 9, 6, 5, 5, 3, 0, -3, 9, 6, 3, 3, 0, 6,
    3};

static void verify_farkas_1144_identity() {
  // Verify the exact 6-vertex (weight 2 each -> RHS 360) vs 10-arc (8 paired arcs of weight 2 +
  // 2 self-reversing k = 3 arcs of weight 1 -> LHS 396) Farkas dual identity requiring ONLY
  // unordered-pair symmetry A(p, q) = A(q, p):
  auto ukey = [](const Phase& a, const Phase& b) {
    assert(a != b);
    return (a < b) ? make_pair(a, b) : make_pair(b, a);
  };
  auto cost = [](const Phase& p) { return 12 / (int)p.size(); };

  const vector<tuple<Phase, Phase, Phase>> verts = {
      {{1, 4}, {3, 1}, {1, 1, 4, 4}},
      {{1, 1}, {1, 1, 4, 4}, {3, 4}},
      {{1, 1}, {3, 4}, {1, 4, 4, 1}},
      {{1, 4}, {1, 4, 4, 1}, {3, 1}},
      {{2, 1}, {2, 4}, {1, 4, 4, 1}},
      {{2, 1}, {1, 1, 4, 4}, {2, 4}},
  };
  map<pair<Phase, Phase>, int> upper_mult;
  int upper_rhs = 0;
  for (const auto& [p1, p2, p3] : verts) {
    assert((p1[0] + p2[0] + p3[0]) % 5 == 0);
    assert(p1 != rev_p(p2) && p2 != rev_p(p3) && p3 != rev_p(p1));
    upper_mult[ukey(p1, rev_p(p2))] += 2;
    upper_mult[ukey(p2, rev_p(p3))] += 2;
    upper_mult[ukey(p3, rev_p(p1))] += 2;
    upper_rhs += 2 * 30;
  }
  assert(upper_rhs == 360);

  const vector<tuple<Phase, Phase, int, int>> arcs = {
      {{1, 1}, {2, 1}, 2, 2},
      {{1, 1}, {4, 1, 1, 4}, 3, 2},
      {{1, 1, 4, 4}, {2, 1}, 2, 2},
      {{1, 1, 4, 4}, {3, 1}, 2, 2},
      {{1, 4}, {2, 4}, 2, 2},
      {{2, 1}, {3, 1}, 2, 2},
      {{2, 1}, {4, 1, 1, 4}, 2, 2},
      {{2, 4}, {4, 4, 1, 1}, 2, 2},
      {{1, 4}, {4, 4, 1, 1}, 3, 1},
      {{4, 1}, {1, 1, 4, 4}, 3, 1},
  };
  map<pair<Phase, Phase>, int> lower_mult;
  int lower_lhs = 0;
  for (const auto& [p, q, k, wt] : arcs) {
    assert(p != q);
    for (int j = 1; j < k; ++j) assert(shift_p(p, j)[0] == shift_p(q, j)[0]);
    Phase rp = rev_p(shift_p(p, k));
    Phase rq = rev_p(shift_p(q, k));
    assert(rp != rq);
    lower_mult[ukey(p, q)] += wt;
    lower_mult[ukey(rp, rq)] += wt;
    lower_lhs += wt * k * (cost(p) + cost(q));
  }
  assert(lower_lhs == 396);
  assert(upper_mult.size() == 18 && upper_mult == lower_mult);
  for (const auto& [_, m] : upper_mult) assert(m == 2);
}

static vector<string> build_adian_cover_words_xy() {
  vector<string> p = {"xy", "xyx", "xyyx"};
  vector<string> q = p;
  for (int step = 0; step < 2; ++step) {
    string a = p[0], b = p[1], c = p[2];
    string f = q[0], g = q[1], h = q[2];
    p = {a + g + c, b + h + a, c + f + b};
    q = {h + b + f, f + c + g, g + a + h};
  }
  vector<string> out;
  for (const string& u : p)
    for (const string& v : q) out.push_back(u + v);
  assert(out.size() == 9);
  return out;
}

static string to_xy(const string& w) {
  string out = w;
  for (char& c : out) {
    if (c == 'a') c = 'x';
    else if (c == 'b') c = 'y';
    else if (c == 'A') c = 'X';
    else if (c == 'B') c = 'Y';
  }
  return out;
}

struct TurnSystem {
  vector<int> edges;
  int vertices = 0;
  // turns[{edge_id, side}] -> map<turn_mod_5 (1..4), target_edge_id>
  map<pair<int, int>, map<int, int>> turns;
};

static TurnSystem fold_and_incidence(const vector<string>& words_xy) {
  vector<tuple<int, char, int>> raw_edges;
  vector<int> parent = {0};
  for (const string& w : words_xy) {
    int a = 0;
    for (size_t i = 0; i < w.size(); ++i) {
      char t = w[i];
      int b = (i + 1 < w.size()) ? (int)parent.size() : 0;
      if (b != 0) parent.push_back(b);
      raw_edges.emplace_back(a, t, b);
      raw_edges.emplace_back(b, inv_c(t), a);
      a = b;
    }
  }
  auto find_root = [&](int i) {
    while (parent[i] != i) i = parent[i];
    return i;
  };
  map<int, map<char, int>> g;
  while (true) {
    g.clear();
    bool merged = false;
    for (auto [i, t, j] : raw_edges) {
      int ri = find_root(i), rj = find_root(j);
      auto& mp = g[ri];
      auto it = mp.find(t);
      if (it == mp.end()) {
        mp[t] = rj;
      } else {
        int rk = find_root(it->second);
        if (rk != rj) {
          parent[max(rk, rj)] = min(rk, rj);
          merged = true;
          break;
        }
      }
    }
    if (!merged) break;
  }

  set<int> both_set;
  for (const auto& [st, mp] : g) {
    bool has_x = (mp.count('x') || mp.count('X'));
    bool has_y = (mp.count('y') || mp.count('Y'));
    if (has_x && has_y) both_set.insert(st);
  }
  assert(both_set.count(0));

  TurnSystem ts;
  ts.edges.assign(both_set.begin(), both_set.end());
  const char cols[2] = {'x', 'y'};
  for (int side = 0; side < 2; ++side) {
    char t = cols[side];
    char T = inv_c(t);
    set<int> seen;
    for (const auto& [st, mp] : g) {
      if (mp.count(T)) continue;
      vector<int> chain = {st};
      while (g.at(chain.back()).count(t)) {
        chain.push_back(g.at(chain.back()).at(t));
        assert(chain.size() <= 5);
      }
      for (int c : chain) {
        assert(!seen.count(c));
        seen.insert(c);
      }
      if (chain.size() == 1) continue;
      ts.vertices++;
      vector<pair<int, int>> keep;
      for (int r = 0; r < (int)chain.size(); ++r) {
        if (both_set.count(chain[r])) keep.emplace_back(r, chain[r]);
      }
      assert(keep.size() >= 2);
      for (auto [r, j] : keep) {
        auto& dst = ts.turns[{j, side}];
        for (auto [s, k] : keep) {
          if (s != r) dst[mod5(s - r)] = k;
        }
      }
    }
    assert(seen.size() == g.size());
  }
  assert(ts.turns.size() == 2 * ts.edges.size());
  return ts;
}

static int max_1144_run(const TurnSystem& ts) {
  const int pat[4] = {1, 1, 4, 4};
  map<pair<int, int>, int> memo;
  function<int(int, int)> dfs = [&](int i, int k) -> int {
    auto key = make_pair(i, k);
    auto it = memo.find(key);
    if (it != memo.end()) return it->second;
    const auto& mp = ts.turns.at({i, k % 2});
    auto jt = mp.find(pat[k]);
    int ans = (jt == mp.end()) ? 1 : (1 + dfs(jt->second, (k + 1) % 4));
    memo[key] = ans;
    return ans;
  };
  int best = 0;
  for (int e : ts.edges)
    for (int k = 0; k < 4; ++k) best = max(best, dfs(e, k));
  return best;
}

static void run_part1() {
  cout << "=== [Part 1] S139 396 > 360 Farkas Dual & Scale=1 Integer Extensions (G_14 & G_16) ===\n";
  verify_farkas_1144_identity();
  cout << "  [1A] Verified exact 6-vertex / 10-arc Farkas dual obstruction for S139 + [x, y]^5:\n"
       << "       LHS = 396 > 360 = RHS across 18 unordered phase pairs (multiplicity 2 each),\n"
       << "       requiring ONLY A(p, q) = A(q, p) (no integrality, color-flip, or <= 18 cap).\n";

  // Build master 80-phase set P_16 and map norm_pair -> kWeights16[0..819]:
  const set<string> allowed16 = {"1114", "1124", "1134", "1213", "1242", "2223"};
  const set<string> allowed14 = {"1114", "1124", "1134", "1242", "2223"};
  vector<Phase> P16;
  for (int a = 1; a <= 4; ++a)
    for (int b = 1; b <= 4; ++b) P16.push_back({a, b});
  for (int a = 1; a <= 4; ++a)
    for (int b = 1; b <= 4; ++b)
      for (int c = 1; c <= 4; ++c)
        for (int d = 1; d <= 4; ++d) {
          if (a == c && b == d) continue;
          Phase p = {a, b, c, d};
          if (allowed16.count(phase_str(family_p(p)))) P16.push_back(p);
        }
  assert(P16.size() == 80);

  set<pair<Phase, Phase>> keys16_set;
  for (size_t i = 0; i < P16.size(); ++i)
    for (size_t j = i + 1; j < P16.size(); ++j) keys16_set.insert(norm_pair(P16[i], P16[j]));
  assert(keys16_set.size() == 820);

  map<pair<Phase, Phase>, int> master_weights;
  int idx = 0;
  int min_w = 100, max_w = -100;
  for (const auto& k : keys16_set) {
    int w = kWeights16[idx++];
    min_w = min(min_w, w);
    max_w = max(max_w, w);
    master_weights[k] = w;
  }
  assert(min_w == -9 && max_w == 18);

  // Prepare word suites:
  vector<string> adian_xy = build_adian_cover_words_xy();
  auto [A5, B5] = tm_pair("a", "b", 5);
  const string W64 = red_w(A5 + inv_w(B5));
  const string W54 = "abaaBabaBaabaaBaabaBabaaBabABAAbABAbAABAAbAABAbABAAbAB";
  const string E_PLUS = "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB";
  const string E_MINUS = "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB";
  const string J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
  const string J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
  const string L47 = "abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB";
  const string S1_44 = "abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB";
  const string POS60Q = "aabababbaababbabaababbaabbababaabbaabbababaabbaababbabaababb";
  const string Z70 =
      "babaababbabaababbaabbabaabbabaabbaabbaabbabaabbabaabbaababbabaababbaba";
  const string C1845 = "AbaBAAbaBAbaBAAbaBAbABAbAABaabaaBaabAABAbAB";
  const string C1906 = "abaBabaaBAAbAABAAbaaBabaBabABaabABabABaabAB";

  vector<string> bench5_xy, bench12_xy;
  for (const string& w : {E_PLUS, E_MINUS, J1, J2, W54}) bench5_xy.push_back(to_xy(w));
  for (const string& w :
       {E_PLUS, E_MINUS, J1, J2, W54, W64, L47, S1_44, POS60Q, Z70, C1845, C1906}) {
    bench12_xy.push_back(to_xy(w));
  }
  vector<string> h_plus_bench12_xy = adian_xy;
  h_plus_bench12_xy.insert(h_plus_bench12_xy.end(), bench12_xy.begin(), bench12_xy.end());

  TurnSystem ts_H = fold_and_incidence(adian_xy);
  TurnSystem ts_b5 = fold_and_incidence(bench5_xy);
  TurnSystem ts_b12 = fold_and_incidence(bench12_xy);
  TurnSystem ts_Hb12 = fold_and_incidence(h_plus_bench12_xy);
  assert(ts_H.edges.size() == 100 && ts_H.vertices == 96 && max_1144_run(ts_H) == 4);
  assert(ts_b5.edges.size() == 168 && ts_b5.vertices == 164 && max_1144_run(ts_b5) == 6);
  assert(ts_b12.edges.size() == 411 && ts_b12.vertices == 400 && max_1144_run(ts_b12) == 8);
  assert(ts_Hb12.edges.size() == 503 && ts_Hb12.vertices == 487 && max_1144_run(ts_Hb12) == 8);

  // Verify exact single-word unchanged 1144-run bounds (#1845 and #1906 attain 8; POS60Q, Z70 = 3):
  assert(max_1144_run(fold_and_incidence({to_xy(C1845)})) == 8);
  assert(max_1144_run(fold_and_incidence({to_xy(C1906)})) == 8);
  assert(max_1144_run(fold_and_incidence({to_xy(POS60Q)})) == 3);
  assert(max_1144_run(fold_and_incidence({to_xy(Z70)})) == 3);

  auto verify_extension = [&](const string& name, const set<string>& allowed, size_t exp_P,
                              size_t exp_nvars, size_t exp_missing, bool check_joint_17) {
    vector<Phase> P;
    for (const Phase& p : P16) {
      if (p.size() == 2 || allowed.count(phase_str(family_p(p)))) P.push_back(p);
    }
    assert(P.size() == exp_P);
    int M = (int)P.size();
    map<Phase, int> pid;
    for (int i = 0; i < M; ++i) pid[P[i]] = i;

    // Verify closure under shift and rev:
    vector<int> sh_idx(M), rev_idx(M);
    for (int i = 0; i < M; ++i) {
      assert(pid.count(shift_p(P[i])) && pid.count(rev_p(P[i])));
      sh_idx[i] = pid.at(shift_p(P[i]));
      rev_idx[i] = pid.at(rev_p(P[i]));
    }

    set<pair<Phase, Phase>> sub_keys;
    vector<vector<int>> A(M, vector<int>(M, 0));
    for (int i = 0; i < M; ++i) {
      for (int j = 0; j < M; ++j) {
        if (i == j) continue;
        auto nk = norm_pair(P[i], P[j]);
        sub_keys.insert(nk);
        A[i][j] = master_weights.at(nk);
        assert(A[i][j] <= 18);
      }
    }
    assert(sub_keys.size() == exp_nvars);
    auto cost = [&](int i) { return 12 / (int)P[i].size(); };

    // 1. Interior S-S arc inequalities:
    for (int i = 0; i < M; ++i) {
      for (int j = 0; j < M; ++j) {
        if (i == j) continue;
        int w = cost(i) + cost(j);
        int ci = i, cj = j;
        bool mismatched = false;
        for (int k = 1; k <= 4; ++k) {
          ci = sh_idx[ci];
          cj = sh_idx[cj];
          assert(A[i][j] + A[rev_idx[ci]][rev_idx[cj]] >= k * w);
          if (P[ci][0] != P[cj][0]) {
            mismatched = true;
            break;
          }
        }
        assert(mismatched);
      }
    }

    // 2. Interior degree-3 and degree-4 vertex budgets:
    const int NEG_INF = -1000000000;
    vector<int> via(M * M * 5, NEG_INF);
    for (int i = 0; i < M; ++i) {
      for (int r = 0; r < M; ++r) {
        if (i == rev_idx[r]) continue;
        for (int j = 0; j < M; ++j) {
          if (r == rev_idx[j]) continue;
          int v = A[i][rev_idx[r]] + A[r][rev_idx[j]];
          int key = (i * M + j) * 5 + P[r][0];
          if (v > via[key]) via[key] = v;
          if (j != rev_idx[i] && (P[i][0] + P[r][0] + P[j][0]) % 5 == 0) {
            assert(v + A[j][rev_idx[i]] <= 30);
          }
        }
      }
    }
    for (int i = 0; i < M; ++i) {
      for (int j = 0; j < M; ++j) {
        for (int d = 1; d <= 4; ++d) {
          int v1 = via[(i * M + j) * 5 + d];
          if (v1 == NEG_INF) continue;
          int e = mod5(-P[i][0] - P[j][0] - d);
          if (e == 0) continue;
          int v2 = via[(j * M + i) * 5 + e];
          if (v2 == NEG_INF) continue;
          assert(v1 + v2 <= 60);
        }
      }
    }

    // 3. Prizes earn[i, j, d]:
    vector<int> earn(M * M * 5, 0);
    for (int i = 0; i < M; ++i) {
      for (int j = 0; j < M; ++j) {
        for (int d = 1; d <= 4; ++d) {
          int c = mod5(d - P[i][0] - P[j][0]);
          int v = 36;
          if (c == 0 && i != rev_idx[j]) v = min(v, 30 - A[i][rev_idx[j]]);
          if (c != 0) {
            for (int r = 0; r < M; ++r) {
              if (P[r][0] == c && i != rev_idx[r] && r != rev_idx[j]) {
                v = min(v, 60 - A[i][rev_idx[r]] - A[r][rev_idx[j]]);
              }
            }
          }
          if (i == j && P[i][0] == d) v = 0;
          earn[(i * M + j) * 5 + d] = v;
        }
      }
    }

    // 4. Exact S139 score() relaxation + full independent post-check:
    vector<pair<int, int>> lp;
    for (int a = 0; a < 4; ++a) {
      for (int b : (a < 2 ? array<int, 2>{1, 2} : array<int, 2>{3, 4})) lp.emplace_back(a, b);
    }
    assert(lp.size() == 8);

    auto run_score = [&](const map<pair<int, int>, map<int, int>>& turns, bool pad) -> int {
      int NP = pad ? M : (M + 8);
      auto debit = [&](int p) -> int {
        if (pad) return 8 * cost(p) + 1;
        return (p < M) ? cost(p) : 0;
      };
      auto val = [&](int p, int q, int d) -> int {
        if (pad) return 8 * earn[(sh_idx[p] * M + q) * 5 + d];
        bool a = (p < M), b = (q < M);
        if (a && b) return min(32, earn[(sh_idx[p] * M + q) * 5 + d]);
        if (!a && !b) {
          auto [pa, pb] = lp[p - M];
          auto [qa, qb] = lp[q - M];
          (void)pb;
          (void)qb;
          return ((pa + 1) % 4 == qa && (qa < 2) == (d <= 2)) ? 0 : 28;
        }
        if (a) {
          auto [qa, qb] = lp[q - M];
          (void)qa;
          return (mod5(P[p][1] + qb) == d) ? 16 : 27;
        }
        auto [pa, pb] = lp[p - M];
        (void)pb;
        int diff = mod5(d - P[q][0]);
        bool low = ((pa + 1) % 4) < 2;
        bool match = low ? (diff == 1 || diff == 2) : (diff == 3 || diff == 4);
        return match ? 16 : 27;
      };

      vector<vector<pair<int, int>>> F(NP * 5);
      for (int p = 0; p < NP; ++p) {
        for (int d = 1; d <= 4; ++d) {
          auto& vec = F[p * 5 + d];
          vec.reserve(NP);
          for (int q = 0; q < NP; ++q) vec.emplace_back(val(p, q, d), q);
          sort(vec.begin(), vec.end());
        }
      }

      // Flatten turn states (i, t) -> 0..NS-1:
      map<pair<int, int>, int> sid;
      vector<pair<int, int>> states;
      for (const auto& [st, _] : turns) {
        int id = (int)states.size();
        sid[st] = id;
        states.push_back(st);
      }
      int NS = (int)states.size();
      vector<vector<pair<int, int>>> opp_adj(NS);
      for (int s = 0; s < NS; ++s) {
        auto [i, t] = states[s];
        const auto& mp = turns.at({i, 1 - t});
        for (auto [d, j] : mp) opp_adj[s].emplace_back(d, sid.at({j, 1 - t}));
      }

      vector<int> T(NS * NP);
      vector<uint8_t> in_q(NS * NP, 1);
      deque<int> q;
      for (int s = 0; s < NS; ++s) {
        for (int p = 0; p < NP; ++p) {
          int u = s * NP + p;
          T[u] = -debit(p);
          q.push_back(u);
        }
      }
      const int floor_bound = pad ? -208 : -54;
      while (!q.empty()) {
        int u = q.front();
        q.pop_front();
        in_q[u] = 0;
        int s = u / NP, p = u % NP;
        int x = T[u];
        for (auto [d, ns] : opp_adj[s]) {
          for (auto [e, nq] : F[p * 5 + d]) {
            if (x + e >= 0) break;
            int v = ns * NP + nq;
            int z = x + e - debit(nq);
            if (z < T[v]) {
              assert(z >= floor_bound);
              T[v] = z;
              if (!in_q[v]) {
                in_q[v] = 1;
                q.push_back(v);
              }
            }
          }
        }
      }
      // Re-verify every inequality independently of how T was obtained:
      int best = 0;
      for (int s = 0; s < NS; ++s) {
        for (int p = 0; p < NP; ++p) {
          int x = T[s * NP + p];
          best = min(best, x);
          assert(x <= -debit(p));
          for (auto [d, ns] : opp_adj[s]) {
            for (auto [e, nq] : F[p * 5 + d]) {
              assert(T[ns * NP + nq] <= x + e - debit(nq));
            }
          }
        }
      }
      return best;
    };

    // 5. Padding defects(12) check:
    map<pair<int, int>, map<int, int>> def12;
    const int p1144[4] = {1, 1, 4, 4};
    for (int i = 0; i < 4; ++i) {
      for (int k = 0; k < 12; ++k) {
        int key = i + 4 * k;
        map<int, int> tbl;
        tbl[p1144[i]] = (i + 1) % 4 + 4 * min(11, k + 1);
        if (k == 11 && (i == 0 || i == 3)) tbl[i == 0 ? 2 : 3] = (i + 1) % 4;
        def12[{key, 1 - (i % 2)}] = std::move(tbl);
        def12[{key, i % 2}] = {};
      }
    }
    int pad_sc = run_score(def12, true);
    assert(pad_sc == -200);

    // 6. Missing 4-turn axis classes:
    set<Phase> all_classes, present_classes;
    for (int a = 1; a <= 4; ++a)
      for (int b = 1; b <= 4; ++b)
        for (int c = 1; c <= 4; ++c)
          for (int d = 1; d <= 4; ++d) {
            if (a == c && b == d) continue;
            all_classes.insert(canonical_axis({a, b, c, d}));
          }
    assert(all_classes.size() == 60);
    for (const Phase& p : P)
      if (p.size() == 4) present_classes.insert(canonical_axis(p));
    vector<Phase> missing;
    for (const Phase& c : all_classes)
      if (!present_classes.count(c)) missing.push_back(c);
    assert(missing.size() == exp_missing);

    int worst_axis = 0;
    for (const Phase& ax : missing) {
      map<pair<int, int>, map<int, int>> gax;
      int n = (int)ax.size();
      for (int i = 0; i < n; ++i) {
        gax[{i, 1 - (i % 2)}] = {{ax[i], (i + 1) % n}};
        gax[{i, i % 2}] = {{5 - ax[(i + n - 1) % n], (i + n - 1) % n}};
      }
      worst_axis = min(worst_axis, run_score(gax, false));
    }
    assert(worst_axis == -24);

    // 7. Exterior tree scores:
    int sc_H = run_score(ts_H.turns, false);
    int sc_b5 = run_score(ts_b5.turns, false);
    int sc_b12 = run_score(ts_b12.turns, false);
    assert(sc_H == -40 && sc_b5 == -36 && sc_b12 == -42);

    cout << "  [" << name << "] |P|=" << M << ", norm_pairs=" << sub_keys.size()
         << ", pad_score*8=" << pad_sc << ", missing_axes=" << missing.size()
         << " (worst=" << worst_axis << "):\n"
         << "       H (rank 5, 100e/96v, unch1144=4): score=" << sc_H
         << " | core-5 (rank 5, 168e/164v, unch1144=6): score=" << sc_b5
         << " | bench-12 (rank 12, 411e/400v, unch1144=8 => <=16 edges < 1599): score=" << sc_b12;
    if (check_joint_17) {
      int sc_Hb12 = run_score(ts_Hb12.turns, false);
      assert(sc_Hb12 == -42);
      cout << "\n       H + bench-12 JOINT (rank 17, 503e/487v, unch1144=8 => <=16 edges < 1599): "
           << "score=" << sc_Hb12 << " (>= -54 > -60 => F_17 embeds freely!).\n";
    } else {
      // Certify the 72-turn closed negative-cost cycle (cost = -9, so relaxed score = -inf)
      // on H + bench-12 in G_16 (obstructing this endpoint table on the 17-word union without
      // refuting F_17 <= G_16):
      const string cyc72 =
          "341311424411114444141141441211434411112221122122211121211221222112212121";
      assert(cyc72.size() == 72);
      int NP = M + 8;
      auto debit = [&](int p) -> int { return (p < M) ? cost(p) : 0; };
      auto val = [&](int p, int q, int d) -> int {
        bool a = (p < M), b = (q < M);
        if (a && b) return min(32, earn[(sh_idx[p] * M + q) * 5 + d]);
        if (!a && !b) {
          auto [pa, pb] = lp[p - M];
          auto [qa, qb] = lp[q - M];
          (void)pb;
          (void)qb;
          return ((pa + 1) % 4 == qa && (qa < 2) == (d <= 2)) ? 0 : 28;
        }
        if (a) {
          auto [qa, qb] = lp[q - M];
          (void)qa;
          return (mod5(P[p][1] + qb) == d) ? 16 : 27;
        }
        auto [pa, pb] = lp[p - M];
        (void)pb;
        int diff = mod5(d - P[q][0]);
        bool low = ((pa + 1) % 4) < 2;
        bool match = low ? (diff == 1 || diff == 2) : (diff == 3 || diff == 4);
        return match ? 16 : 27;
      };
      map<pair<int, int>, int> sid;
      vector<pair<int, int>> states;
      for (const auto& [st, _] : ts_Hb12.turns) {
        sid[st] = (int)states.size();
        states.push_back(st);
      }
      int NS = (int)states.size();
      vector<map<int, int>> opp_map(NS);
      for (int s = 0; s < NS; ++s) {
        auto [i, t] = states[s];
        for (auto [d, j] : ts_Hb12.turns.at({i, 1 - t})) opp_map[s][d] = sid.at({j, 1 - t});
      }
      const int INF = 1000000000;
      int best_cyc = INF;
      for (int s0 = 0; s0 < NS; ++s0) {
        int s = s0;
        bool closed_s = true;
        for (char ch : cyc72) {
          int d = ch - '0';
          auto it = opp_map[s].find(d);
          if (it == opp_map[s].end()) {
            closed_s = false;
            break;
          }
          s = it->second;
        }
        if (!closed_s || s != s0) continue;
        // Closed 72-step turn cycle s_0 -> ... -> s_72 == s_0 verified in opp_adj; find min
        // closed phase weight over p_0 == p_72 in 0..NP-1:
        vector<vector<int>> dp(NP, vector<int>(NP, INF));
        for (int p0 = 0; p0 < NP; ++p0) dp[p0][p0] = 0;
        for (char ch : cyc72) {
          int d = ch - '0';
          vector<vector<int>> ndp(NP, vector<int>(NP, INF));
          for (int p = 0; p < NP; ++p) {
            for (int q = 0; q < NP; ++q) {
              int step_w = val(p, q, d) - debit(q);
              for (int p0 = 0; p0 < NP; ++p0) {
                if (dp[p0][p] < INF) ndp[p0][q] = min(ndp[p0][q], dp[p0][p] + step_w);
              }
            }
          }
          dp = std::move(ndp);
        }
        for (int p0 = 0; p0 < NP; ++p0) best_cyc = min(best_cyc, dp[p0][p0]);
      }
      assert(best_cyc == -9);
      cout << " (>= -54 > -60 => F_5 and F_12 embed freely; joint H+bench-12 has 72-turn DP cycle "
           << "cost=" << best_cyc << " => score=-inf for this table).\n";
    }
  };

  verify_extension("1B: G_14", allowed14, 72, 666, 46, true);
  verify_extension("1C: G_16", allowed16, 80, 820, 44, false);
}

// ============================================================================
// PART 2: R(2,5) 16-Eigenspace (psi, theta) Decomposition & S136 E_y-Collapse
// ============================================================================

struct HWWEngine {
  using El = hww_ns::V;
  array<pair<int, int>, 35> parents{};

  HWWEngine() {
    hww_ns::readTable();
    for (int j = 1; j <= 34; ++j) {
      for (int i = 1; i < j; ++i) {
        if (hww_ns::rel[j][i].size() == 1) {
          int k = hww_ns::rel[j][i][0];
          assert(parents[k].first == 0);
          parents[k] = {j, i};
        }
      }
    }
    for (int k = 3; k <= 34; ++k) assert(parents[k].first > 0);
  }

  static El one() { return El{}; }

  static El basis(int i) {
    El v{};
    v[i] = 1;
    return v;
  }

  static int first(const El& v) {
    for (int i = 1; i <= 34; ++i)
      if (v[i] != 0) return i;
    return -1;
  }

  static El mul(const El& a, const El& b) {
    El v = a;
    for (int i = 1; i <= 34; ++i)
      for (int c = 0; c < b[i]; ++c) hww_ns::append(v, i);
    return v;
  }

  static El pow(const El& a, int e) {
    e = mod5(e);
    El r = one();
    for (int i = 0; i < e; ++i) r = mul(r, a);
    return r;
  }

  static El inv(const El& a) { return pow(a, 4); }

  static El bracket(const El& v, const El& w) {
    // [v, w] = v^-1 w^-1 v w = (w v)^-1 v w
    return mul(mul(inv(mul(w, v)), v), w);
  }

  static El act(const El& g, const El& t) { return mul(mul(inv(t), g), t); }

  using Endom = array<El, 35>;

  Endom extend_map(const El& tx, const El& ty) const {
    Endom imgs{};
    imgs[1] = tx;
    imgs[2] = ty;
    for (int i = 3; i <= 34; ++i) {
      auto [j, k] = parents[i];
      imgs[i] = bracket(imgs[j], imgs[k]);
    }
    return imgs;
  }

  static El apply_map(const Endom& imgs, const El& v) {
    El acc = one();
    for (int i = 1; i <= 34; ++i)
      for (int c = 0; c < v[i]; ++c) acc = mul(acc, imgs[i]);
    return acc;
  }

  static void check_endom(const Endom& imgs) {
    for (int j = 1; j <= 34; ++j) {
      assert(pow(imgs[j], 5) == one());
      for (int i = 1; i < j; ++i) {
        El lhs = mul(imgs[j], imgs[i]);
        El rhs = mul(imgs[i], imgs[j]);
        for (int k : hww_ns::rel[j][i]) rhs = mul(rhs, imgs[k]);
        assert(lhs == rhs);
      }
    }
  }
};

struct EchelonSubgroup {
  map<int, HWWEngine::El> piv;
  vector<int> pivots;
  string canon_key;

  HWWEngine::El reduce(HWWEngine::El g) const {
    while (true) {
      int i = HWWEngine::first(g);
      if (i < 0 || !piv.count(i)) break;
      g = HWWEngine::mul(HWWEngine::pow(piv.at(i), (5 - g[i]) % 5), g);
    }
    return g;
  }
};

static EchelonSubgroup closure_under(const vector<HWWEngine::El>& seeds,
                                     const vector<HWWEngine::Endom>& ops) {
  static const int inv5[5] = {0, 1, 3, 2, 4};
  EchelonSubgroup sub;
  vector<HWWEngine::El> rows;
  auto add = [&](HWWEngine::El g) {
    g = sub.reduce(g);
    int i = HWWEngine::first(g);
    if (i < 0) return;
    HWWEngine::El t = HWWEngine::pow(g, inv5[g[i]]);
    assert(t[i] == 1);
    sub.piv[i] = t;
    rows.push_back(t);
  };
  add(HWWEngine::basis(2));  // y
  for (const auto& s : seeds) add(s);
  for (size_t idx = 0; idx < rows.size(); ++idx) {
    for (const auto& A : ops) add(HWWEngine::apply_map(A, rows[idx]));
    for (size_t j = 0; j < idx; ++j) add(HWWEngine::bracket(rows[idx], rows[j]));
  }
  for (const auto& [k, _] : sub.piv) sub.pivots.push_back(k);
  ostringstream oss;
  for (int i : sub.pivots) {
    HWWEngine::El v = sub.piv.at(i);
    for (int j : sub.pivots) {
      if (j <= i) continue;
      if (v[j] != 0) v = HWWEngine::mul(HWWEngine::pow(sub.piv.at(j), (5 - v[j]) % 5), v);
    }
    oss << i << ":";
    for (int c = 1; c <= 34; ++c) oss << int(v[c]);
    oss << ";";
  }
  sub.canon_key = oss.str();
  return sub;
}

static void run_part2() {
  cout << "\n=== [Part 2] R(2,5) 16-Eigenspace (psi, theta) Decomposition & S136 E_y-Collapse ===\n";
  HWWEngine eng;
  const auto x = HWWEngine::basis(1);
  const auto y = HWWEngine::basis(2);

  const auto psi = eng.extend_map(HWWEngine::pow(x, 2), y);
  const auto theta = eng.extend_map(x, HWWEngine::pow(y, 2));
  const auto psi2 = eng.extend_map(HWWEngine::inv(x), y);
  const auto theta2 = eng.extend_map(x, HWWEngine::inv(y));
  const auto both = eng.extend_map(HWWEngine::pow(x, 2), HWWEngine::pow(y, 2));
  const auto twist1 = eng.extend_map(HWWEngine::mul(x, y), y);
  const auto twist2 = eng.extend_map(HWWEngine::mul(HWWEngine::mul(x, y), HWWEngine::pow(x, 2)), y);
  for (const auto& A : {psi, theta, psi2, theta2, both, twist1, twist2}) HWWEngine::check_endom(A);

  // 1. 16-eigenspace decomposition:
  map<pair<int, int>, vector<int>> eig;
  for (int i = 1; i <= 34; ++i) {
    assert(HWWEngine::first(psi[i]) == i && HWWEngine::first(theta[i]) == i);
    eig[{int(psi[i][i]), int(theta[i][i])}].push_back(i);
  }
  assert(eig.size() == 16);
  const vector<int> exp_44 = {7, 34};
  assert((eig.at({4, 4}) == exp_44));
  cout << "  [2A] Verified all 16 joint (psi, theta) eigenspaces across R(2,5) (34 coords);\n"
       << "       joint (-1, -1) = (4, 4) occurs strictly at positions {7, 34}.\n";

  // 2. S136 §3 4-step projection p_* = anti(g_7):
  auto anti = [&](HWWEngine::El z) {
    for (const auto& A : {psi2, theta2, both}) {
      auto diff = HWWEngine::mul(z, HWWEngine::inv(HWWEngine::apply_map(A, z)));
      z = HWWEngine::mul(HWWEngine::pow(diff, 2), z);
    }
    auto diff = HWWEngine::mul(z, HWWEngine::inv(HWWEngine::apply_map(psi, z)));
    return HWWEngine::pow(diff, 3);
  };
  const auto p_star = anti(HWWEngine::basis(7));
  for (int i = 1; i <= 8; ++i) assert(p_star[i] == (i == 7 ? 1 : 0));

  // Build 4-op generator set and deduplicated 73-op tested E_y substitution suite:
  const vector<HWWEngine::Endom> four_ops = {psi, theta, twist1, twist2};
  vector<HWWEngine::Endom> raw_ops = {
      psi,
      theta,
      twist1,
      twist2,
      eng.extend_map(HWWEngine::one(), y),
      eng.extend_map(y, y),
      eng.extend_map(HWWEngine::mul(x, HWWEngine::pow(y, 2)), y),
      eng.extend_map(HWWEngine::mul(HWWEngine::pow(x, 2), y), y),
  };
  for (int m = 1; m <= 34; ++m) {
    raw_ops.push_back(eng.extend_map(HWWEngine::basis(m), y));
    raw_ops.push_back(eng.extend_map(HWWEngine::mul(x, HWWEngine::basis(m)), y));
  }
  vector<HWWEngine::Endom> tested_ops;
  set<pair<HWWEngine::El, HWWEngine::El>> seen_op_imgs;
  for (const auto& op : raw_ops) {
    auto img = make_pair(HWWEngine::apply_map(op, x), HWWEngine::apply_map(op, y));
    if (seen_op_imgs.insert(img).second) tested_ops.push_back(op);
  }
  assert(tested_ops.size() == 73);

  // Build all 500 class-2 representatives (x, y) -> (x^a y^b g_3^c, y^k): since Q_4 = R(2,5)/gamma_5
  // has nilpotency class 4, Z_2(Q_4) >= gamma_3(Q_4), so these 500 maps exhaust the mod-gamma_5
  // images of EVERY seed s in gamma_3(R(2,5)) across the ENTIRE 4*5^34-element monoid E_y!
  const auto g3 = HWWEngine::basis(3);
  vector<HWWEngine::Endom> ops500_mod_g5;
  ops500_mod_g5.reserve(500);
  for (int a = 0; a < 5; ++a) {
    for (int b = 0; b < 5; ++b) {
      for (int c0 = 0; c0 < 5; ++c0) {
        auto gx = HWWEngine::mul(HWWEngine::mul(HWWEngine::pow(x, a), HWWEngine::pow(y, b)),
                                 HWWEngine::pow(g3, c0));
        for (int k = 1; k <= 4; ++k) {
          ops500_mod_g5.push_back(eng.extend_map(gx, HWWEngine::pow(y, k)));
        }
      }
    }
  }
  assert(ops500_mod_g5.size() == 500);
  vector<HWWEngine::El> gamma5_gens;
  for (int i = 9; i <= 34; ++i) gamma5_gens.push_back(HWWEngine::basis(i));
  auto full_monoid_mod_gamma5 = [&](vector<HWWEngine::El> seeds) {
    seeds.insert(seeds.end(), gamma5_gens.begin(), gamma5_gens.end());
    return closure_under(seeds, ops500_mod_g5);
  };

  // Build the 5 targets V_y(d^{s^r}):
  const auto s = HWWEngine::mul(HWWEngine::act(x, y), HWWEngine::inv(x));
  const auto d = HWWEngine::bracket(s, x);
  vector<HWWEngine::El> targets(5);
  for (int r = 0; r < 5; ++r) {
    auto t = HWWEngine::act(d, HWWEngine::pow(s, r));
    targets[r] = HWWEngine::mul(HWWEngine::act(y, t), HWWEngine::act(y, HWWEngine::pow(t, 2)));
  }

  const vector<int> exp_shift_pivots = {2,  7,  8,  10, 12, 14, 15, 17, 18, 20, 21, 22,
                                        24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34};
  string ref_key;
  EchelonSubgroup p_shift;
  for (int j = 0; j < 5; ++j) {
    auto cand = HWWEngine::mul(p_star, HWWEngine::pow(HWWEngine::basis(34), j));
    assert(HWWEngine::apply_map(psi, cand) == HWWEngine::inv(cand));
    assert(HWWEngine::apply_map(theta, cand) == HWWEngine::inv(cand));
    auto cl4 = closure_under({cand}, four_ops);
    auto cl73 = closure_under({cand}, tested_ops);
    assert(cl4.pivots == exp_shift_pivots);
    assert(cl4.canon_key == cl73.canon_key);
    for (const auto& V : targets) assert(HWWEngine::first(cl4.reduce(V)) < 0);
    if (j == 0) {
      ref_key = cl4.canon_key;
      p_shift = cl4;
    } else {
      assert(cl4.canon_key == ref_key);
    }
  }
  // Exact full-monoid E_y upper bound for <y, p_*>_{E_y} via mod-gamma_5 exhaustion:
  auto p_shift_full_ub = full_monoid_mod_gamma5({p_star});
  assert(p_shift_full_ub.pivots.size() == 29);
  for (int miss : {1, 3, 4, 5, 6}) assert(!p_shift_full_ub.piv.count(miss));

  // Partner-edge 25-grid test on both P_{shift,S73} and the full-monoid E_y upper-bound subgroup:
  vector<pair<int, int>> grid_hits, grid_hits_ub;
  for (int a0 = 0; a0 < 5; ++a0) {
    for (int b0 = 0; b0 < 5; ++b0) {
      auto g = HWWEngine::mul(HWWEngine::mul(HWWEngine::pow(x, a0), y),
                              HWWEngine::pow(x, (5 - b0) % 5));
      if (HWWEngine::first(p_shift.reduce(g)) < 0) grid_hits.emplace_back(a0, b0);
      if (HWWEngine::first(p_shift_full_ub.reduce(g)) < 0) grid_hits_ub.emplace_back(a0, b0);
    }
  }
  assert(grid_hits.size() == 1 && grid_hits[0] == make_pair(0, 0));
  assert(grid_hits_ub.size() == 1 && grid_hits_ub[0] == make_pair(0, 0));
  cout << "  [2B] All 5 shift candidates p_* g_34^j (j=0..4) collapse under S_4 and S_73 to ONE\n"
       << "       tested subgroup P_{shift,S73} <= R(2,5) of order 5^23 (hence ONE common full-E_y\n"
       << "       closure of order in [5^23, 5^29], missing {1,3,4,5,6}, containing all 5 V_y(d^{s^r})\n"
       << "       targets, and hitting {x^a y x^{-b}} strictly at (0,0) 1/25 across all of E_y).\n";

  // 3. Contrast against shift-free closures (S136 §2 and VerticalPair) under S_73 and full E_y:
  const auto c = HWWEngine::bracket(x, y);
  const auto a1 = HWWEngine::bracket(c, x);
  const auto b1 = HWWEngine::bracket(c, y);
  const auto v1 = HWWEngine::bracket(a1, y);
  const auto w1 = HWWEngine::bracket(b1, y);
  const auto bv2 = HWWEngine::mul(b1, HWWEngine::pow(v1, 2));
  auto cl_bv2 = closure_under({bv2}, tested_ops);
  auto cl_w = closure_under({w1}, tested_ops);
  auto cl_s136_small = closure_under({bv2, w1}, tested_ops);
  const vector<int> exp_w_pivots = {2,  8,  10, 12, 14, 17, 18, 20, 21, 22,
                                    24, 25, 26, 27, 28, 30, 31, 32, 33, 34};
  assert(cl_bv2.pivots.size() == 26 && cl_w.pivots == exp_w_pivots &&
         cl_s136_small.pivots.size() == 26);
  assert(!cl_s136_small.piv.count(7) && HWWEngine::first(cl_s136_small.reduce(targets[0])) > 0);
  auto ub_s136_small = full_monoid_mod_gamma5({bv2, w1});
  auto ub_w = full_monoid_mod_gamma5({w1});
  assert(ub_s136_small.pivots.size() == 29 && !ub_s136_small.piv.count(7) &&
         HWWEngine::first(ub_s136_small.reduce(targets[0])) > 0);
  assert(ub_w.pivots.size() == 28 && !ub_w.piv.count(7) &&
         HWWEngine::first(ub_w.reduce(targets[0])) > 0);

  const vector<int> exp_vp_pivots = {2, 8, 10, 12, 14, 17, 20, 22, 24, 26, 27, 28, 30, 31, 32, 33, 34};
  int vp_count = 0;
  string ref_vp_key;
  for (int eps : {1, 4}) {
    auto bx = HWWEngine::act(y, HWWEngine::pow(x, eps));
    array<HWWEngine::El, 5> ak{};
    for (int k = 1; k <= 4; ++k) ak[k] = HWWEngine::act(y, HWWEngine::pow(bx, k));
    for (int l : {1, 4}) {
      auto wd = HWWEngine::mul(HWWEngine::mul(HWWEngine::pow(ak[1], l), HWWEngine::pow(ak[3], l)),
                               HWWEngine::mul(HWWEngine::pow(ak[2], l), HWWEngine::pow(ak[4], l)));
      auto cl = closure_under({wd}, tested_ops);
      assert(cl.pivots == exp_vp_pivots);
      if (vp_count == 0) ref_vp_key = cl.canon_key;
      else assert(cl.canon_key == ref_vp_key);
      auto ub_vp = full_monoid_mod_gamma5({wd});
      assert(ub_vp.pivots.size() == 28 && !ub_vp.piv.count(7) &&
             HWWEngine::first(ub_vp.reduce(targets[0])) > 0);
      vp_count++;
    }
    for (int l : {1, 4}) {
      for (int m : {1, 4}) {
        auto al = HWWEngine::pow(ak[2], l), am = HWWEngine::pow(ak[3], m);
        auto wd = HWWEngine::mul(HWWEngine::mul(al, am),
                                 HWWEngine::mul(HWWEngine::inv(al), HWWEngine::inv(am)));
        auto cl = closure_under({wd}, tested_ops);
        assert(cl.pivots == exp_vp_pivots && cl.canon_key == ref_vp_key);
        auto ub_vp = full_monoid_mod_gamma5({wd});
        assert(ub_vp.pivots.size() == 28 && !ub_vp.piv.count(7) &&
               HWWEngine::first(ub_vp.reduce(targets[0])) > 0);
        vp_count++;
      }
    }
  }
  assert(vp_count == 12);
  cout << "  [2C] Shift-free closures verified disjoint from V_y(d) under both S_73 and full E_y:\n"
       << "       <y, b*v^2, w>: S_73 dim=26, full-E_y <= 5^29 (pivot 7 absent);\n"
       << "       <y, w>: S_73 dim=20 ([2,8,10,12,14,17,18,20..22,24..28,30..34]), full-E_y <= 5^28;\n"
       << "       all 12 VerticalPair words: ONE S_73 subgroup of dim=17, full-E_y <= 5^28.\n";
}

// ============================================================================
// PART 3: Z[zeta_5] (128-bit) Whitehead Shear Intertwiner S_1 on rho_3 & Phi_6
// ============================================================================

using I128 = __int128_t;
using Z5 = array<I128, 4>;

static string i128_str(I128 v) {
  if (v == 0) return "0";
  bool neg = (v < 0);
  unsigned __int128 u = neg ? (-(unsigned __int128)v) : (unsigned __int128)v;
  string s;
  while (u > 0) {
    s.push_back(char('0' + (u % 10)));
    u /= 10;
  }
  if (neg) s.push_back('-');
  reverse(s.begin(), s.end());
  return s;
}

static string z5_str(const Z5& x) {
  return "(" + i128_str(x[0]) + ", " + i128_str(x[1]) + ", " + i128_str(x[2]) + ", " +
         i128_str(x[3]) + ")";
}

static Z5 z_add(const Z5& x, const Z5& y) {
  return {x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3]};
}

static Z5 z_sub(const Z5& x, const Z5& y) {
  return {x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3]};
}

static Z5 z_neg(const Z5& x) { return {-x[0], -x[1], -x[2], -x[3]}; }

static Z5 z_mul(const Z5& x, const Z5& y) {
  I128 d0 = x[0] * y[0];
  I128 d1 = x[0] * y[1] + x[1] * y[0];
  I128 d2 = x[0] * y[2] + x[1] * y[1] + x[2] * y[0];
  I128 d3 = x[0] * y[3] + x[1] * y[2] + x[2] * y[1] + x[3] * y[0];
  I128 d4 = x[1] * y[3] + x[2] * y[2] + x[3] * y[1];
  I128 d5 = x[2] * y[3] + x[3] * y[2];
  I128 d6 = x[3] * y[3];
  return {d0 + d5 - d4, d1 + d6 - d4, d2 - d4, d3 - d4};
}

static bool z_div5(const Z5& x) {
  return (x[0] % 5 == 0) && (x[1] % 5 == 0) && (x[2] % 5 == 0) && (x[3] % 5 == 0);
}

template <size_t N>
using MatZ5 = array<array<Z5, N>, N>;

template <size_t N>
static MatZ5<N> mat_id() {
  MatZ5<N> m{};
  for (size_t i = 0; i < N; ++i) m[i][i] = {1, 0, 0, 0};
  return m;
}

template <size_t N>
static MatZ5<N> mat_scale(const Z5& c, const MatZ5<N>& A) {
  MatZ5<N> out{};
  for (size_t i = 0; i < N; ++i)
    for (size_t j = 0; j < N; ++j) out[i][j] = z_mul(c, A[i][j]);
  return out;
}

template <size_t N>
static MatZ5<N> mat_mul(const MatZ5<N>& A, const MatZ5<N>& B) {
  MatZ5<N> C{};
  const Z5 Z0 = {0, 0, 0, 0};
  for (size_t i = 0; i < N; ++i) {
    for (size_t k = 0; k < N; ++k) {
      if (A[i][k] == Z0) continue;
      for (size_t j = 0; j < N; ++j) {
        if (B[k][j] == Z0) continue;
        C[i][j] = z_add(C[i][j], z_mul(A[i][k], B[k][j]));
      }
    }
  }
  return C;
}

template <size_t N>
static MatZ5<N> mat_pow(MatZ5<N> base, int e) {
  MatZ5<N> res = mat_id<N>();
  while (e > 0) {
    if (e & 1) res = mat_mul(res, base);
    base = mat_mul(base, base);
    e >>= 1;
  }
  return res;
}

template <size_t N>
static Z5 mat_tr(const MatZ5<N>& A) {
  Z5 s = {0, 0, 0, 0};
  for (size_t i = 0; i < N; ++i) s = z_add(s, A[i][i]);
  return s;
}

template <size_t N>
static MatZ5<N> eval_mat_word(const string& w, const MatZ5<N>& ga, const MatZ5<N>& gb,
                              const MatZ5<N>& gA, const MatZ5<N>& gB) {
  MatZ5<N> res = mat_id<N>();
  for (char c : w) {
    if (c == 'a') res = mat_mul(res, ga);
    else if (c == 'b') res = mat_mul(res, gb);
    else if (c == 'A') res = mat_mul(res, gA);
    else if (c == 'B') res = mat_mul(res, gB);
    else assert(false);
  }
  return res;
}

static Z5 det3(const MatZ5<3>& M) {
  Z5 t0 = z_mul(M[0][0], z_sub(z_mul(M[1][1], M[2][2]), z_mul(M[1][2], M[2][1])));
  Z5 t1 = z_mul(M[0][1], z_sub(z_mul(M[1][2], M[2][0]), z_mul(M[1][0], M[2][2])));
  Z5 t2 = z_mul(M[0][2], z_sub(z_mul(M[1][0], M[2][1]), z_mul(M[1][1], M[2][0])));
  return z_add(z_add(t0, t1), t2);
}

static Z5 gal_z5(const Z5& x, int s) {
  // Galois automorphism sigma_s : zeta_5 -> zeta_5^s (s in {1, 2, 3, 4}):
  static const Z5 p0 = {1, 0, 0, 0}, p1 = {0, 1, 0, 0}, p2 = {0, 0, 1, 0}, p3 = {0, 0, 0, 1},
                  p4 = {-1, -1, -1, -1};
  const array<Z5, 5> pw = {p0, p1, p2, p3, p4};
  Z5 acc = {0, 0, 0, 0};
  for (int k = 0; k < 4; ++k) {
    Z5 term = pw[(k * s) % 5];
    for (int i = 0; i < 4; ++i) acc[i] += x[k] * term[i];
  }
  return acc;
}

static Z5 norm_q_zeta5(const Z5& x) {
  return z_mul(z_mul(gal_z5(x, 1), gal_z5(x, 2)), z_mul(gal_z5(x, 3), gal_z5(x, 4)));
}

// Signed arbitrary-precision integer (base 10^9) for exact trace-square verification
// 2*(|tr|_{U(2,1)}^2 - 9) = A + sqrt(5)*B >= A + min(2*B, 3*B) > 0 (since squares of ~10^27
// traces reach ~10^54, exceeding signed 128-bit range):
struct BigInt {
  static constexpr uint64_t BASE = 1000000000ULL;
  int sign = 0;             // -1, 0, +1
  vector<uint32_t> limbs;   // little-endian base 10^9

  static BigInt from_i128(I128 v) {
    BigInt r;
    if (v == 0) return r;
    r.sign = (v < 0) ? -1 : 1;
    unsigned __int128 u = (v < 0) ? (-(unsigned __int128)v) : (unsigned __int128)v;
    while (u > 0) {
      r.limbs.push_back((uint32_t)(u % BASE));
      u /= BASE;
    }
    return r;
  }

  void trim() {
    while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
    if (limbs.empty()) sign = 0;
  }

  static int cmp_abs(const BigInt& a, const BigInt& b) {
    if (a.limbs.size() != b.limbs.size()) return (a.limbs.size() < b.limbs.size()) ? -1 : 1;
    for (int i = (int)a.limbs.size() - 1; i >= 0; --i) {
      if (a.limbs[i] != b.limbs[i]) return (a.limbs[i] < b.limbs[i]) ? -1 : 1;
    }
    return 0;
  }

  static BigInt add_abs(const BigInt& a, const BigInt& b) {
    BigInt r;
    size_t n = max(a.limbs.size(), b.limbs.size());
    r.limbs.resize(n, 0);
    uint64_t carry = 0;
    for (size_t i = 0; i < n; ++i) {
      uint64_t s = carry + (i < a.limbs.size() ? a.limbs[i] : 0) +
                   (i < b.limbs.size() ? b.limbs[i] : 0);
      r.limbs[i] = (uint32_t)(s % BASE);
      carry = s / BASE;
    }
    if (carry) r.limbs.push_back((uint32_t)carry);
    return r;
  }

  static BigInt sub_abs(const BigInt& a, const BigInt& b) {
    // Assumes |a| >= |b|
    BigInt r;
    r.limbs.resize(a.limbs.size(), 0);
    int64_t borrow = 0;
    for (size_t i = 0; i < a.limbs.size(); ++i) {
      int64_t d = (int64_t)a.limbs[i] - (i < b.limbs.size() ? (int64_t)b.limbs[i] : 0) - borrow;
      if (d < 0) {
        d += (int64_t)BASE;
        borrow = 1;
      } else {
        borrow = 0;
      }
      r.limbs[i] = (uint32_t)d;
    }
    r.trim();
    return r;
  }

  BigInt operator-() const {
    BigInt r = *this;
    r.sign = -r.sign;
    return r;
  }

  friend BigInt operator+(const BigInt& a, const BigInt& b) {
    if (a.sign == 0) return b;
    if (b.sign == 0) return a;
    if (a.sign == b.sign) {
      BigInt r = add_abs(a, b);
      r.sign = a.sign;
      return r;
    }
    int c = cmp_abs(a, b);
    if (c == 0) return BigInt{};
    if (c > 0) {
      BigInt r = sub_abs(a, b);
      r.sign = a.sign;
      return r;
    }
    BigInt r = sub_abs(b, a);
    r.sign = b.sign;
    return r;
  }

  friend BigInt operator-(const BigInt& a, const BigInt& b) { return a + (-b); }

  friend BigInt operator*(const BigInt& a, const BigInt& b) {
    if (a.sign == 0 || b.sign == 0) return BigInt{};
    BigInt r;
    r.sign = a.sign * b.sign;
    r.limbs.assign(a.limbs.size() + b.limbs.size(), 0);
    for (size_t i = 0; i < a.limbs.size(); ++i) {
      uint64_t carry = 0;
      for (size_t j = 0; j < b.limbs.size(); ++j) {
        unsigned __int128 cur =
            (unsigned __int128)r.limbs[i + j] + (unsigned __int128)a.limbs[i] * b.limbs[j] + carry;
        r.limbs[i + j] = (uint32_t)(cur % BASE);
        carry = (uint64_t)(cur / BASE);
      }
      size_t k = i + b.limbs.size();
      while (carry > 0) {
        uint64_t cur = (uint64_t)r.limbs[k] + carry;
        r.limbs[k] = (uint32_t)(cur % BASE);
        carry = cur / BASE;
        ++k;
      }
    }
    r.trim();
    return r;
  }
};

static bool exact_u21_trace_gt_3(const Z5& tr) {
  // Append v_4 = 0 to (tr_0, tr_1, tr_2, tr_3), put c_j = sum_{i=0}^4 v_i v_{(i+j) mod 5}.
  // At zeta_5 = exp(4*pi*i/5), 2*(|tr|^2 - 9) = A + sqrt(5)*B with A = 2*c_0 - c_1 - c_2 - 18
  // and B = c_2 - c_1. Since 2 < sqrt(5) < 3, A + min(2*B, 3*B) > 0 certifies |tr|_{U(2,1)} > 3!
  array<BigInt, 5> v = {BigInt::from_i128(tr[0]), BigInt::from_i128(tr[1]),
                        BigInt::from_i128(tr[2]), BigInt::from_i128(tr[3]), BigInt::from_i128(0)};
  array<BigInt, 3> c{};
  for (int j = 0; j < 3; ++j) {
    BigInt s;
    for (int i = 0; i < 5; ++i) s = s + (v[i] * v[(i + j) % 5]);
    c[j] = s;
  }
  BigInt A = (BigInt::from_i128(2) * c[0]) - c[1] - c[2] - BigInt::from_i128(18);
  BigInt B = c[2] - c[1];
  BigInt lower = A + ((B.sign >= 0) ? (BigInt::from_i128(2) * B) : (BigInt::from_i128(3) * B));
  return lower.sign > 0;
}

static double abs_u21_trace_display(const Z5& tr) {
  // Display-only approximation at zeta_5 -> exp(4*pi*i/5):
  const double ang = 4.0 * acos(-1.0) / 5.0;
  double re = 0.0, im = 0.0;
  for (int k = 0; k < 4; ++k) {
    double c = (double)tr[k];
    re += c * cos(k * ang);
    im += c * sin(k * ang);
  }
  return hypot(re, im);
}

static string sigma_a_word(const string& w, int k) {
  k = mod5(k);
  string bk(k, 'b');
  string Bk(k, 'B');
  string out;
  for (char c : w) {
    if (c == 'a') out += "a" + bk;
    else if (c == 'A') out += Bk + "A";
    else out.push_back(c);
  }
  return red_w(out);
}

static void run_part3() {
  cout << "\n=== [Part 3] Z[zeta_5] Whitehead Shear Intertwiner S_1 on rho_3 & Phi_6 Mod-5 ===\n";
  const Z5 Z0 = {0, 0, 0, 0};
  const Z5 Z1 = {1, 0, 0, 0};
  const Z5 ZETA = {0, 1, 0, 0};
  const Z5 ZETA2 = {0, 0, 1, 0};
  const Z5 ZETA3 = {0, 0, 0, 1};
  const Z5 ZETA4 = {-1, -1, -1, -1};
  const Z5 INV_PHI = {-1, 0, -1, -1};

  MatZ5<3> U3 = {{{Z1, Z0, Z0}, {Z0, ZETA, Z0}, {Z0, Z0, ZETA3}}};
  MatZ5<3> V3 = {{{Z0, Z1, Z0}, {INV_PHI, Z0, Z1}, {INV_PHI, Z0, z_neg(INV_PHI)}}};
  MatZ5<3> U3i = mat_pow(U3, 4), V3i = mat_pow(V3, 4);
  assert(mat_mul(U3, U3i) == mat_id<3>() && mat_mul(V3, V3i) == mat_id<3>());
  assert(det3(V3) == Z1 && det3(U3) == ZETA4 && det3(mat_mul(U3, V3)) == ZETA4);

  // Unit-normalized Whitehead a-shear intertwiner S_1 synced with PartnerEdgesAndShearIntertwiner.lean:
  MatZ5<3> S1{};
  S1[0] = {{Z5{1, 0, 0, 0}, Z5{1, 0, 0, 0}, Z5{0, 1, 1, 0}}};
  S1[1] = {{Z5{0, 1, 0, 0}, Z5{1, 0, 0, 0}, Z5{0, -1, -1, -1}}};
  S1[2] = {{Z5{0, 0, -1, 0}, Z5{1, 1, 1, 1}, Z5{0, -1, 0, -1}}};
  assert(mat_mul(U3, S1) == mat_mul(S1, mat_mul(U3, V3)));
  assert(mat_mul(V3, S1) == mat_mul(S1, V3));
  const Z5 dS1 = det3(S1);
  assert((dS1 == Z5{-3, -6, -4, -2}));
  assert((norm_q_zeta5(dS1) == Z5{125, 0, 0, 0}));
  const Z5 cS1_5 = {10, 20, 15, 5};
  const Z5 cInv = {-3, -6, 1, -7};
  assert(mat_pow(S1, 5) == mat_scale(cS1_5, mat_id<3>()));
  assert((z_mul(cS1_5, cInv) == Z5{25, 0, 0, 0}));
  MatZ5<3> S1_adj25 = mat_scale(cInv, mat_pow(S1, 4));
  assert((mat_mul(S1, S1_adj25) == mat_scale(Z5{25, 0, 0, 0}, mat_id<3>())));
  cout << "  [3A] Verified Whitehead a-shear intertwiner S_1 in M_3(Z[zeta_5]):\n"
       << "       det(U_3)=det(U_3 V_3)=zeta_5^4, det(V_3)=1, det(S_1)=" << z5_str(dS1)
       << " (field norm +125),\n"
       << "       S_1^5 = (10, 20, 15, 5) * I_3, and S_1 * ((-3,-6,1,-7) S_1^4) = 25 * I_3.\n";

  // Enumerate all 52 freely reduced length <= 3 words + {[a, b], abab, ab^-1ab^-1} and their
  // k = 0..4 sigma_a-images (shear exponent reduced mod 5), verifying M^5 == I_3 across all 111
  // distinct cyclically reduced spellings:
  vector<string> seeds = {"abAB", "abab", "aBaB"};
  function<void(string&, int)> gen = [&](string& cur, int L) {
    if ((int)cur.size() == L) {
      seeds.push_back(cur);
      return;
    }
    for (char c : {'a', 'b', 'A', 'B'}) {
      if (!cur.empty() && cur.back() == inv_c(c)) continue;
      cur.push_back(c);
      gen(cur, L);
      cur.pop_back();
    }
  };
  for (int L = 1; L <= 3; ++L) {
    string cur;
    gen(cur, L);
  }
  assert(seeds.size() == 55);

  set<string> orb_roots;
  for (const string& w : seeds) {
    for (int k = 0; k < 5; ++k) {
      string cw = cyc_red_w(sigma_a_word(w, k));
      if (!cw.empty()) orb_roots.insert(cw);
    }
  }
  assert(orb_roots.size() == 111);
  map<size_t, int> by_len;
  for (const string& r : orb_roots) {
    by_len[r.size()]++;
    auto M = eval_mat_word(r, U3, V3, U3i, V3i);
    assert(mat_pow(M, 5) == mat_id<3>());
  }
  assert(by_len[1] == 4 && by_len[2] == 12 && by_len[3] == 28 && by_len[4] == 10 &&
         by_len[5] == 12 && by_len[6] == 10 && by_len[7] == 12);
  cout << "  [3B] Verified rho_3(r)^5 == I_3 across all 111 distinct cyclically reduced spellings\n"
       << "       for k=0..4 (shear exponent mod 5) of G_3 + {[a,b], abab, aBaB} "
       << "(L=1..7: 4,12,28,10,12,10,12).\n";

  // Build Phi_6 : G_4 -> GL_6(Z[zeta_5]):
  MatZ5<6> A6{};
  A6[0][4] = Z1;
  A6[1][0] = Z1;
  A6[2][1] = Z1;
  A6[2][5] = {-1, 0, 0, 0};
  A6[3][2] = Z1;
  A6[4][3] = Z1;
  A6[4][5] = Z1;
  A6[5][5] = Z1;
  MatZ5<6> B6{};
  B6[0][0] = Z1;
  B6[1][1] = ZETA;
  B6[2][2] = ZETA2;
  B6[3][3] = ZETA3;
  B6[4][4] = ZETA4;
  B6[5][5] = Z1;
  MatZ5<6> A6i = mat_pow(A6, 4), B6i = mat_pow(B6, 4);
  assert(mat_mul(A6, A6i) == mat_id<6>() && mat_mul(B6, B6i) == mat_id<6>());

  // Target words: J_2, [J_2, J_2^g], W_BF12, W_64, W_54, W_adian14
  const string J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
  const string W54 = "abaaBabaBaabaaBaabaBabaaBabABAAbABAbAABAAbAABAbABAAbAB";
  auto [A5, B5] = tm_pair("a", "b", 5);
  const string W64 = red_w(A5 + inv_w(B5));
  assert(sigma_a_word(W54, 1) == W64);
  auto [As4, Bs4] = tm_pair("aBAAbb", "BaBAAbba", 4);
  const string W_adian14 = red_w(As4 + inv_w(Bs4));
  assert(W_adian14.size() == 204);

  // BF12 double commutator [q, r] * [s, p^-1] (with y_1 = a B^2 A in exponent 5, so |h| = 11):
  string w_bf12;
  {
    string c = "abAB";
    string d = red_w("a" + c + "A");
    string y1 = "aBBA";
    string t = red_w("B" + y1);
    string h = red_w(d + t);
    assert(h == "aabABABaBBA" && h.size() == 11);
    string k1 = red_w(inv_w(t) + inv_w(y1) + t + y1);
    string k2 = red_w(inv_w(t) + pow_w(y1, -2) + t + pow_w(y1, 2));
    string p = red_w(h + k1 + inv_w(h));
    string q = red_w(pow_w(h, 2) + k2 + pow_w(h, -2));
    string r = red_w(pow_w(h, -2) + pow_w(y1, 2) + pow_w(h, -2));
    string s = red_w(inv_w(h) + y1 + inv_w(h));
    w_bf12 = red_w(comm_group_w(q, r) + comm_group_w(s, inv_w(p)));
  }

  const vector<pair<string, string>> targets = {
      {"J2", J2},
      {"[J2, J2^a]", comm_std_w(J2, conj_w(J2, "a"))},
      {"[J2, J2^b]", comm_std_w(J2, conj_w(J2, "b"))},
      {"[J2, J2^{ab}]", comm_std_w(J2, conj_w(J2, "ab"))},
      {"[J2, J2^{a^2}]", comm_std_w(J2, conj_w(J2, "aa"))},
      {"W_BF12", w_bf12},
      {"W64", W64},
      {"W54", W54},
      {"W_adian14", W_adian14},
  };

  // Verify exact S_1 intertwiner conjugation rho_3(W_54) * S_1 == S_1 * rho_3(W_64):
  auto M3_W54 = eval_mat_word(W54, U3, V3, U3i, V3i);
  auto M3_W64 = eval_mat_word(W64, U3, V3, U3i, V3i);
  assert(mat_mul(M3_W54, S1) == mat_mul(S1, M3_W64));
  const Z5 exp_tr_w54 = {-23328447, 0, -14417775, -14417775};
  assert(mat_tr(M3_W54) == exp_tr_w54 && mat_tr(M3_W64) == exp_tr_w54);

  for (const auto& [nm, w] : targets) {
    auto M3 = eval_mat_word(w, U3, V3, U3i, V3i);
    Z5 tr = mat_tr(M3);
    assert(M3 != mat_id<3>() && exact_u21_trace_gt_3(tr));
    double u21 = abs_u21_trace_display(tr);

    auto M6 = eval_mat_word(w, A6, B6, A6i, B6i);
    // Verify M6 lies in the pure-translation kernel (upper-left 5x5 == I_5):
    for (size_t i = 0; i < 5; ++i)
      for (size_t j = 0; j < 5; ++j) assert(M6[i][j] == (i == j ? Z1 : Z0));
    int nz_trans = 0;
    bool nondiv5 = false;
    for (size_t i = 0; i < 5; ++i) {
      if (M6[i][5] != Z0) {
        nz_trans++;
        if (!z_div5(M6[i][5])) nondiv5 = true;
      }
    }
    if (nm == "W54" || nm == "W64" || nm == "W_adian14") {
      assert(nz_trans == 5 && nondiv5);
    } else if (nm == "J2") {
      assert(nz_trans == 1 && !nondiv5);
    } else if (nm == "W_BF12") {
      assert(nz_trans == 2 && !nondiv5);
    } else if (nm.rfind("[J2,", 0) == 0) {
      assert(nz_trans == 0 && !nondiv5);
    } else {
      assert(false);
    }
    cout << "  [3C] " << left << setw(15) << nm << " (len=" << right << setw(3) << w.size()
         << "): exact BigInt |tr|_U21 > 3 (disp " << scientific << setprecision(3) << u21 << fixed
         << ") | Phi_6 nz_trans=" << nz_trans << ", Z[zeta_5]/(5)=" << (nondiv5 ? "NZ(ord 5)" : "0")
         << "\n";
  }
}

}  // namespace

int main() {
  run_part1();
  run_part2();
  run_part3();
  cout << "\nALL PARTNER-LATTICE, S139 14/16-TYPE EXTENSION, AND SHEAR-INTERTWINER AUDITS PASSED.\n";
  return 0;
}
