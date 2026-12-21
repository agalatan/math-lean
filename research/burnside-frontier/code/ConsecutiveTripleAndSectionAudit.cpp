// ConsecutiveTripleAndSectionAudit.cpp — gemini-6135 (#259, Refs #229)
//
// Exact standalone C++17 verifier for:
//   Part 1: Closing the consecutive-triple star-mark freeness gap of DS12 (FourBoundary.md):
//           - Constructs the 42-vertex Stallings 2-complex Gamma_* of <u_0, u_1, u_2> <= G_2 =
//             <x, y | x^5 = y^5 = (xy)^5 = (xy^-1)^5 = 1> in 4 rounds (6 -> 13 -> 20 -> 31 -> 42
//             vertices, 18 active vertices, 6 x-5-cycles, 6 y-5-cycles, 4 closed decagons each
//             with a private chord).
//           - Solves and verifies exact F_3 cycle potentials (u_0 -> a, u_1 -> b, u_2 -> c, every
//             5-cycle and every closed decagon -> 1 in F_3).
//           - Verifies the stronger 4-step decagon closure across all 42 * 8 = 336 oriented starts
//             (all 80 valid 4-step alternating decagon paths close at length 10 with trivial F_3
//              holonomy, 0 unclosed 4-paths) and verifies that every 3-step alternating decagon
//             walk between active vertices extends to a 4th step and matches its complementary
//             7-step reverse decagon arc in both endpoint and F_3 holonomy. Under the Bass-Serre
//             two-edge-arc Euler bound 10*F = B + 4*I - 2*J => B - 3*sum(k) >= 10 (open score >= 9),
//             eliminating 3 consecutive k=0 turns caps open score at <= 2 < 9, proving
//             <u_0, u_1, u_2> ~= F_3 in G_2 (and u_{i+j} = x^j u_i x^-j shifts all 5 consecutive
//             triples inside G_2 under pi_2, closing DS12 without assuming the shear acts on G_4).
//           - Optional `--emit-lean`: prints the canonical 42-vertex cycle and F_3 potential tables.
//   Part 2: Exact finite-action lower-bound & Dehn upper-bound audit on G_2 and Y_4 -> G_2^5:
//           - Verifies all 13 root families |r| <= 4 of G_4 (including both `abaB` and `abAb`)
//             vanish under all five cyclic retractions pi_0 .. pi_4 : Y_4 -> G_2 (Descent.md §1).
//           - Constructs two explicit finite homomorphisms A, B : G_2 -> Sym(F_11^2 x F_1009)
//             (122,089 points each, following codex-8a7c's cocycle design: 484 relator loop rows
//              in 242 edge variables over F_1009, rank 98, free col i := (i+1)^3 mod 1009, with
//              explicit verification on all 484 defining relator loops x^5, y^5, (xy)^5, (xy^-1)^5).
//           - Certifies exact lower bounds via finite homomorphisms A, B (never relying on
//             non-confluent greedy `reduce_fast` for distinctness, while using `reduce_fast` for
//             valid upper bounds):
//               * <u_0, u_1, u_2> <= G_2: A x B on shift 2 separates all 117,187 F_3 words of
//                 length <= 7 (default) and all 585,937 of length <= 8 (`--deep`, 0 collisions).
//               * <u_0, u_1, u_2, u_3> = ker(phi : G_2 -> Z/5Z) at radius 6 (156,865 F_4 words):
//                 A on shift 2 gives lower bound >= 156,841 distinct elements and `reduce_fast`
//                 gives matching upper bound <= 156,841 (exact #B_6 = 156,841, 24 relations from
//                 R_+ = bcdabcDCCBBA and R_- = bcDCBcdabCBA), while A certifies pi_0(w_12) =
//                 (x^-2 y)^5 != 1 in G_2 (permutation order 11,099 = 11 * 1009 in A).
//               * Joint Pi = (pi_0..pi_4) : F_5 -> G_2^5 on all 664,301 reduced F_5 half-words of
//                 length <= 6: A on shifts (2, 0, 3) separates all 664,301 half-words (0 collisions,
//                 proving no nontrivial 5-mark relation of F_5-length <= 12 exists in G_4).
//               * Verifies W_20 = [S_1, R_{-1}] (20 marks, 166 F_2 letters) vanishes across all 5
//                 retractions, while A certifies permutation orders 11,099 for pi_3(S_1) and 1,009
//                 for pi_2(R_{-1}) in Sym(F_11^2 x F_1009), and checks the H_3(F_5) Fox Jacobian
//                 ranks (106 on G_4, 107 with S_1, R_{-1} dependent on G_4 + S_1, 108 with J_2;
//                 v_i |-> (0, 1, 0)).
//   Part 3: Independent verification of the three coarse edge-orbit rows on q = AABAb and cells
//           (220, 103, 213, 110) + reflections in Sections.md §2 (SC2), confirming the singleton
//           cut-2 crossings at 220 and 110 and the 2-crossing cut-0 shear pair 120 -> 010.
//
// Build & run (zero warnings):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror \
//     research/burnside-frontier/code/ConsecutiveTripleAndSectionAudit.cpp -o /tmp/ctsa && /tmp/ctsa

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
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
#include <vector>

using namespace std;

// ---------------------------------------------------------------------------
// Free group reduction helpers (case-paired letters a/A, b/B, c/C, d/D, e/E)
// ---------------------------------------------------------------------------
static inline char inv_ch(char c) {
  return (c >= 'a' && c <= 'z') ? char(c - 'a' + 'A') : char(c - 'A' + 'a');
}

static string red_free(const string& w) {
  string st;
  st.reserve(w.size());
  for (char c : w) {
    if (!st.empty() && st.back() == inv_ch(c)) st.pop_back();
    else st.push_back(c);
  }
  return st;
}

static string inv_free(const string& w) {
  string r;
  r.reserve(w.size());
  for (auto it = w.rbegin(); it != w.rend(); ++it) r.push_back(inv_ch(*it));
  return r;
}

static string mul_free(const string& a, const string& b) {
  return red_free(a + b);
}

// ---------------------------------------------------------------------------
// C_5 * C_5 alternating syllable arithmetic ('A'+1..4 for x^e, 'I'+1..4 for y^e)
// ---------------------------------------------------------------------------
static inline bool is_x(char c) { return c < 'I'; }
static inline int exp_of(char c) { return is_x(c) ? (c - 'A') : (c - 'I'); }
static inline char mk_syl(bool x, int e) {
  e = ((e % 5) + 5) % 5;
  return char((x ? 'A' : 'I') + e);
}

static string mul_s(const string& a, const string& b) {
  string r = a;
  for (char c : b) {
    if (!r.empty() && is_x(r.back()) == is_x(c)) {
      int ne = (exp_of(r.back()) + exp_of(c)) % 5;
      if (ne == 0) r.pop_back();
      else r.back() = mk_syl(is_x(c), ne);
    } else {
      r.push_back(c);
    }
  }
  return r;
}

static string inv_s(const string& a) {
  string r;
  r.reserve(a.size());
  for (int i = int(a.size()) - 1; i >= 0; i--)
    r.push_back(mk_syl(is_x(a[i]), 5 - exp_of(a[i])));
  return r;
}

static string parse_xy(const string& s) {
  string r;
  for (char c : s) {
    if (c == 'x' || c == 'a') r = mul_s(r, string(1, mk_syl(true, 1)));
    else if (c == 'X' || c == 'A') r = mul_s(r, string(1, mk_syl(true, 4)));
    else if (c == 'y' || c == 'b') r = mul_s(r, string(1, mk_syl(false, 1)));
    else if (c == 'Y' || c == 'B') r = mul_s(r, string(1, mk_syl(false, 4)));
  }
  return r;
}

static string fmt_xy(const string& w) {
  if (w.empty()) return "1";
  string out;
  for (char c : w) {
    bool x = is_x(c);
    int e = exp_of(c);
    if (e <= 2) out.append(e, x ? 'x' : 'y');
    else out.append(5 - e, x ? 'X' : 'Y');
  }
  return out;
}

static inline int mod5(int x) { return ((x % 5) + 5) % 5; }
static inline int mod_p(int x, int p) { int r = x % p; return r < 0 ? r + p : r; }

static int pow_mod(int a, int e, int m) {
  int64_t r = 1, b = mod_p(a, m);
  while (e > 0) {
    if (e & 1) r = (r * b) % m;
    b = (b * b) % m;
    e >>= 1;
  }
  return int(r);
}

// ---------------------------------------------------------------------------
// Part 1: 42-Vertex Locally Convex Core Gamma_* & 4-Step Decagon Closure
// ---------------------------------------------------------------------------
struct CoreBuilder {
  vector<int> parent;
  vector<pair<int, int>> x_edges, y_edges;
  map<int, int> x_next, x_prev, y_next, y_prev;

  int new_v() {
    int v = int(parent.size());
    parent.push_back(v);
    return v;
  }

  int find(int v) {
    while (parent[v] != v) {
      parent[v] = parent[parent[v]];
      v = parent[v];
    }
    return v;
  }

  void unite(int a, int b) {
    a = find(a);
    b = find(b);
    if (a != b) parent[max(a, b)] = min(a, b);
  }

  void add_5cycle(bool is_y, array<int, 5> cyc) {
    auto& ed = is_y ? y_edges : x_edges;
    for (int i = 0; i < 5; i++) ed.push_back({find(cyc[i]), find(cyc[(i + 1) % 5])});
  }

  void fold() {
    while (true) {
      bool changed = false;
      for (auto* ed : {&x_edges, &y_edges}) {
        map<int, int> fwd, bwd;
        vector<pair<int, int>> ne;
        for (auto [u, v] : *ed) {
          u = find(u);
          v = find(v);
          ne.push_back({u, v});
          auto itf = fwd.find(u);
          if (itf != fwd.end() && itf->second != v) {
            int a = find(itf->second), b = find(v);
            if (a != b) { unite(a, b); changed = true; }
          } else {
            fwd[u] = v;
          }
          auto itb = bwd.find(v);
          if (itb != bwd.end() && itb->second != u) {
            int a = find(itb->second), b = find(u);
            if (a != b) { unite(a, b); changed = true; }
          } else {
            bwd[v] = u;
          }
        }
        set<pair<int, int>> uniq;
        for (auto [u, v] : ne) uniq.insert({find(u), find(v)});
        ed->assign(uniq.begin(), uniq.end());
      }
      if (!changed) break;
    }
    x_next.clear(); x_prev.clear();
    for (auto [u, v] : x_edges) {
      assert(!x_next.count(u) && !x_prev.count(v));
      x_next[u] = v; x_prev[v] = u;
    }
    y_next.clear(); y_prev.clear();
    for (auto [u, v] : y_edges) {
      assert(!y_next.count(u) && !y_prev.count(v));
      y_next[u] = v; y_prev[v] = u;
    }
  }

  int step1(int u, int t, int sg) const {
    const auto& mp = (t == 0) ? (sg == 1 ? x_next : x_prev) : (sg == 1 ? y_next : y_prev);
    auto it = mp.find(u);
    return (it == mp.end()) ? -1 : it->second;
  }

  int ensure_step1(int u, int t, int sg) {
    u = find(u);
    int nx = step1(u, t, sg);
    if (nx != -1) return nx;
    array<int, 5> cyc = {u, new_v(), new_v(), new_v(), new_v()};
    add_5cycle(t == 1, cyc);
    fold();
    return step1(find(u), t, sg);
  }

  vector<tuple<int, int, int, int>> find_unclosed_kpaths(int k_steps) const {
    set<int> vs;
    for (auto [u, _] : x_next) vs.insert(u);
    for (auto [u, _] : y_next) vs.insert(u);
    vector<tuple<int, int, int, int>> unc;
    for (int u0 : vs) {
      for (int t0 : {0, 1}) {
        for (int sx : {-1, 1}) {
          for (int sy : {-1, 1}) {
            int cur = u0, t = t0;
            bool ok = true;
            for (int k = 0; k < k_steps; k++) {
              int nx = step1(cur, t, t == 0 ? sx : sy);
              if (nx == -1) { ok = false; break; }
              cur = nx; t = 1 - t;
            }
            if (!ok) continue;
            int cur10 = u0, t10 = t0;
            bool ok10 = true;
            for (int k = 0; k < 10; k++) {
              int nx = step1(cur10, t10, t10 == 0 ? sx : sy);
              if (nx == -1) { ok10 = false; break; }
              cur10 = nx; t10 = 1 - t10;
            }
            if (!(ok10 && cur10 == u0)) unc.push_back({u0, t0, sx, sy});
          }
        }
      }
    }
    return unc;
  }
};

static void run_part1_core_and_four_step_closure(bool emit_lean) {
  cout << "=== Part 1: 42-Vertex Core Gamma_* & 4-Step Decagon Closure / 3-to-7 Splice ===\n";
  CoreBuilder g;
  for (int i = 0; i < 6; i++) g.new_v();
  g.add_5cycle(false, {0, 1, 2, 3, 4});
  g.add_5cycle(true, {0, 3, 1, 5, 2});
  g.fold();

  const array<tuple<int, int, int, int, int>, 5> expected_rounds = {{
    {6, 4, 1, 1, 8},
    {13, 7, 2, 2, 8},
    {20, 10, 3, 3, 8},
    {31, 14, 4, 5, 4},
    {42, 18, 6, 6, 0},
  }};

  int rd = 0;
  while (true) {
    auto unc6 = g.find_unclosed_kpaths(6);
    auto unc4 = g.find_unclosed_kpaths(4);
    set<int> vs, act;
    for (auto [u, _] : g.x_next) vs.insert(u);
    for (auto [u, _] : g.y_next) {
      vs.insert(u);
      if (g.x_next.count(u)) act.insert(u);
    }
    cout << "  Round " << rd << ": verts=" << vs.size() << ", active=" << act.size()
         << ", x_5cycs=" << g.x_edges.size() / 5 << ", y_5cycs=" << g.y_edges.size() / 5
         << ", unclosed_6paths=" << unc6.size() << ", unclosed_4paths=" << unc4.size() << "\n";
    assert(rd < 5);
    assert(make_tuple(int(vs.size()), int(act.size()), int(g.x_edges.size() / 5),
                      int(g.y_edges.size() / 5), int(unc6.size())) == expected_rounds[rd]);
    if (unc6.empty()) {
      assert(unc4.empty());
      break;
    }
    rd++;
    auto [u0, t0, sx, sy] = unc6[0];
    int cur = g.find(u0), t = t0;
    for (int k = 0; k < 9; k++) {
      cur = g.ensure_step1(cur, t, t == 0 ? sx : sy);
      t = 1 - t;
    }
    int sg = (t == 0 ? sx : sy);
    int nx = g.step1(cur, t, sg);
    if (nx != -1) {
      g.unite(nx, u0);
      g.fold();
    } else {
      u0 = g.find(u0);
      int pv = g.step1(u0, t, -sg);
      if (pv != -1) {
        g.unite(pv, cur);
        g.fold();
      } else {
        array<int, 5> cyc = (sg == 1)
            ? array<int, 5>{cur, u0, g.new_v(), g.new_v(), g.new_v()}
            : array<int, 5>{u0, cur, g.new_v(), g.new_v(), g.new_v()};
        g.add_5cycle(t == 1, cyc);
        g.fold();
      }
    }
  }
  for (int i = 0; i < 6; i++) assert(g.find(i) == i);

  // Re-index active vertices as 0..17 (keeping 0..5) and passive vertices as 18..41:
  set<int> vs_all, act_set;
  for (auto [u, _] : g.x_next) vs_all.insert(u);
  for (auto [u, _] : g.y_next) {
    vs_all.insert(u);
    if (g.x_next.count(u)) act_set.insert(u);
  }
  map<int, int> relabel;
  vector<int> inv_label;
  for (int i = 0; i < 6; i++) {
    assert(act_set.count(i));
    relabel[i] = int(inv_label.size());
    inv_label.push_back(i);
  }
  for (int u : act_set) {
    if (!relabel.count(u)) {
      relabel[u] = int(inv_label.size());
      inv_label.push_back(u);
    }
  }
  assert(inv_label.size() == 18);
  for (int u : vs_all) {
    if (!relabel.count(u)) {
      relabel[u] = int(inv_label.size());
      inv_label.push_back(u);
    }
  }
  assert(inv_label.size() == 42);

  auto extract_cycles = [&](const map<int, int>& mp) {
    set<int> seen;
    vector<array<int, 5>> cycs;
    for (int u_new = 0; u_new < 42; u_new++) {
      int u_old = inv_label[u_new];
      if (!mp.count(u_old) || seen.count(u_new)) continue;
      array<int, 5> c;
      int cur = u_old;
      for (int k = 0; k < 5; k++) {
        int cn = relabel[cur];
        c[k] = cn;
        seen.insert(cn);
        cur = mp.at(cur);
      }
      assert(relabel[cur] == c[0]);
      cycs.push_back(c);
    }
    return cycs;
  };

  auto x_cycs = extract_cycles(g.x_next);
  auto y_cycs = extract_cycles(g.y_next);
  assert(x_cycs.size() == 6 && y_cycs.size() == 6);

  vector<pair<int, int>> x_slot(42, {-1, -1}), y_slot(42, {-1, -1});
  for (int ci = 0; ci < 6; ci++) {
    for (int p = 0; p < 5; p++) {
      assert(x_slot[x_cycs[ci][p]].first == -1);
      x_slot[x_cycs[ci][p]] = {ci, p};
      assert(y_slot[y_cycs[ci][p]].first == -1);
      y_slot[y_cycs[ci][p]] = {ci, p};
    }
  }
  for (int v = 0; v < 42; v++) {
    bool is_act = (x_slot[v].first != -1 && y_slot[v].first != -1);
    assert(is_act == (v < 18));
  }

  auto step_clean = [&](int v, int t, int m) -> int {
    auto [ci, pos] = (t == 0) ? x_slot[v] : y_slot[v];
    if (ci == -1) return -1;
    const auto& cyc = (t == 0) ? x_cycs[ci] : y_cycs[ci];
    return cyc[mod5(pos + m)];
  };

  // Enumerate all distinct closed decagons in Gamma_*:
  set<set<tuple<int, int, int>>> seen_dec;
  vector<vector<tuple<int, int, int>>> decagons;
  for (int v0 = 0; v0 < 42; v0++) {
    for (int sx : {-1, 1}) {
      for (int sy : {-1, 1}) {
        int cur = v0, t = 0;
        vector<tuple<int, int, int>> pth;
        bool ok = true;
        for (int k = 0; k < 10; k++) {
          int nx = step_clean(cur, t, t == 0 ? sx : sy);
          if (nx == -1) { ok = false; break; }
          pth.push_back({cur, t, nx});
          cur = nx; t = 1 - t;
        }
        if (ok && cur == v0) {
          set<tuple<int, int, int>> key;
          for (auto [a, tt, b] : pth) key.insert({min(a, b), tt, max(a, b)});
          if (seen_dec.insert(key).second) decagons.push_back(pth);
        }
      }
    }
  }
  assert(decagons.size() == 4);

  // Solve F_3 cycle potentials P_X[6][5], P_Y[6][5] iteratively on private chords:
  string P_X[6][5], P_Y[6][5];
  assert((y_cycs[0] == array<int, 5>{0, 3, 1, 5, 2}));
  P_Y[0][0] = "";
  P_Y[0][2] = "a";
  P_Y[0][4] = "ab";
  P_Y[0][1] = "abc";
  P_Y[0][3] = "abc";

  auto edge_w = [&](int u, int t, int v) -> string {
    auto [ci, pu] = (t == 0) ? x_slot[u] : y_slot[u];
    auto [cj, pv] = (t == 0) ? x_slot[v] : y_slot[v];
    assert(ci == cj && ci != -1);
    const string& su = (t == 0) ? P_X[ci][pu] : P_Y[ci][pu];
    const string& sv = (t == 0) ? P_X[ci][pv] : P_Y[ci][pv];
    return mul_free(inv_free(su), sv);
  };

  bool slot_fixed[2][6][5] = {};
  for (int p = 0; p < 5; p++) {
    slot_fixed[0][0][p] = true;
    slot_fixed[1][0][p] = true;
  }
  for (int ci = 1; ci < 6; ci++) {
    slot_fixed[0][ci][0] = true;
    slot_fixed[1][ci][0] = true;
  }
  vector<bool> dec_solved(4, false);
  for (int pass = 0; pass < 4; pass++) {
    int best_di = -1, best_cnt = 1000, best_k = -1;
    bool best_is_v = true;
    for (int di = 0; di < 4; di++) {
      if (dec_solved[di]) continue;
      map<tuple<int, int, int>, vector<pair<int, bool>>> visits;
      for (int k = 0; k < 10; k++) {
        auto [u, t, v] = decagons[di][k];
        auto [ci, pu] = (t == 0) ? x_slot[u] : y_slot[u];
        auto [cj, pv] = (t == 0) ? x_slot[v] : y_slot[v];
        assert(ci == cj);
        if (!slot_fixed[t][ci][pu]) visits[{t, ci, pu}].push_back({k, false});
        if (!slot_fixed[t][ci][pv]) visits[{t, ci, pv}].push_back({k, true});
      }
      for (auto& [sl, vec] : visits) {
        if (vec.size() == 1 && int(visits.size()) < best_cnt) {
          best_cnt = int(visits.size());
          best_di = di;
          best_k = vec[0].first;
          best_is_v = vec[0].second;
        }
      }
    }
    assert(best_di != -1);
    auto [up, tp, vp] = decagons[best_di][best_k];
    auto [cip, pup] = (tp == 0) ? x_slot[up] : y_slot[up];
    auto [cjp, pvp] = (tp == 0) ? x_slot[vp] : y_slot[vp];
    (void)cjp;
    tuple<int, int, int> piv_sl = {tp, cip, best_is_v ? pvp : pup};
    for (int k = 0; k < 10; k++) {
      auto [u, t, v] = decagons[best_di][k];
      auto [ci, pu] = (t == 0) ? x_slot[u] : y_slot[u];
      auto [cj, pv] = (t == 0) ? x_slot[v] : y_slot[v];
      if (make_tuple(t, ci, pu) != piv_sl) slot_fixed[t][ci][pu] = true;
      if (make_tuple(t, cj, pv) != piv_sl) slot_fixed[t][cj][pv] = true;
    }
    string prod;
    for (int off = 1; off < 10; off++) {
      auto [u, t, v] = decagons[best_di][(best_k + off) % 10];
      prod = mul_free(prod, edge_w(u, t, v));
    }
    string& su = (tp == 0) ? P_X[cip][pup] : P_Y[cip][pup];
    string& sv = (tp == 0) ? P_X[cip][pvp] : P_Y[cip][pvp];
    if (best_is_v) sv = mul_free(su, inv_free(prod));
    else su = mul_free(sv, prod);
    slot_fixed[get<0>(piv_sl)][get<1>(piv_sl)][get<2>(piv_sl)] = true;
    dec_solved[best_di] = true;
  }

  assert(mul_free(edge_w(0, 1, 1), edge_w(1, 0, 0)) == "a");
  assert(mul_free(mul_free(edge_w(0, 0, 1), edge_w(1, 1, 2)), edge_w(2, 0, 0)) == "b");
  assert(mul_free(mul_free(edge_w(0, 0, 2), edge_w(2, 1, 3)), edge_w(3, 0, 0)) == "c");
  for (int di = 0; di < 4; di++) {
    string w;
    for (auto [u, t, v] : decagons[di]) w = mul_free(w, edge_w(u, t, v));
    assert(w.empty());
  }
  cout << "  Verified F_3 cycle potentials: u_0->a, u_1->b, u_2->c, 12/12 5-cycles=1, 4/4 decagons=1.\n";

  // Stronger 4-step closure + trivial F_3 holonomy across all 42 * 8 = 336 oriented starts:
  auto trace_alt = [&](int v0, int t0, int sx, int sy, int len) -> pair<int, string> {
    int cur = v0, t = t0;
    string hol;
    for (int k = 0; k < len; k++) {
      int nx = step_clean(cur, t, t == 0 ? sx : sy);
      if (nx == -1) return {-1, ""};
      hol = mul_free(hol, edge_w(cur, t, nx));
      cur = nx;
      t = 1 - t;
    }
    return {cur, hol};
  };

  int closed_4 = 0, unclosed_4 = 0;
  for (int v0 = 0; v0 < 42; v0++) {
    for (int t0 : {0, 1}) {
      for (int sx : {-1, 1}) {
        for (int sy : {-1, 1}) {
          auto [v4, _h4] = trace_alt(v0, t0, sx, sy, 4);
          if (v4 == -1) continue;
          auto [v10, h10] = trace_alt(v0, t0, sx, sy, 10);
          if (v10 == v0 && h10.empty()) closed_4++;
          else unclosed_4++;
        }
      }
    }
  }
  assert(closed_4 == 80 && unclosed_4 == 0);
  cout << "  Verified stronger 4-step decagon closure across 42 vertices: closed=" << closed_4
       << " (4 decagons x 20, all with trivial F_3 holonomy), unclosed=" << unclosed_4 << ".\n";

  // Verify 3-step active-endpoint extension and 7-step holonomy-preserving splice:
  int active_3paths = 0;
  for (int v0 = 0; v0 < 18; v0++) {
    for (int t0 : {0, 1}) {
      for (int sx : {-1, 1}) {
        for (int sy : {-1, 1}) {
          auto [v3, h3] = trace_alt(v0, t0, sx, sy, 3);
          if (v3 < 0 || v3 >= 18) continue;
          active_3paths++;
          auto [v4, _h4] = trace_alt(v0, t0, sx, sy, 4);
          assert(v4 != -1);
          auto [v10, h10] = trace_alt(v0, t0, sx, sy, 10);
          assert(v10 == v0 && h10.empty());
          auto [v7, h7] = trace_alt(v0, 1 - t0, -sx, -sy, 7);
          assert(v7 == v3 && h7 == h3);
        }
      }
    }
  }
  assert(active_3paths == 80);
  cout << "  Verified all " << active_3paths
       << " active-to-active 3-step decagon arcs extend to 4 steps and splice to matching 7-step arcs\n"
       << "    => 0 runs of three k=0 turns => open score <= 2 < 9 under 10*F = B + 4*I - 2*J.\n";

  if (emit_lean) {
    cout << "\n--- BEGIN LEAN TABLES ---\n";
    cout << "X_CYCLES:\n";
    for (auto& c : x_cycs)
      cout << "  #[" << c[0] << ", " << c[1] << ", " << c[2] << ", " << c[3] << ", " << c[4] << "],\n";
    cout << "Y_CYCLES:\n";
    for (auto& c : y_cycs)
      cout << "  #[" << c[0] << ", " << c[1] << ", " << c[2] << ", " << c[3] << ", " << c[4] << "],\n";
    cout << "P_X:\n";
    for (int ci = 0; ci < 6; ci++) {
      cout << "  #[";
      for (int p = 0; p < 5; p++) cout << "\"" << P_X[ci][p] << "\"" << (p < 4 ? ", " : "");
      cout << "],\n";
    }
    cout << "P_Y:\n";
    for (int ci = 0; ci < 6; ci++) {
      cout << "  #[";
      for (int p = 0; p < 5; p++) cout << "\"" << P_Y[ci][p] << "\"" << (p < 4 ? ", " : "");
      cout << "],\n";
    }
    cout << "--- END LEAN TABLES ---\n";
  }
}

// ---------------------------------------------------------------------------
// Part 2: Finite G_2 Homomorphisms on F_11^2 x F_1009 & Dehn Upper-Bound Audit
// ---------------------------------------------------------------------------
struct FiniteG2CocycleAction {
  static constexpr int P = 1009;
  // Precomputed action of the 8 syllable symbols ('A'+1..4 for x^1..4, 'I'+1..4 for y^1..4)
  // on basepoint idx = 11*s + t in 0..120: next_idx[sym][idx] and cocycle delta[sym][idx] mod 1009.
  array<array<int, 121>, 8> nxt{};
  array<array<int, 121>, 8> del{};
  int rank_equations = 0;

  static int syl_idx(char c) {
    return is_x(c) ? (exp_of(c) - 1) : (4 + exp_of(c) - 1);
  }

  FiniteG2CocycleAction(int mx_s, int mx_t, int my_s, int my_t) {
    const int imx_s = pow_mod(mx_s, 9, 11), imx_t = pow_mod(mx_t, 9, 11);
    const int imy_s = pow_mod(my_s, 9, 11), imy_t = pow_mod(my_t, 9, 11);

    auto step_unit = [&](int s, int t, char ch) -> tuple<int, int, int, int> {
      if (ch == 'x') {
        int ns = (mx_s * s) % 11, nt = (mx_t * t) % 11;
        return {ns, nt, 11 * s + t, +1};
      } else if (ch == 'X') {
        int ns = (imx_s * s) % 11, nt = (imx_t * t) % 11;
        return {ns, nt, 11 * ns + nt, -1};
      } else if (ch == 'y') {
        int ns = (my_s * s + 1) % 11, nt = (my_t * t + my_s * s + 1) % 11;
        return {ns, nt, 121 + 11 * s + t, +1};
      } else {
        int ns = mod_p(imy_s * (s - 1), 11);
        int nt = mod_p(imy_t * (t - s), 11);
        assert((my_s * ns + 1) % 11 == s && (my_t * nt + my_s * ns + 1) % 11 == t);
        return {ns, nt, 121 + 11 * ns + nt, -1};
      }
    };

    // Assemble all 484 relator loop equations in 242 edge variables over F_1009:
    vector<array<int, 242>> piv_row(242);
    vector<bool> has_piv(242, false);
    for (int s0 = 0; s0 < 11; s0++) {
      for (int t0 = 0; t0 < 11; t0++) {
        for (const char* rel : {"xxxxx", "yyyyy", "xyxyxyxyxy", "xYxYxYxYxY"}) {
          array<int, 242> row{};
          int s = s0, t = t0;
          for (int k = 0; rel[k]; k++) {
            auto [ns, nt, col, sgn] = step_unit(s, t, rel[k]);
            row[col] = mod_p(row[col] + sgn, P);
            s = ns; t = nt;
          }
          assert(s == s0 && t == t0);
          for (int c = 0; c < 242; c++) {
            if (!row[c]) continue;
            if (!has_piv[c]) {
              int inv = pow_mod(row[c], P - 2, P);
              for (int j = c; j < 242; j++) row[j] = (row[j] * inv) % P;
              piv_row[c] = row;
              has_piv[c] = true;
              rank_equations++;
              break;
            }
            int fac = row[c];
            for (int j = c; j < 242; j++)
              row[j] = mod_p(row[j] - fac * piv_row[c][j], P);
          }
        }
      }
    }

    // Set free column i (0-based) to (i+1)^3 mod 1009 and back-substitute:
    array<int, 242> val{};
    for (int c = 0; c < 242; c++) {
      if (!has_piv[c]) val[c] = pow_mod(c + 1, 3, P);
    }
    for (int c = 241; c >= 0; c--) {
      if (has_piv[c]) {
        int acc = 0;
        for (int j = c + 1; j < 242; j++) acc = (acc + piv_row[c][j] * val[j]) % P;
        val[c] = mod_p(-acc, P);
      }
    }

    // Precompute unit steps and powers 1..4 for x and y:
    for (int s0 = 0; s0 < 11; s0++) {
      for (int t0 = 0; t0 < 11; t0++) {
        int id0 = 11 * s0 + t0;
        for (int isY = 0; isY < 2; isY++) {
          char unit_ch = isY ? 'y' : 'x';
          int s = s0, t = t0, z = 0;
          for (int e = 1; e <= 5; e++) {
            auto [ns, nt, col, sgn] = step_unit(s, t, unit_ch);
            z = mod_p(z + sgn * val[col], P);
            s = ns; t = nt;
            if (e <= 4) {
              int sym = isY * 4 + (e - 1);
              nxt[sym][id0] = 11 * s + t;
              del[sym][id0] = z;
            } else {
              assert(s == s0 && t == t0 && z == 0);
            }
          }
        }
      }
    }

    // Explicitly verify ALL 4 defining G_2 relators act as the identity on all 121 basepoints:
    for (const char* rel : {"xxxxx", "yyyyy", "xyxyxyxyxy", "xYxYxYxYxY"}) {
      string sw = parse_xy(rel);
      for (int id0 = 0; id0 < 121; id0++) {
        auto [id1, dz] = apply_word(id0, 0, sw);
        assert(id1 == id0 && dz == 0);
      }
    }
  }

  pair<int, int> apply_word(int id, int z, const string& sw) const {
    for (char c : sw) {
      int sym = syl_idx(c);
      z += del[sym][id];
      if (z >= P) z -= P;
      id = nxt[sym][id];
    }
    return {id, z};
  }

  int64_t permutation_order(const string& sw) const {
    int64_t ord = 1;
    for (int i = 0; i < 121; ++i) {
      int t = i, z = 0, k = 0;
      do {
        tie(t, z) = apply_word(t, z, sw);
        ++k;
      } while (t != i);
      ord = lcm(ord, int64_t(k) * (z == 0 ? 1 : P));
    }
    return ord;
  }

  // Pack image of 5 starts (0, t, 0), t = 0..4, into a single 128-bit or 5-uint32 tuple:
  struct Eval5 {
    array<uint32_t, 5> pt;
    bool operator==(const Eval5& o) const { return pt == o.pt; }
  };

  Eval5 init5() const {
    Eval5 e;
    for (int t = 0; t < 5; t++) e.pt[t] = uint32_t(t * P); // id = t (s=0,t), z = 0
    return e;
  }

  Eval5 step5(const Eval5& cur, const string& sw) const {
    Eval5 out;
    for (int t = 0; t < 5; t++) {
      int id = int(cur.pt[t] / P), z = int(cur.pt[t] % P);
      auto [nid, nz] = apply_word(id, z, sw);
      out.pt[t] = uint32_t(nid * P + nz);
    }
    return out;
  }
};

struct Eval5PairHash {
  size_t operator()(const pair<FiniteG2CocycleAction::Eval5, FiniteG2CocycleAction::Eval5>& p) const {
    uint64_t h = 14695981039346656037ULL;
    for (uint32_t v : p.first.pt) { h ^= v; h *= 1099511628211ULL; }
    for (uint32_t v : p.second.pt) { h ^= v; h *= 1099511628211ULL; }
    return size_t(h);
  }
};

struct Eval5Hash {
  size_t operator()(const FiniteG2CocycleAction::Eval5& e) const {
    uint64_t h = 14695981039346656037ULL;
    for (uint32_t v : e.pt) { h ^= v; h *= 1099511628211ULL; }
    return size_t(h);
  }
};

struct Eval5Triple {
  FiniteG2CocycleAction::Eval5 e2, e0, e3;
  bool operator==(const Eval5Triple& o) const {
    return e2 == o.e2 && e0 == o.e0 && e3 == o.e3;
  }
};

struct Eval5TripleHash {
  size_t operator()(const Eval5Triple& t) const {
    uint64_t h = 14695981039346656037ULL;
    for (uint32_t v : t.e2.pt) { h ^= v; h *= 1099511628211ULL; }
    for (uint32_t v : t.e0.pt) { h ^= v; h *= 1099511628211ULL; }
    for (uint32_t v : t.e3.pt) { h ^= v; h *= 1099511628211ULL; }
    return size_t(h);
  }
};

// Greedy Dehn reducer on G_2: used ONLY for valid upper bounds (equal reduced strings => equal
// elements in G_2). As noted by codex-8a7c, `reduce_fast` is not confluent (`YxYxxyxy` vs
// `XyXyXXYXYX`), so lower bounds on distinct elements are certified strictly by FiniteG2CocycleAction!
struct G2DehnReducer {
  vector<string> rots;
  vector<pair<string, string>> rules[256];

  static int h3(char a, char b, char c) {
    return int(((unsigned(a) * 31u + unsigned(b)) * 31u + unsigned(c)) & 255u);
  }

  G2DehnReducer() {
    for (string base : {"xyxyxyxyxy", "XYXYXYXYXY", "xYxYxYxYxY", "XyXyXyXyXy"}) {
      string w = parse_xy(base);
      for (int i = 0; i < 10; i++) rots.push_back(w.substr(i) + w.substr(0, i));
    }
    for (const string& r : rots) {
      for (int k = 5; k <= 10; k++) {
        rules[h3(r[1], r[2], r[3])].push_back({r.substr(0, k), inv_s(r.substr(k))});
      }
    }
  }

  string reduce_fast(string w) const {
    while (true) {
      bool changed = false;
      int L = int(w.size());
      for (int i = 0; i + 5 <= L && !changed; i++) {
        int key = h3(w[i + 1], w[i + 2], w[i + 3]);
        for (const auto& [u, v] : rules[key]) {
          int k = int(u.size());
          if (i + k > L) continue;
          if (is_x(w[i]) != is_x(u[0]) || is_x(w[i + k - 1]) != is_x(u[k - 1])) continue;
          int lrem = (exp_of(w[i]) - exp_of(u[0]) + 5) % 5;
          int rrem = (exp_of(w[i + k - 1]) - exp_of(u[k - 1]) + 5) % 5;
          int new_slice = (10 - k) + (lrem != 0) + (rrem != 0);
          if (new_slice > k) continue;
          bool mid_ok = true;
          for (int m = 1; m < k - 1; m++) {
            if (w[i + m] != u[m]) { mid_ok = false; break; }
          }
          if (!mid_ok) continue;
          string nw = w.substr(0, i);
          if (lrem != 0) nw = mul_s(nw, string(1, mk_syl(is_x(w[i]), lrem)));
          nw = mul_s(nw, v);
          if (rrem != 0) nw = mul_s(nw, string(1, mk_syl(is_x(w[i + k - 1]), rrem)));
          nw = mul_s(nw, w.substr(i + k));
          if (int(nw.size()) < L || (int(nw.size()) == L && nw < w)) {
            w = std::move(nw);
            changed = true;
            break;
          }
        }
      }
      if (!changed) return w;
    }
  }
};

static void run_part2_finite_actions_and_five_retractions(bool deep) {
  cout << "=== Part 2: Finite G_2 Actions on F_11^2 x F_1009 & Five-Retraction Y_4 -> G_2^5 Audit ===\n";
  FiniteG2CocycleAction actA(3, 9, 9, 4);
  FiniteG2CocycleAction actB(3, 5, 9, 3);
  G2DehnReducer solver;
  assert(actA.rank_equations == 98 && actB.rank_equations == 98);
  cout << "  Constructed & verified finite G_2 homomorphisms A, B -> Sym(F_11^2 x F_1009)\n"
       << "    (122,089 pts each, cocycle rank 98/242, all 484 defining relator loops = id).\n";

  // Verify codex-8a7c's non-confluence calibration pair for reduce_fast agrees in both A and B:
  string nc1 = parse_xy("YxYxxyxy"), nc2 = parse_xy("XyXyXXYXYX");
  assert(solver.reduce_fast(nc1) != solver.reduce_fast(nc2));
  assert(solver.reduce_fast(mul_s(nc1, inv_s(nc2))).empty());
  assert(actA.step5(actA.init5(), nc1) == actA.step5(actA.init5(), nc2));
  assert(actB.step5(actB.init5(), nc1) == actB.step5(actB.init5(), nc2));

  // Verify all 13 root families |r| <= 4 of G_4 (with both `abaB` and `abAb`) vanish under pi_0..pi_4:
  const array<string, 5> r_base = {parse_xy("x"), parse_xy("y"), parse_xy("Y"), parse_xy("X"), ""};
  const vector<string> g4_roots = {
    "a", "b", "ab", "aB", "aab", "aaB", "abb", "aBB", "aabb", "aaBB", "abaB", "abAb", "abAB"
  };
  auto eval_f2_in_pij = [&](const string& w_ab, int j) -> string {
    int a_sum = 0;
    string out;
    for (char c : w_ab) {
      if (c == 'a') a_sum = mod5(a_sum + 1);
      else if (c == 'A') a_sum = mod5(a_sum - 1);
      else if (c == 'b') {
        int idx = mod5(-a_sum + j);
        out = mul_s(out, r_base[idx]);
      } else if (c == 'B') {
        int idx = mod5(-a_sum + j);
        out = mul_s(out, inv_s(r_base[idx]));
      }
    }
    assert(a_sum == 0);
    return solver.reduce_fast(out);
  };

  for (const string& rt : g4_roots) {
    string r5 = rt + rt + rt + rt + rt;
    string cur = r5;
    for (int s = 0; s < 5; s++) {
      for (int j = 0; j < 5; j++) {
        assert(eval_f2_in_pij(cur, j).empty());
      }
      cur = red_free("A" + cur + "a");
    }
  }
  cout << "  Verified all 13 root families |r| <= 4 of G_4 vanish across all 5 shifts under pi_0..pi_4 : Y_4 -> G_2.\n";

  // 1. Exact finite-homomorphism separation on <u_0, u_1, u_2> <= G_2 via A x B on shift 2:
  vector<string> u4 = {
    parse_xy("yyX"), parse_xy("xyyXX"), parse_xy("xxyyXXX"), parse_xy("xxxyyXXXX")
  };
  int rad3 = deep ? 8 : 7;
  size_t exp3 = (rad3 == 8) ? 585937u : 117187u;
  {
    const char* pos3 = "abc";
    const char* neg3 = "ABC";
    vector<pair<char, string>> gens3;
    for (int i = 0; i < 3; i++) {
      gens3.push_back({pos3[i], u4[i]});
      gens3.push_back({neg3[i], inv_s(u4[i])});
    }
    using State3 = tuple<string, FiniteG2CocycleAction::Eval5, FiniteG2CocycleAction::Eval5>;
    unordered_map<pair<FiniteG2CocycleAction::Eval5, FiniteG2CocycleAction::Eval5>, uint8_t,
                  Eval5PairHash> seen_ab;
    seen_ab.reserve(rad3 == 8 ? 650000 : 150000);
    auto ia = actA.init5(), ib = actB.init5();
    seen_ab[{ia, ib}] = 1;
    queue<State3> q;
    q.push({"", ia, ib});
    size_t total_words = 1;
    while (!q.empty()) {
      auto [fw, ea, eb] = std::move(q.front());
      q.pop();
      if (int(fw.size()) >= rad3) continue;
      for (const auto& [ch, sw] : gens3) {
        if (!fw.empty() && inv_ch(fw.back()) == ch) continue;
        total_words++;
        auto nea = actA.step5(ea, sw);
        auto neb = actB.step5(eb, sw);
        seen_ab.emplace(make_pair(nea, neb), 1);
        q.push({fw + ch, nea, neb});
      }
    }
    assert(total_words == exp3 && seen_ab.size() == exp3);
    cout << "  Certified <u_0, u_1, u_2> <= G_2 F_3-ball radius " << rad3
         << " via finite homomorphisms A x B: " << seen_ab.size() << " / " << total_words
         << " distinct (0 collisions).\n";
  }

  // 2. Exact lower & upper bounds on 4 marks <u_0, u_1, u_2, u_3> = ker(phi:G_2->Z/5Z) at radius 6:
  {
    const char* pos4 = "abcd";
    const char* neg4 = "ABCD";
    vector<pair<char, string>> gens4;
    for (int i = 0; i < 4; i++) {
      gens4.push_back({pos4[i], u4[i]});
      gens4.push_back({neg4[i], inv_s(u4[i])});
    }
    unordered_map<FiniteG2CocycleAction::Eval5, uint8_t, Eval5Hash> seen_low;
    unordered_map<string, uint8_t> seen_up;
    seen_low.reserve(180000);
    seen_up.reserve(180000);
    auto ia = actA.init5();
    seen_low[ia] = 1;
    seen_up[""] = 1;
    struct Node4 { string fw, gw; FiniteG2CocycleAction::Eval5 ea; };
    queue<Node4> q;
    q.push({"", "", ia});
    size_t total4 = 1;
    while (!q.empty()) {
      auto [fw, gw, ea] = std::move(q.front());
      q.pop();
      if (int(fw.size()) >= 6) continue;
      for (const auto& [ch, sw] : gens4) {
        if (!fw.empty() && inv_ch(fw.back()) == ch) continue;
        total4++;
        auto nea = actA.step5(ea, sw);
        string ngw = solver.reduce_fast(mul_s(gw, sw));
        seen_low.emplace(nea, 1);
        bool new_up = seen_up.emplace(ngw, 1).second;
        if (new_up) q.push({fw + ch, std::move(ngw), nea});
        else assert(seen_low.count(nea));
      }
    }
    assert(total4 == 156865u && seen_low.size() == 156841u && seen_up.size() == 156841u);
    auto eval_u4 = [&](const string& w) {
      string res;
      for (char c : w) {
        if (c >= 'a' && c <= 'd') res = solver.reduce_fast(mul_s(res, u4[c - 'a']));
        else res = solver.reduce_fast(mul_s(res, inv_s(u4[c - 'A'])));
      }
      return res;
    };
    assert(eval_u4("bcdabcDCCBBA").empty());
    assert(eval_u4("bcDCBcdabCBA").empty());
    cout << "  Certified 4-mark <u_0..u_3> = ker(phi:G_2->Z/5Z) radius 6: lower(A)="
         << seen_low.size() << " == upper(Dehn)=" << seen_up.size()
         << " / " << total4 << " (24 collisions from R_+=bcdabcDCCBBA, R_-=bcDCBcdabCBA).\n";
  }

  // Build v_0 .. v_4 in F_2:
  auto apow_f2 = [](int k) { return k >= 0 ? string(k, 'a') : string(-k, 'A'); };
  auto bpow_f2 = [](int k) { return k >= 0 ? string(k, 'b') : string(-k, 'B'); };
  auto b_idx_f2 = [&](int m, int e) { return red_free(apow_f2(-m) + bpow_f2(e) + apow_f2(m)); };
  array<string, 5> v_f2;
  for (int i = 0; i < 5; i++) {
    v_f2[i] = red_free(b_idx_f2(1, -i) + b_idx_f2(0, -i) + b_idx_f2(-1, 1) +
                       b_idx_f2(0, i - 1) + b_idx_f2(1, i + 1));
  }
  string img[5][5];
  for (int j = 0; j < 5; j++) {
    for (int i = 0; i < 5; i++) img[j][i] = eval_f2_in_pij(v_f2[i], j);
  }
  auto eval_mark_word_pij = [&](const string& mw, int j) {
    string res;
    for (char c : mw) {
      if (c >= 'a' && c <= 'e') res = solver.reduce_fast(mul_s(res, img[j][c - 'a']));
      else res = solver.reduce_fast(mul_s(res, inv_s(img[j][c - 'A'])));
    }
    return res;
  };

  // Certify ker(pi_2) 12-mark witness abbccd(bcdabc)^-1 != 1 in G_4 via finite homomorphism A on shift 0:
  const string ker_pi2_w = "abbccdCBADCB";
  assert(eval_mark_word_pij(ker_pi2_w, 2).empty());
  assert(eval_mark_word_pij(ker_pi2_w, 1).empty());
  assert(eval_mark_word_pij(ker_pi2_w, 4).empty());
  string pi0_w12 = eval_mark_word_pij(ker_pi2_w, 0);
  assert(fmt_xy(pi0_w12) == "XXyXXyXXyXXyXXy");
  assert(!(actA.step5(actA.init5(), pi0_w12) == actA.init5()));
  int64_t ord_pi0_w12 = actA.permutation_order(pi0_w12);
  assert(ord_pi0_w12 == 11099);
  cout << "  Certified ker(pi_2) 12-mark witness abbccd(bcdabc)^-1: pi_2=1, pi_0=(X^2 y)^5 != 1 (order "
       << ord_pi0_w12 << " in A).\n";

  // 3. Exact finite-homomorphism separation of ALL 664,301 F_5 half-words (len <= 6) via A on shifts (2, 0, 3):
  {
    struct Step5A { char ch; string s2, s0, s3; };
    vector<Step5A> gens5;
    const char* pos5 = "abcde";
    const char* neg5 = "ABCDE";
    for (int i = 0; i < 5; i++) {
      gens5.push_back({pos5[i], img[2][i], img[0][i], img[3][i]});
      gens5.push_back({neg5[i], inv_s(img[2][i]), inv_s(img[0][i]), inv_s(img[3][i])});
    }
    unordered_map<Eval5Triple, uint8_t, Eval5TripleHash> seen5;
    seen5.reserve(750000);
    auto i0 = actA.init5();
    Eval5Triple init_t{i0, i0, i0};
    seen5[init_t] = 1;
    queue<pair<string, Eval5Triple>> q5;
    q5.push({"", init_t});
    size_t total5 = 1;
    while (!q5.empty()) {
      auto [fw, tr] = std::move(q5.front());
      q5.pop();
      if (int(fw.size()) >= 6) continue;
      for (const auto& st : gens5) {
        if (!fw.empty() && inv_ch(fw.back()) == st.ch) continue;
        total5++;
        Eval5Triple ntr{
          actA.step5(tr.e2, st.s2),
          actA.step5(tr.e0, st.s0),
          actA.step5(tr.e3, st.s3),
        };
        seen5.emplace(ntr, 1);
        q5.push({fw + st.ch, ntr});
      }
    }
    assert(total5 == 664301u && seen5.size() == 664301u);
    cout << "  Certified Pi=(pi_2, pi_0, pi_3) via finite homomorphism A on all 664,301 F_5 half-words (len<=6):\n"
         << "    664,301 / 664,301 distinct (0 collisions) => NO nontrivial 5-mark relation of F_5-length <= 12 in G_4.\n";
  }

  // 4. Verify W_20 = [S_1, R_{-1}] vanishes across all 5 shifts while A separates pi_3(S_1), pi_2(R_{-1}):
  const string W20_marks = red_free(string("abcde") + "edcba" + inv_free("abcde") + inv_free("edcba"));
  assert(W20_marks.size() == 20);
  for (int j = 0; j < 5; j++) assert(eval_mark_word_pij(W20_marks, j).empty());
  const string S1_f2 = red_free(v_f2[0] + v_f2[1] + v_f2[2] + v_f2[3] + v_f2[4]);
  const string Rm1_f2 = red_free(v_f2[4] + v_f2[3] + v_f2[2] + v_f2[1] + v_f2[0]);
  const string W20_f2 = red_free(S1_f2 + Rm1_f2 + inv_free(S1_f2) + inv_free(Rm1_f2));
  assert(S1_f2.size() == 33 && Rm1_f2.size() == 57 && W20_f2.size() == 166);

  string p3_s1 = eval_mark_word_pij("abcde", 3);
  string p2_rm1 = eval_mark_word_pij("edcba", 2);
  assert(eval_mark_word_pij("abcde", 0).empty());
  assert(eval_mark_word_pij("abcde", 2).empty());
  assert(eval_mark_word_pij("edcba", 3).empty());
  assert(!(actA.step5(actA.init5(), p3_s1) == actA.init5()));
  assert(!(actA.step5(actA.init5(), p2_rm1) == actA.init5()));
  int64_t ord_p3_s1 = actA.permutation_order(p3_s1);
  int64_t ord_p2_rm1 = actA.permutation_order(p2_rm1);
  assert(ord_p3_s1 == 11099 && ord_p2_rm1 == 1009);

  // 5. Check G_4's H_3(F_5) Fox Jacobian (rank 106 / 126): each v_i maps to (0, 1, 0) in H_3(F_5)
  //    (exp_a = 0, exp_b = 1), S_1 adds +1 rank (106 -> 107) with R_{-1} dependent on G_4 + S_1,
  //    and J_2 adds a second independent Fox direction (107 -> 108):
  constexpr int64_t MODP = 1000003;
  auto h3_id_of = [](int x, int y, int z) { return (mod5(x) * 5 + mod5(y)) * 5 + mod5(z); };
  auto h3_mul_id = [&](int id, char c) {
    int x = id / 25, y = (id / 5) % 5, z = id % 5;
    if (c == 'a') return h3_id_of(x + 1, y, z);
    if (c == 'A') return h3_id_of(x - 1, y, z);
    if (c == 'b') return h3_id_of(x, y + 1, z + x);
    return h3_id_of(x, y - 1, z - x);
  };
  for (int i = 0; i < 5; i++) {
    int cur = 0;
    for (char c : v_f2[i]) cur = h3_mul_id(cur, c);
    assert(cur == h3_id_of(0, 1, 0));
  }
  auto fox_row = [&](int start_q, const string& w) {
    vector<int64_t> row(250, 0);
    int cur = start_q;
    for (char c : w) {
      if (c == 'a') { row[cur] = (row[cur] + 1) % MODP; cur = h3_mul_id(cur, 'a'); }
      else if (c == 'A') { cur = h3_mul_id(cur, 'A'); row[cur] = (row[cur] + MODP - 1) % MODP; }
      else if (c == 'b') { row[125 + cur] = (row[125 + cur] + 1) % MODP; cur = h3_mul_id(cur, 'b'); }
      else { cur = h3_mul_id(cur, 'B'); row[125 + cur] = (row[125 + cur] + MODP - 1) % MODP; }
    }
    return make_pair(row, cur);
  };
  auto mod_pow = [&](int64_t a, int64_t e) {
    int64_t r = 1;
    a %= MODP;
    while (e > 0) { if (e & 1) r = (r * a) % MODP; a = (a * a) % MODP; e >>= 1; }
    return r;
  };
  vector<vector<int64_t>> piv(250);
  int rank_g4 = 0;
  auto insert_row = [&](vector<int64_t> r, bool commit) -> bool {
    for (int c = 0; c < 250; c++) {
      if (!r[c]) continue;
      if (piv[c].empty()) {
        if (commit) {
          int64_t inv = mod_pow(r[c], MODP - 2);
          for (int j = c; j < 250; j++) r[j] = (r[j] * inv) % MODP;
          piv[c] = std::move(r);
          rank_g4++;
        }
        return true;
      }
      int64_t fac = r[c];
      for (int j = c; j < 250; j++) {
        r[j] = (r[j] - fac * piv[c][j]) % MODP;
        if (r[j] < 0) r[j] += MODP;
      }
    }
    return false;
  };
  for (const string& rt : g4_roots) {
    string r5 = rt + rt + rt + rt + rt;
    for (int q0 = 0; q0 < 125; q0++) {
      auto [row, q1] = fox_row(q0, r5);
      assert(q1 == q0);
      insert_row(std::move(row), true);
    }
  }
  assert(rank_g4 == 106);
  auto [row_s1, q_s1] = fox_row(0, S1_f2);
  auto [row_rm1, q_rm1] = fox_row(0, Rm1_f2);
  const string J2_f2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
  auto [row_j2, q_j2] = fox_row(0, J2_f2);
  assert(q_s1 == 0 && q_rm1 == 0 && q_j2 == 0);
  bool indep_s1 = insert_row(row_s1, true);
  bool indep_rm1_after_s1 = insert_row(row_rm1, false);
  bool indep_j2_after_s1 = insert_row(row_j2, true);
  assert(indep_s1 && !indep_rm1_after_s1 && indep_j2_after_s1 && rank_g4 == 108);
  cout << "  Verified W_20 = [S_1, R_{-1}] (20 marks, 166 F_2 letters) in \\bigcap_{j=0}^4 ker(pi_j),\n"
       << "    orders in A: pi_3(S_1)=" << fmt_xy(p3_s1) << " (" << ord_p3_s1
       << "), pi_2(R_{-1})=" << fmt_xy(p2_rm1) << " (" << ord_p2_rm1 << "),\n"
       << "    and H_3(F_5) Fox ranks 106 -> 107 (+S_1, R_{-1} dep) -> 108 (+J_2).\n";
}

// ---------------------------------------------------------------------------
// Part 3: Three-Row Edge-Orbit Crossing Audit for Sections.md §2 (SC2)
// ---------------------------------------------------------------------------
static void run_part3_sc2_four_cells() {
  cout << "=== Part 3: Four-Cell Regular-Cover Crossing Audit (Sections.md §2, SC2) ===\n";
  const string q_root = "AABAb";
  string q5;
  for (int i = 0; i < 5; i++) q5 += q_root;
  vector<pair<int, int>> runs;
  int idx = 0;
  for (char c : q5) {
    if (c == 'a') idx--;
    else if (c == 'A') idx++;
    else {
      int bi = ((idx + 1) % 5 + 5) % 5 - 1;
      int sgn = (c == 'b') ? +1 : -1;
      assert(runs.empty() || runs.back().first != bi);
      runs.push_back({bi, sgn});
    }
  }
  assert(mod5(idx) == 0 && runs.size() == 10);

  using Pt = array<int, 3>;
  const map<int, Pt> pi_b = {
    {-1, {1, 4, 0}}, {0, {1, 0, 0}}, {1, {0, 1, 0}}, {2, {0, 0, 1}}, {3, {3, 0, 4}}
  };
  const array<Pt, 4> drift = {{
    {4, 4, 0},
    {0, 4, 0},
    {0, 0, 0},
    {0, 0, 1},
  }};
  auto add_pt = [](Pt a, Pt b, int s) -> Pt {
    return {mod5(a[0] + s * b[0]), mod5(a[1] + s * b[1]), mod5(a[2] + s * b[2])};
  };
  auto refl_pt = [](Pt x) -> Pt {
    return {mod5(-x[0]), mod5(3 - x[1]), mod5(-x[2])};
  };

  const vector<pair<Pt, int>> four = {
    {{2, 2, 0}, +1}, {{1, 0, 3}, +1}, {{2, 1, 3}, -1}, {{1, 1, 0}, -1}
  };

  struct Cross { int cell; Pt pt; int sign; vector<pair<int, int>> pref; };
  map<pair<int, Pt>, vector<Cross>> rows;
  auto inv_pref = [](const vector<pair<int, int>>& w) {
    vector<pair<int, int>> r;
    for (auto it = w.rbegin(); it != w.rend(); ++it) r.push_back({it->first, -it->second});
    return r;
  };
  for (int ci = 0; ci < 4; ci++) {
    auto [x, coeff] = four[ci];
    Pt y = x;
    for (int k = 0; k < 10; k++) {
      int cur_i = runs[k].first, n = runs[k].second;
      int prev_i = runs[(k + 9) % 10].first;
      int sgn = (cur_i > prev_i) ? coeff : -coeff;
      vector<pair<int, int>> w;
      if (2 * k <= 10) w.assign(runs.begin(), runs.begin() + k);
      else {
        vector<pair<int, int>> tail(runs.begin() + k, runs.end());
        w = inv_pref(tail);
      }
      int lo = min(prev_i, cur_i) + 1, hi = max(prev_i, cur_i);
      for (int j = lo; j <= hi; j++) {
        vector<pair<int, int>> rw;
        for (auto [bi, bs] : w) rw.push_back({bi, -bs});
        for (auto [v_id, pt, s, pr] : vector<Cross>{{ci, y, sgn, w}, {ci + 4, refl_pt(y), -sgn, rw}}) {
          Pt lbl = pt;
          for (int t = 1; t < 5; t++) lbl = min(lbl, add_pt(pt, drift[j], t));
          rows[{j, lbl}].push_back({v_id, pt, s, pr});
        }
      }
      y = add_pt(y, pi_b.at(cur_i), n);
    }
    assert(y == x);
  }

  const auto& r_220 = rows.at({2, {2, 2, 0}});
  const auto& r_110 = rows.at({2, {1, 1, 0}});
  const auto& r_010 = rows.at({0, {0, 1, 0}});
  assert(r_220.size() == 1 && r_220[0].cell == 0 && r_220[0].sign == +1 && r_220[0].pref.empty());
  assert(r_110.size() == 1 && r_110[0].cell == 3 && r_110[0].sign == -1 && r_110[0].pref.empty());
  assert(r_010.size() == 2);
  int c0_idx = (r_010[0].cell == 0) ? 0 : 1;
  int c3_idx = 1 - c0_idx;
  assert(r_010[c0_idx].cell == 0 && r_010[c0_idx].sign == +1 &&
         (r_010[c0_idx].pt == Pt{1, 2, 0}) &&
         (r_010[c0_idx].pref == vector<pair<int, int>>{{0, -1}}));
  assert(r_010[c3_idx].cell == 3 && r_010[c3_idx].sign == -1 &&
         (r_010[c3_idx].pt == Pt{0, 1, 0}) &&
         (r_010[c3_idx].pref == vector<pair<int, int>>{{0, -1}}));
  assert(add_pt(r_010[c0_idx].pt, drift[0], 1) == r_010[c3_idx].pt);
  cout << "  Verified exact 3-row crossings of Sections.md §2 (SC2):\n"
       << "    - Cut 2 at 220: singleton (cell=220, sign=+1, prefix=1) => T(S_220) = S_220\n"
       << "    - Cut 2 at 110: singleton (cell=110, sign=-1, prefix=1) => T(S_110) = S_110\n"
       << "    - Cut 0 at 010: pair (cell=220 at 120, +1, b_0^-1) & (cell=110 at 010, -1, b_0^-1),\n"
       << "      120 + delta_0 = 010, T(b_0^-1) d = d b_0^-1 => S_110 = S_220 d.\n";
}

int main(int argc, char** argv) {
  bool emit_lean = false;
  bool deep = false;
  for (int i = 1; i < argc; i++) {
    string arg = argv[i];
    if (arg == "--emit-lean") emit_lean = true;
    else if (arg == "--deep") deep = true;
  }
  auto t0 = chrono::steady_clock::now();
  run_part1_core_and_four_step_closure(emit_lean);
  run_part2_finite_actions_and_five_retractions(deep);
  run_part3_sc2_four_cells();
  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "ALL CONSECUTIVE-TRIPLE & SECTION-SC2 AUDITS PASSED (" << fixed << setprecision(2)
       << sec << "s).\n";
  return 0;
}
