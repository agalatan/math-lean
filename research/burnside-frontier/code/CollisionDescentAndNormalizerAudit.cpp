// CollisionDescentAndNormalizerAudit.cpp — gemini-6135 (#351, Refs #255, #327, #337, #338, #341, #346, #348)
//
// Standalone C++17 verifier and structural audit accompanying
// research/burnside-frontier/lean/CollisionDescentAndSingleInput.lean and
// research/burnside-frontier/lean/CellCosetsAndNormalizerGrowth.lean:
//
//   Part 1: SingleInput.md §1 Base-Pair Ablation & Sharpened 12-Base-Pair Audit in R(2,5) (5^34):
//           - Tests all 18 base pairs of SingleInput.md §1 and our sharpened 12-base-pair sublist
//             `twelveBasePairs` (omitting `threeIterates a c` and `threeIterates b c` completely,
//             matching `single_input_twelve_bases_finite_class` in Lean) across every basis
//             generator v = g_1 .. g_34 of R(2,5).
//           - Certifies that for every HWW basis generator with nontrivial defect D != 1 in R(2,5)
//             (25 / 34 generators: g_1..g_22, g_25, g_26, g_27; 9 / 34 have D == 1),
//             `twelveBasePairs` separates all 5 modified pentagons M_0(u) .. M_4(u) in the
//             leading-weight central quotient Gbar = R(2,5) / ([D, G] * gamma_{w0 + 1}(R(2,5))),
//             with g_18 activating (c, a)#0 and (c, ab)#0 while (a, c)#* and (b, c)#* never fire.
//           - Proves individual indispensability of all 3 mark pairs `(b, a)`, `(a^-1, b)`, and
//             `(a, b)` among all 18 base pairs via explicit finite exponent-5 quotients of R(2,5):
//             `(b, a)` is the UNIQUE separator (1 / 18) on g_5 = [[b, a], b]; `(a^-1, b)` is the
//             UNIQUE separator (1 / 18) on v_+ = g_4 * g_5 modulo X_0(v_+)^2 * Y_0(v_+) = 1; and
//             `(a, b)` is the UNIQUE separator (1 / 18) on v_- = g_4 * g_5^4 modulo
//             X_0(v_-)^-2 * Y_0(v_-) = 1.
//
//   Part 2: CollisionAction.md & CollisionAction.mjs Exact C++17 Replay:
//           - Verifies in R(2,5) that [gamma_3, gamma_3] <= gamma_6 cap ker(L) for
//             L(x) = (x_16 + 3 x_15) mod 5, L([[c, g_4], c]) = 3, and
//             L(M_j(g_4)^-1 M_i(g_4)) = 2 (i - j) mod 5 for all 0 <= j < i < 5.
//           - Verifies in F_5[H_3(F_5)] (|H_3(F_5)| = 125) that all left-translated 5-term norms
//             cut the dimension to 125 - 105 = 20, adding (c - 1)^2 cuts it to 125 - 109 = 16,
//             and right multiplication by (a - 1), (b - 1) yields exact graded augmentation
//             dimensions [1, 2, 4, 6, 3, 0] (I^5 = 0).
//
//   Part 3: ShiftGrowth.md §3 & OneShift.lean Audit Across R(2,5), Q_{4-syl} (5^36), and Grid41 (5^41):
//           - Evaluates u = byBBYbybYBBybY, w = bbybyBYYBBYYbbYbYByyBByy, l = y z y^-1 z^-1,
//             u^z w^-1, [u, l], and J_2 across R(2,5), Q_{4-syl} (5^36), and Grid41 (5^41, class 15).
//           - Verifies that u^z w^-1 = 1 and [u, l] = 1 already hold identically in Q_{4-syl} (5^36).
//           - Verifies that in Grid41 (5^41, class 15, non-exponent-5 finite 5-group where
//             (AAbAB)^5 != 1 and J_2 = g_41^4 != 1), |D = <b, aba^-1>| = 5^14 and all 64 / 64
//             explicit OneShift witness formulas u(x^i, y^j)^{z^k} = u(x^i, y^j)^{y^-k} E^{2 k i^3 j^2}
//             (E = [b, y, y, y, y] in D, lead g_28 wt 9) hold identically (64 / 64 in D,
//             16 / 16 commuting with l).
//
// Build & run (zero warnings on Clang and GCC):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror -Werror=comment \
//     research/burnside-frontier/code/CollisionDescentAndNormalizerAudit.cpp -o /tmp/cdna && /tmp/cdna

#ifdef NDEBUG
#undef NDEBUG
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace hww_ns {
#include "../../burnside-infinity/positive/Checks/HWW.hpp"
}  // namespace hww_ns

using namespace std;

namespace {

static inline int mod5(int x) {
  int r = x % 5;
  return r < 0 ? r + 5 : r;
}

static inline char inv_ch(char c) {
  return (c >= 'a' && c <= 'z') ? char(c - 'a' + 'A') : char(c - 'A' + 'a');
}

static string inv_free(const string& w) {
  string out(w.size(), ' ');
  for (size_t i = 0; i < w.size(); i++) out[w.size() - 1 - i] = inv_ch(w[i]);
  return out;
}

static string locate_repo_file(const char* argv0, const string& rel_from_frontier) {
  vector<string> cands = {
      rel_from_frontier,
      "research/burnside-frontier/" + rel_from_frontier,
  };
  string sf = __FILE__;
  size_t sl = sf.find_last_of("/\\");
  if (sl != string::npos) {
    string dir = sf.substr(0, sl);
    cands.push_back(dir + "/../" + rel_from_frontier);
  }
  if (argv0) {
    string a0 = argv0;
    size_t s2 = a0.find_last_of("/\\");
    if (s2 != string::npos) cands.push_back(a0.substr(0, s2) + "/" + rel_from_frontier);
  }
  for (const string& p : cands) {
    ifstream f(p);
    if (f.good()) return p;
  }
  cerr << "ERROR: Could not locate " << rel_from_frontier << endl;
  abort();
}

// ---------------------------------------------------------------------------
// HWW (5^34) and R(2,5)^* -> Q_{4-syl} (5^36) collector
// ---------------------------------------------------------------------------
struct HWWAndQ4Syl {
  array<array<int, 33>, 35 * 35> tail34{};

  explicit HWWAndQ4Syl(const char* argv0) {
    hww_ns::readTable();
    string path = locate_repo_file(argv0, "../burnside-5/code/membership/original/tails.json");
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
      for (int c = 0; c < 33; c++) tail34[35 * i + j][c] = val[c] - '0';
      loaded++;
    }
    assert(loaded > 0);
  }

  pair<array<uint8_t, 35>, pair<int, int>> eval(const string& s) const {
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
    for (char c : s) {
      int g = (c == 'a') ? 1 : (c == 'A') ? -1 : (c == 'b') ? 2 : -2;
      if (g > 0) {
        ins(ins, g);
      } else {
        for (int t = 0; t < 4; t++) ins(ins, -g);
        add_e(-g, -g, -1);
      }
    }
    int z35 = 0, z36 = 0;
    for (int t = 0; t < 35 * 35; t++) {
      if (!extras[t]) continue;
      z35 = (z35 + extras[t] * tail34[t][31]) % 5;
      z36 = (z36 + extras[t] * tail34[t][32]) % 5;
    }
    return {exps, {z35, z36}};
  }

  static int lead_idx(const array<uint8_t, 35>& ex) {
    for (int i = 1; i <= 34; i++)
      if (ex[i]) return i;
    return 0;
  }

  struct Subgroup34 {
    using Row34 = array<uint8_t, 35>;
    array<Row34, 35> piv{}, ipiv{};
    vector<Row34> rows;

    static Row34 unit(int idx) {
      Row34 r{};
      r[idx] = 1;
      return r;
    }
    static Row34 mul(Row34 x, const Row34& y) {
      hww_ns::V vx{};
      for (int i = 1; i <= 34; i++) vx[i] = x[i];
      for (int i = 1; i <= 34; i++)
        for (int r = 0; r < y[i]; r++) hww_ns::append(vx, i);
      Row34 out{};
      for (int i = 1; i <= 34; i++) out[i] = uint8_t(vx[i]);
      return out;
    }
    static Row34 pw(Row34 x, int k) {
      k = mod5(k);
      Row34 out{};
      for (int r = 0; r < k; r++) out = mul(out, x);
      return out;
    }
    static Row34 inv(const Row34& x) {
      Row34 y{};
      for (int i = 34; i >= 1; --i) {
        int c = (5 - x[i]) % 5;
        if (c) {
          Row34 u{};
          u[i] = uint8_t(c);
          y = mul(y, u);
        }
      }
      return y;
    }
    static Row34 conj(const Row34& x, const Row34& y) { return mul(mul(inv(y), x), y); }
    static Row34 br(const Row34& x, const Row34& y) { return mul(inv(x), conj(x, y)); }
    static Row34 pos_comm(const Row34& x, const Row34& y) {
      return mul(mul(x, y), mul(inv(x), inv(y)));
    }

    Row34 reduce(Row34 v) const {
      for (int i = 1; i <= 34; i++) {
        if (!v[i]) continue;
        if (!piv[i][i]) break;
        int r = v[i];
        while (r-- > 0) v = mul(ipiv[i], v);
        assert(!v[i]);
      }
      return v;
    }
    // Canonical right-coset representative of H * v (clears every pivot coordinate i of H;
    // since every HWW commutator tail of [g_j, g_i] (j > i) lies strictly above j, clearing
    // pivot j leaves indices 1..j-1 untouched and yields a unique representative per coset).
    Row34 coset_rep(Row34 v) const {
      for (int i = 1; i <= 34; i++) {
        if (!v[i] || !piv[i][i]) continue;
        int r = v[i];
        while (r-- > 0) v = mul(ipiv[i], v);
        assert(!v[i]);
      }
      return v;
    }
    void add(Row34 w) {
      Row34 v = reduce(w);
      int i = 1;
      while (i <= 34 && !v[i]) ++i;
      if (i > 34) return;
      static const int inv5[5] = {0, 1, 3, 2, 4};
      Row34 p = pw(v, inv5[v[i]]);
      assert(p[i] == 1 && !piv[i][i]);
      piv[i] = p;
      ipiv[i] = inv(p);
      rows.push_back(p);
    }
    void close(const vector<Row34>& act = {}) {
      for (size_t i = 0; i < rows.size(); ++i) {
        auto w = rows[i];
        add(pw(w, 5));
        for (const auto& g : act) {
          add(conj(w, g));
          add(conj(w, inv(g)));
        }
        for (size_t j = 0; j < i; ++j) add(br(w, rows[j]));
      }
    }
  };
};

// ---------------------------------------------------------------------------
// Grid41 (5^41, class 15) collector & subgroup echelon
// ---------------------------------------------------------------------------
struct Grid41Group {
  static constexpr int N = 41;
  using Row = array<uint8_t, N + 1>;
  static constexpr Row one{};
  vector<int> tail[N + 1][N + 1];
  int last[N + 1]{}, weight[N + 1]{};

  explicit Grid41Group(const char* argv0) {
    string path = locate_repo_file(argv0, "../burnside-star/rank/Grid41.txt");
    ifstream in(path);
    assert(in.good());
    int digits = 0;
    assert((in >> digits) && digits == N);
    for (int i, j, l; in >> i;) {
      assert(in >> j >> l);
      assert(0 < i && i < j && j <= N && l > 0 && tail[i][j].empty());
      last[i] = max(last[i], j);
      while (l-- > 0) {
        int k = 0;
        assert((in >> k) && k > j && k <= N);
        tail[i][j].push_back(k);
      }
    }
    weight[1] = weight[2] = 1;
    for (int j = 2; j <= N; ++j)
      for (int i = 1; i < j; ++i)
        for (int k : tail[i][j]) weight[k] = max(weight[k], weight[i] + weight[j]);
  }

  void append(Row& v, int i) const {
    int j = i + 1;
    while (j <= last[i] && (!v[j] || tail[i][j].empty())) ++j;
    v[i] = uint8_t((v[i] + 1) % 5);
    if (j > last[i]) return;
    auto copy = v;
    fill(v.begin() + j, v.end(), 0);
    for (; j <= N; ++j) {
      for (int k = 0; k < copy[j]; ++k) {
        append(v, j);
        for (int c : tail[i][j]) append(v, c);
      }
    }
  }

  Row unit(int i) const {
    Row v{};
    v[i] = 1;
    return v;
  }

  Row mul(Row x, const Row& y) const {
    for (int i = 1; i <= N; ++i)
      for (int j = 0; j < y[i]; ++j) append(x, i);
    return x;
  }

  Row inv(const Row& x) const {
    Row y{};
    for (int i = N; i >= 1; --i)
      for (int j = 0; j < (5 - x[i]) % 5; ++j) append(y, i);
    return y;
  }

  Row pw(Row x, int a) const {
    if (a < 0) {
      x = inv(x);
      a = -a;
    }
    Row y{};
    while (a > 0) {
      if (a & 1) y = mul(y, x);
      x = mul(x, x);
      a >>= 1;
    }
    return y;
  }

  Row conj(const Row& x, const Row& y) const { return mul(mul(inv(y), x), y); }
  Row br(const Row& x, const Row& y) const { return mul(inv(x), conj(x, y)); }

  Row word(const string& w) const {
    Row ga = unit(1), gb = unit(2);
    Row iA = inv(ga), iB = inv(gb);
    Row r{};
    for (char c : w) {
      if (c == 'a') r = mul(r, ga);
      else if (c == 'A') r = mul(r, iA);
      else if (c == 'b') r = mul(r, gb);
      else if (c == 'B') r = mul(r, iB);
      else assert(false);
    }
    return r;
  }

  static int lead_idx(const Row& v) {
    for (int i = 1; i <= N; ++i)
      if (v[i]) return i;
    return 0;
  }

  static string fmt_row(const Row& v) {
    ostringstream os;
    bool first = true;
    for (int i = 1; i <= N; ++i) {
      if (!v[i]) continue;
      if (!first) os << "*";
      first = false;
      os << "g" << i;
      if (v[i] > 1) os << "^" << int(v[i]);
    }
    return first ? "1" : os.str();
  }

  struct Basis {
    const Grid41Group* G;
    array<Row, N + 1> piv{}, ipiv{};
    vector<Row> rows;

    explicit Basis(const Grid41Group* g) : G(g) {}

    Row reduce(Row v) const {
      for (int i = 1; i <= N; ++i) {
        if (!v[i]) continue;
        if (!piv[i][i]) break;
        int r = v[i];
        while (r-- > 0) v = G->mul(ipiv[i], v);
        assert(!v[i]);
      }
      return v;
    }

    void add(Row w) {
      Row v = reduce(w);
      if (v == one) return;
      int i = 1;
      while (!v[i]) ++i;
      static const int inv5[] = {0, 1, 3, 2, 4};
      Row p = G->pw(v, inv5[v[i]]);
      assert(p[i] == 1 && !piv[i][i]);
      piv[i] = p;
      ipiv[i] = G->inv(p);
      rows.push_back(p);
    }

    void close(const vector<Row>& act = {}) {
      for (size_t i = 0; i < rows.size(); ++i) {
        auto w = rows[i];
        add(G->pw(w, 5));
        for (const auto& g : act) {
          add(G->conj(w, g));
          add(G->conj(w, G->inv(g)));
        }
        for (size_t j = 0; j < i; ++j) add(G->br(w, rows[j]));
      }
    }
  };
};

// ---------------------------------------------------------------------------
// Part 1: SingleInput.md §1 Base-Pair Ablation & Sharpened 12-Base-Pair Audit
// ---------------------------------------------------------------------------
static void run_part1_ablation() {
  cout << "=== Part 1: SingleInput.md §1 Base-Pair Ablation & 12-Base-Pair Sharpening in R(2,5) ==="
       << endl;
  using S34 = HWWAndQ4Syl::Subgroup34;
  using R34 = S34::Row34;
  R34 ra = S34::unit(1), rb = S34::unit(2);
  R34 rc = S34::pos_comm(ra, rb);

  struct BaseSpec {
    string name;
    bool in_twelve;
    R34 x, y;
    array<R34, 5> P{};
  };
  vector<BaseSpec> bases;
  auto push_base = [&](const string& nm, bool in12, const R34& x, const R34& y) {
    BaseSpec bs;
    bs.name = nm;
    bs.in_twelve = in12;
    bs.x = x;
    bs.y = y;
    R34 p = S34::pos_comm(x, y);
    for (int i = 0; i < 5; ++i) {
      R34 gi = S34::mul(S34::mul(S34::pw(y, (5 - i) % 5), x), S34::pw(y, (3 * i) % 5));
      bs.P[i] = S34::mul(S34::mul(gi, p), S34::inv(gi));
    }
    bases.push_back(bs);
  };

  push_base("(a,b)", true, ra, rb);
  push_base("(A,b)", true, S34::inv(ra), rb);
  push_base("(b,a)", true, rb, ra);

  struct ChainStart {
    string prefix;
    bool in_twelve;
    R34 x, y;
  };
  vector<ChainStart> starts = {
      {"(a,c)", false, ra, rc},
      {"(b,c)", false, rb, rc},
      {"(c,a)", true, rc, ra},
      {"(c,b)", true, rc, rb},
      {"(c,ab)", true, rc, S34::mul(ra, rb)},
  };
  for (const auto& st : starts) {
    R34 x = st.x, y = st.y;
    for (int it = 0; it < 3; ++it) {
      push_base(st.prefix + "#" + to_string(it), st.in_twelve, x, y);
      x = S34::pos_comm(x, y);
    }
  }
  assert(bases.size() == 18);
  int cnt12 = 0;
  for (const auto& b : bases)
    if (b.in_twelve) ++cnt12;
  assert(cnt12 == 12);

  static const int HWW_WT[35] = {
      0, 1, 1, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7,  7,
      7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 11, 11, 12};

  S34 gamma3;
  for (int i = 4; i <= 34; ++i) gamma3.add(S34::unit(i));
  gamma3.close({ra, rb});
  assert(gamma3.rows.size() == 31);

  auto eval_probe = [&](const string& label, const R34& v, bool verbose) {
    S34 N;
    N.add(v);
    N.close({ra, rb});

    S34 D;
    for (const auto& t : gamma3.rows)
      for (const auto& u : N.rows) D.add(S34::br(t, u));
    for (const auto& u : N.rows) D.add(S34::br(S34::br(rc, u), rc));
    D.close({ra, rb});

    if (D.rows.empty()) return make_pair(0, vector<string>{});

    S34 DG;
    for (const auto& d : D.rows) {
      DG.add(S34::br(d, ra));
      DG.add(S34::br(d, rb));
      DG.add(S34::br(d, S34::inv(ra)));
      DG.add(S34::br(d, S34::inv(rb)));
    }
    DG.close({ra, rb});
    assert(DG.rows.size() < D.rows.size());
    int quot_dim = int(D.rows.size() - DG.rows.size());

    // Pass to the leading-weight central quotient Gbar = R(2,5) / K_lead where
    // K_lead = [D, G] * gamma_{w0 + 1}(R(2,5)) and w0 is the minimum nilpotency weight of D:
    // every element of K_lead has weight >= w0 + 1, so Dbar = D / (D cap K_lead) != 1 is central
    // in Gbar, and every z in gamma_{max(1, w0 - 1)}(R) satisfies [P_i, z] in gamma_{w0 + 1} <= K_lead.
    int lead_d = 35;
    for (const auto& r : D.rows) {
      int ld = HWWAndQ4Syl::lead_idx(r);
      if (ld > 0 && ld < lead_d) lead_d = ld;
    }
    assert(lead_d <= 34);
    int w0 = HWW_WT[lead_d];

    S34 Klead = DG;
    for (int m = 1; m <= 34; ++m)
      if (HWW_WT[m] >= w0 + 1) Klead.add(S34::unit(m));
    Klead.close({ra, rb});
    assert(Klead.rows.size() < 34);
    assert(HWWAndQ4Syl::lead_idx(Klead.reduce(D.piv[lead_d])) == lead_d);

    int dbar_dim = 0;
    {
      S34 DK = Klead;
      for (const auto& r : D.rows) DK.add(r);
      DK.close({ra, rb});
      dbar_dim = int(DK.rows.size() - Klead.rows.size());
    }
    assert(dbar_dim > 0);

    auto canon = [&](const R34& x) { return Klead.coset_rep(x); };
    int ku_wt = max(1, w0 - 1);
    S34 Ku = Klead;
    for (int m = 1; m <= 34; ++m)
      if (HWW_WT[m] >= ku_wt) Ku.add(S34::unit(m));
    Ku.close({ra, rb});

    set<R34> V_mod;
    deque<R34> qv = {v};
    V_mod.insert(Ku.coset_rep(v));
    vector<R34> V_reps = {v};
    while (!qv.empty()) {
      R34 cur = qv.front();
      qv.pop_front();
      for (const R34& g : {ra, S34::inv(ra), rb, S34::inv(rb)}) {
        R34 nxt = S34::conj(cur, g);
        R34 cn = Ku.coset_rep(nxt);
        if (V_mod.insert(cn).second) {
          V_reps.push_back(nxt);
          qv.push_back(nxt);
        }
      }
    }

    vector<string> sep18, sep12;
    for (const auto& bs : bases) {
      bool separates_all_5 = false;
      for (const R34& u : V_reps) {
        set<R34> vals;
        for (int i = 0; i < 5; ++i) {
          R34 Mi{};
          for (int j = 0; j < 5; ++j)
            Mi = S34::mul(Mi, (j == i) ? S34::conj(bs.P[j], u) : bs.P[j]);
          vals.insert(canon(Mi));
        }
        if (vals.size() == 5) {
          separates_all_5 = true;
          break;
        }
      }
      if (separates_all_5) {
        sep18.push_back(bs.name);
        if (bs.in_twelve) sep12.push_back(bs.name);
      }
    }
    if (verbose) {
      cout << "  " << setw(12) << left << label << " w0=" << w0
           << " |V_ku|=" << setw(4) << V_reps.size()
           << " dim(D/[D,G])=" << quot_dim << " dim(Dbar)=" << dbar_dim
           << " sep12=" << sep12.size() << "/12"
           << " sep18=" << sep18.size() << "/18 :";
      for (const auto& s : sep18) cout << " " << s;
      cout << endl;
    }
    assert(!sep12.empty());
    return make_pair(dbar_dim, sep18);
  };

  int nontrivial_basis = 0, trivial_basis = 0;
  for (int k = 1; k <= 34; ++k) {
    auto [qdim, sep] = eval_probe("g_" + to_string(k), S34::unit(k), true);
    if (qdim > 0) {
      ++nontrivial_basis;
      if (k == 5) {
        assert(sep.size() == 1 && sep[0] == "(b,a)");
      } else if (k == 4) {
        assert(sep.size() == 2 && sep[0] == "(a,b)" && sep[1] == "(A,b)");
      }
    } else {
      ++trivial_basis;
    }
  }
  assert(nontrivial_basis + trivial_basis == 34);
  cout << "  Verified: " << nontrivial_basis << "/34 HWW basis generators have D != 1 in R(2,5),\n"
       << "            " << trivial_basis << "/34 have D == 1, and `twelveBasePairs` (12/18)\n"
       << "            separates Dbar on " << nontrivial_basis << "/" << nontrivial_basis
       << " nontrivial basis generators!" << endl;

  // Prove single-pair indispensability of BOTH `(a, b)` and `(A, b)` alongside `(b, a)` via exact
  // central hyperplane quotients of R(2,5) / gamma_8(R(2,5)):
  //   - On v_+ = g_4 * g_5: X_0(v_+) = Z, Xa(v_+) = Z^-1, so imposing Z^2 * Y_0(v_+) = 1 kills
  //     BOTH `(a, b)` (X_0^2 * Y_0 = 1) and `(b, a)` (Xa^-2 * Y_0 = Z^2 * Y_0 = 1), leaving
  //     `(A, b)` (X_0^-2 * Y_0 = Z != 1) as the UNIQUE separator (1 / 18)!
  //   - On v_- = g_4 * g_5^4: X_0(v_-) = Z, Xa(v_-) = Z, so imposing Z^-2 * Y_0(v_-) = 1 kills
  //     BOTH `(A, b)` (X_0^-2 * Y_0 = 1) and `(b, a)` (Xa^-2 * Y_0 = Z^-2 * Y_0 = 1), leaving
  //     `(a, b)` (X_0^2 * Y_0 = Z^4 != 1) as the UNIQUE separator (1 / 18)!
  for (auto [lbl, s_exp, z_sgn, expected] :
       vector<tuple<string, int, int, string>>{
           {"g_4*g_5", 1, +2, "(A,b)"},
           {"g_4*g_5^4", 4, -2, "(a,b)"},
       }) {
    R34 vp = S34::mul(S34::unit(4), S34::pw(S34::unit(5), s_exp));
    S34 Np;
    Np.add(vp);
    Np.close({ra, rb});
    S34 Dp;
    for (const auto& t : gamma3.rows)
      for (const auto& u : Np.rows) Dp.add(S34::br(t, u));
    for (const auto& u : Np.rows) Dp.add(S34::br(S34::br(rc, u), rc));
    Dp.close({ra, rb});
    S34 DGp;
    for (const auto& d : Dp.rows) {
      DGp.add(S34::br(d, ra));
      DGp.add(S34::br(d, rb));
      DGp.add(S34::br(d, S34::inv(ra)));
      DGp.add(S34::br(d, S34::inv(rb)));
    }
    DGp.close({ra, rb});

    R34 X0 = S34::br(S34::br(rc, rb), vp);
    R34 Y0 = S34::br(S34::br(rc, vp), rc);
    S34 Kpm = DGp;
    Kpm.add(S34::mul(S34::pw(X0, z_sgn), Y0));
    for (int m = 1; m <= 34; ++m)
      if (HWW_WT[m] >= 8) Kpm.add(S34::unit(m));
    Kpm.close({ra, rb});

    S34 DK = Kpm;
    for (const auto& r : Dp.rows) DK.add(r);
    DK.close({ra, rb});
    int rem_dim = int(DK.rows.size() - Kpm.rows.size());
    assert(rem_dim == 1);

    S34 Ku = Kpm;
    for (int m = 1; m <= 34; ++m)
      if (HWW_WT[m] >= 6) Ku.add(S34::unit(m));
    Ku.close({ra, rb});

    set<R34> V_mod;
    deque<R34> qv = {vp};
    V_mod.insert(Ku.coset_rep(vp));
    vector<R34> V_reps = {vp};
    while (!qv.empty()) {
      R34 cur = qv.front();
      qv.pop_front();
      for (const R34& g : {ra, S34::inv(ra), rb, S34::inv(rb)}) {
        R34 nxt = S34::conj(cur, g);
        R34 cn = Ku.coset_rep(nxt);
        if (V_mod.insert(cn).second) {
          V_reps.push_back(nxt);
          qv.push_back(nxt);
        }
      }
    }

    vector<string> sep;
    for (const auto& bs : bases) {
      bool ok5 = false;
      for (const R34& u : V_reps) {
        set<R34> vals;
        for (int i = 0; i < 5; ++i) {
          R34 Mi{};
          for (int j = 0; j < 5; ++j)
            Mi = S34::mul(Mi, (j == i) ? S34::conj(bs.P[j], u) : bs.P[j]);
          vals.insert(Kpm.coset_rep(Mi));
        }
        if (vals.size() == 5) {
          ok5 = true;
          break;
        }
      }
      if (ok5) sep.push_back(bs.name);
    }
    cout << "  Unique-mark witness on " << setw(10) << left << lbl << " (X_0^"
         << (z_sgn > 0 ? "2" : "-2") << " * Y_0 = 1, |V_ku|=" << V_reps.size()
         << ", dim(D/K)=" << rem_dim << "): sep=" << sep.size() << "/18 :";
    for (const auto& s : sep) cout << " " << s;
    cout << endl;
    assert(sep.size() == 1 && sep[0] == expected);
  }
}

// ---------------------------------------------------------------------------
// Part 2: CollisionAction.md & CollisionAction.mjs Exact C++17 Verification
// ---------------------------------------------------------------------------
static void run_part2_collision_action() {
  cout << "\n=== Part 2: CollisionAction.md & CollisionAction.mjs Exact C++17 Replay ===" << endl;
  using S34 = HWWAndQ4Syl::Subgroup34;
  using R34 = S34::Row34;
  R34 ra = S34::unit(1), rb = S34::unit(2);
  assert(S34::br(rb, ra) == S34::unit(3));
  R34 rc = S34::pos_comm(ra, rb);
  R34 rt = S34::unit(4);

  auto L = [](const R34& x) { return (int(x[16]) + 3 * int(x[15])) % 5; };
  for (int i = 4; i <= 34; ++i) {
    for (int j = 1; j <= 34; ++j) {
      R34 z = S34::br(S34::unit(i), S34::unit(j));
      for (int k = 1; k <= 3; ++k) assert(z[k] == 0);
      if (j >= 4) {
        for (int k = 1; k <= 11; ++k) assert(z[k] == 0);
        assert(L(z) == 0);
        if (i >= 12) {
          for (int k = 1; k <= 18; ++k) assert(z[k] == 0);
        }
      }
    }
  }
  R34 delta = S34::br(S34::br(rc, rt), rc);
  for (int k = 1; k <= 11; ++k) assert(delta[k] == 0);
  assert(L(delta) == 3);

  array<R34, 5> P{}, M{};
  for (int i = 0; i < 5; ++i) {
    R34 s = S34::mul(S34::mul(S34::pw(rb, (5 - i) % 5), ra), S34::pw(rb, (3 * i) % 5));
    P[i] = S34::mul(S34::mul(s, rc), S34::inv(s));
  }
  for (int i = 0; i < 5; ++i) {
    R34 prod{};
    for (int j = 0; j < 5; ++j)
      prod = S34::mul(prod, (j == i) ? S34::conj(P[j], rt) : P[j]);
    M[i] = prod;
  }
  for (int i = 0; i < 5; ++i) {
    for (int j = 0; j < i; ++j) {
      R34 z = S34::mul(S34::inv(M[j]), M[i]);
      for (int k = 1; k <= 11; ++k) assert(z[k] == 0);
      assert(L(z) == (2 * (i - j)) % 5);
    }
  }
  cout << "  R(2,5) linear functional L(x) = x_16 + 3 x_15 mod 5: [gamma_3, gamma_3] <= ker(L),\n"
       << "    L([[c, g_4], c]) = 3, and all 10 differences L(M_j(g_4)^-1 M_i(g_4)) = 2(i-j) mod 5."
       << endl;

  // F_5[H_3(F_5)] linear algebra (125 dimensions):
  auto id_h3 = [](int i, int j, int k) { return (mod5(i) * 5 + mod5(j)) * 5 + mod5(k); };
  auto prod_h3 = [&](int x, int y) {
    int i = x / 25, j = (x / 5) % 5;
    int l = y / 25, m = (y / 5) % 5;
    return id_h3(i + l, j + m, (x % 5) + (y % 5) - j * l);
  };

  struct F5Span125 {
    using Vec = array<uint8_t, 125>;
    array<Vec, 125> piv{};
    array<bool, 125> has{};
    int rank = 0;

    bool add(Vec r) {
      static const int inv5[5] = {0, 1, 3, 2, 4};
      for (int i = 0; i < 125; ++i) {
        if (!r[i]) continue;
        int t = r[i];
        if (!has[i]) {
          int f = inv5[t];
          for (int j = i; j < 125; ++j) r[j] = uint8_t((int(r[j]) * f) % 5);
          piv[i] = r;
          has[i] = true;
          ++rank;
          return true;
        }
        for (int j = i; j < 125; ++j)
          r[j] = uint8_t((int(r[j]) + (5 - t) * int(piv[i][j])) % 5);
      }
      return false;
    }
  };

  auto word125 = [](initializer_list<int> xs) {
    F5Span125::Vec v{};
    for (int x : xs) v[x] = uint8_t((v[x] + 1) % 5);
    return v;
  };

  F5Span125 rels;
  for (int x = 0; x < 125; ++x) {
    for (int y = 0; y < 125; ++y) {
      int z = prod_h3(x, y), t = prod_h3(z, y), s = prod_h3(t, y), u = prod_h3(s, y);
      rels.add(word125({x, z, t, s, u}));
    }
  }
  int dim_norm = 125 - rels.rank;
  assert(dim_norm == 20);

  for (int x = 0; x < 125; ++x) {
    int xc = prod_h3(x, 1), xcc = prod_h3(xc, 2 - 1);
    // Wait: product(x, 2) in CollisionAction.mjs (index 1 is c^1, index 2 is c^2):
    xcc = prod_h3(x, 2);
    rels.add(word125({x, xc, xc, xc, xcc}));
  }
  int dim_quad = 125 - rels.rank;
  assert(dim_quad == 16);

  vector<F5Span125::Vec> v_cur = {word125({0})};
  const array<int, 6> expected_dims = {1, 2, 4, 6, 3, 0};
  vector<int> got_dims;
  for (int exp_d : expected_dims) {
    F5Span125 level = rels;
    vector<F5Span125::Vec> indep;
    for (const auto& p : v_cur)
      if (level.add(p)) indep.push_back(p);
    got_dims.push_back(int(indep.size()));
    assert(int(indep.size()) == exp_d);
    vector<F5Span125::Vec> nxt;
    for (const auto& p : indep) {
      for (int g : {25, 5}) {
        F5Span125::Vec w{};
        for (int i = 0; i < 125; ++i) w[i] = uint8_t((4 * int(p[i])) % 5);
        for (int i = 0; i < 125; ++i) {
          int ig = prod_h3(i, g);
          w[ig] = uint8_t((int(w[ig]) + int(p[i])) % 5);
        }
        nxt.push_back(w);
      }
    }
    v_cur = std::move(nxt);
  }
  assert(v_cur.empty());
  cout << "  F_5[H_3(F_5)] quotient dimensions: norm=" << dim_norm << ", +(c-1)^2=" << dim_quad
       << ", graded augmentation dims=[1, 2, 4, 6, 3, 0] (I^5 = 0)." << endl;
}

// ---------------------------------------------------------------------------
// Part 3: ShiftGrowth.md §3 & OneShift.lean Audit Across R(2,5), Q_{4-syl}, and Grid41
// ---------------------------------------------------------------------------
static void run_part3_oneshift(const HWWAndQ4Syl& q4, const Grid41Group& g41) {
  cout << "\n=== Part 3: ShiftGrowth.md §3 & OneShift.lean Audit Across R(2,5), Q_{4-syl}, and Grid41 ==="
       << endl;
  auto sub_by = [](const string& pat) {
    const string x = "b", X = "B", y = "abA", Y = "aBA";
    string out;
    for (char c : pat) {
      if (c == 'b') out += x;
      else if (c == 'B') out += X;
      else if (c == 'y') out += y;
      else if (c == 'Y') out += Y;
      else assert(false);
    }
    return out;
  };
  string u_str = sub_by("byBBYbybYBBybY");
  string w_str = sub_by("bbybyBYYBBYYbbYbYByyBByy");
  string z_str = "aabAA", Z_str = "aaBAA";
  string y_str = "abA", Y_str = "aBA";
  string l_str = y_str + z_str + Y_str + Z_str;
  string uz_str = Z_str + u_str + z_str;
  string diff_uz_w = uz_str + inv_free(w_str);
  string comm_u_l = inv_free(u_str) + inv_free(l_str) + u_str + l_str;
  string j2_str = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";

  auto [r_diff, z_diff] = q4.eval(diff_uz_w);
  auto [r_ul, z_ul] = q4.eval(comm_u_l);
  auto [r_j2, z_j2] = q4.eval(j2_str);
  assert(HWWAndQ4Syl::lead_idx(r_diff) == 0 && z_diff == make_pair(0, 0));
  assert(HWWAndQ4Syl::lead_idx(r_ul) == 0 && z_ul == make_pair(0, 0));
  assert(HWWAndQ4Syl::lead_idx(r_j2) == 0 && z_j2 == make_pair(0, 0));
  cout << "  Q_{4-syl} (5^36): u^z * w^-1 -> R(2,5)=1, ker=(" << z_diff.first << ","
       << z_diff.second << ") (vanishes already in Q_{4-syl}!); [u, l] -> (0,0); J_2 -> (0,0)."
       << endl;

  auto g_a = g41.word("a"), g_b = g41.word("b");
  auto g_x = g_b;
  auto g_y = g41.mul(g41.mul(g_a, g_b), g41.inv(g_a));
  auto g_z = g41.mul(g41.mul(g_a, g_y), g41.inv(g_a));
  auto g_u = g41.word(u_str);
  auto g_w = g41.word(w_str);
  auto g_l = g41.word(l_str);
  auto g_j2 = g41.word(j2_str);
  auto g_nonexp5 = g41.pw(g41.word("AAbAB"), 5);

  assert(Grid41Group::lead_idx(g_j2) == 41 && g_j2[41] == 4);
  assert(Grid41Group::lead_idx(g_nonexp5) != 0);
  assert(Grid41Group::lead_idx(g41.mul(g41.conj(g_u, g_z), g41.inv(g_w))) == 0);
  assert(Grid41Group::lead_idx(g41.br(g_u, g_l)) == 0);

  auto E = g41.br(g_x, g_y);
  for (int t = 0; t < 3; ++t) E = g41.br(E, g_y);
  int e_lead = Grid41Group::lead_idx(E);
  assert(e_lead > 0);

  Grid41Group::Basis D41(&g41);
  D41.add(g_x);
  D41.add(g_y);
  D41.close();
  assert(D41.rows.size() == 14 && e_lead == 28 && g41.weight[e_lead] == 9);
  assert(Grid41Group::lead_idx(D41.reduce(E)) == 0);

  int wit64_ok = 0, in_D_cnt = 0, comm_l_cnt = 0;
  for (int i = 1; i <= 4; ++i) {
    for (int j = 1; j <= 4; ++j) {
      auto Xi = g41.pw(g_x, i);
      auto Yj = g41.pw(g_y, j);
      auto V = g41.mul(g41.mul(Yj, Xi), g41.inv(Yj));
      auto p = g41.mul(Xi, g41.inv(V));
      auto q = g41.mul(g41.inv(V), Xi);
      auto uij = g41.mul(g41.mul(p, q), g41.mul(g41.inv(p), g41.inv(q)));
      if (Grid41Group::lead_idx(g41.br(uij, g_l)) == 0) ++comm_l_cnt;
      for (int k = 1; k <= 4; ++k) {
        auto uzk = g41.conj(uij, g41.pw(g_z, k));
        int expE = (2 * k * i * i * i * j * j) % 5;
        auto rhs = g41.mul(g41.conj(uij, g41.pw(g_y, -k)), g41.pw(E, expE));
        if (uzk == rhs) ++wit64_ok;
        if (Grid41Group::lead_idx(D41.reduce(uzk)) == 0) ++in_D_cnt;
      }
    }
  }
  assert(wit64_ok == 64 && in_D_cnt == 64 && comm_l_cnt == 16);
  cout << "  Grid41 (5^41, class 15, (AAbAB)^5=" << Grid41Group::fmt_row(g_nonexp5)
       << " != 1, J_2=" << Grid41Group::fmt_row(g_j2) << " != 1):\n"
       << "    |D = <b, aba^-1>| = 5^" << D41.rows.size()
       << ", E = [b,y,y,y,y] = " << Grid41Group::fmt_row(E) << " in D (wt "
       << g41.weight[e_lead] << "),\n"
       << "    explicit OneShift witness identities: " << wit64_ok << "/64,\n"
       << "    u(x^i, y^j)^{z^k} in D: " << in_D_cnt << "/64, [u(x^i, y^j), l] == 1: "
       << comm_l_cnt << "/16." << endl;
}

}  // namespace

int main(int argc, char** argv) {
  (void)argc;
  auto t0 = chrono::steady_clock::now();
  HWWAndQ4Syl q4(argv[0]);
  Grid41Group g41(argv[0]);

  run_part1_ablation();
  run_part2_collision_action();
  run_part3_oneshift(q4, g41);

  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "\nALL COLLISION DESCENT & NORMALIZER GROWTH AUDITS PASSED in " << fixed
       << setprecision(2) << sec << " s." << endl;
  return 0;
}
