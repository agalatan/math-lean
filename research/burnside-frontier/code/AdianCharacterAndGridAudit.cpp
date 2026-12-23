// AdianCharacterAndGridAudit.cpp — gemini-6135 (#617, Refs #593, #595, #597, #599, #600, #604, #609, #615, #48)
//
// Standalone C++17 verifier for:
//   Part 1: S123-S128 level-2 rank-5 Adian subgroup H = <b a^-1, c a^-1, a f, a g, a h>
//           and fifth character chi = (0, 1, 0, 0, 0):
//           - Exact class-by-class (c = 1..12) nilpotent filtration in R(2,5)/gamma_{c+1}
//             ([R/gamma_{c+1} : H_c] = 125 from c = 4, dim(H_c / H_c') = [1,2,2,3,3,4,4,4,4,4,4,4],
//             with W_chi in H_c' for all c and W_chi != 1 from c = 3);
//           - Exact collapse of chi in Q_{4-syl} (5^36, non-exponent-5 maximal 5-quotient of G_{4-syl}:
//             |H_{Q4}| = 5^33, |H' H^5| = 5^29, dim = 4, with (af)^5 = (1,3), (ag)^5 = (3,4),
//             (ah)^5 = (2,1) spanning <(1,3)>) and in Grid41 (5^41, class 15: |H_{G41}| = 5^38,
//             |H' H^5| = 5^34, dim = 4, chi killed even while J_2 != 1 and L_47 != 1);
//           - Independent verification of the HWW-free 3-equation cyclic wreath invariant InvWreath
//             in N_{2,3}(F_5)^5 \rtimes C_5, central projection Q16 = N_{2,3}(F_5)^5 / ker(w_Z)
//             (w_Z = (1,0,4,0,1; 0,2,3,2,0)), 9-equation subgroup SubEWreath (5^16 in WreathN23,
//             5^7 in Q16), and degree-3 polynomial homomorphism thetaHom synced with
//             AdianCharacterAndLevelBounds.lean, confirming 0 charge on all 25 G_4 root orbits and
//             nonzero charges (1, 1, 1, 4) on q_5^5 = (a^2 b a B)^5, S124 Z = (a b^2 a^2 b)^5, and S128 U^5, V^5.
//   Part 2: Exact 125-coset Reidemeister-Schreier F_5 and F_{1000003} homology of the index-125
//           stabilizer preimage \widetilde{H}_n = \pi_n^{-1}(H_R) (126 Schreier generators) across
//           C_5*C_5, G_2, G_{2-syl}, G_3, G_4, G_4 + (a^2 b a B)^5, G_5, G_{4-syl}, G_6, G_7, G_8:
//           certifying dim_{F_{1000003}} = 72, 24, 0..0, survival of [W_chi] through G_4 (dim_F5 = 5),
//           HWW-free equality [W_chi] = [transport_u((a^2 b a B)^5)] in H_1(\widetilde{H}_{G_4}; F_5)
//           across all 125 cosets u, and sharp drop to dim_F5 = 4 (killing [W_chi]) at G_4 + (a^2 b a B)^5..G_8.
//   Part 3: Non-abelian 5-height shift-wreath hierarchy M_c^5 \rtimes C_5 across sampled nilpotency
//           classes c in {3, 4, 5, 6} (and {8, 12} under --deep, up to R(2,5)^5 \rtimes C_5 of order
//           5^171, 205 polycyclic coordinates in R(2,5) x R(2,5)^5 x F_5), verifying log_5 |K_c| =
//           5 d_c - 27 (c >= 4; 2 at c = 3) for the projected kernel K_c <= H_{wr,c} <= M_c^5,
//           explicit subgroup inclusions {1} = N_{G_4} <= N_{G_5} <= K_c, N_{G_{4-syl}} <= K_c, and
//           K_c = N_{G_6} (log_5 orders 0, 5 d_c - 30, 5 d_c - 28, 5 d_c - 27), failure of chi to
//           descend to H_{wr,c} / N_{G_5} ([W_chi] in [H_{wr,c}, H_{wr,c}] N_{G_5}), and survival of
//           the literal element W_chi != 1 (leading slot 3) modulo N_{G_6}.
//   Part 4: S120 (ADIANEIGHTEEN.md) 25-cell 18-block shear grid W_{k,i} = [m_k, m_k^{x_{k,i}}]
//           across (U, V) (19 letters, cyc len [1104..5040], 0/25 nonzero in R, Q_{4-syl}, Grid41),
//           (D, E) (18 letters, cyc len [876..4032], 0/25 in Q_{4-syl}, 20/25 at lead = 35 in Grid41),
//           and compressed (A_*, B_*) = (aBAAbb, BaBAAbba) (14 letters, cyc len [774..3512],
//           awakening 20/25 cells in Q_{4-syl} via the exact row law W_{k,i}(A_*, B_*) = (2(1-k) mod 5, 0)
//           in ker(Q_{4-syl} -> Q_6) and 20/25 cells at lead = 35 in Grid41).
//
// Build & run (zero warnings on Clang and GCC):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror research/burnside-frontier/code/AdianCharacterAndGridAudit.cpp -o /tmp/acga && /tmp/acga

#ifdef NDEBUG
#undef NDEBUG
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <queue>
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

static inline int choose2_mod5(int x) {
  x = mod5(x);
  return mod5(x * (x - 1) * 3);
}

static inline char inv_c(char c) {
  return char(c ^ 32);
}

static string inv_w(const string& w) {
  string r(w.size(), ' ');
  for (size_t i = 0; i < w.size(); ++i) r[w.size() - 1 - i] = inv_c(w[i]);
  return r;
}

static string reduce_w(const string& w) {
  string v;
  v.reserve(w.size());
  for (char c : w) {
    if (!v.empty() && v.back() == inv_c(c)) v.pop_back();
    else v.push_back(c);
  }
  return v;
}

static string cyclic_w(const string& w) {
  string r = reduce_w(w);
  int i = 0, n = (int)r.size();
  while (i < n - 1 - i && r[i] == inv_c(r[n - 1 - i])) ++i;
  if (2 * i >= n) return "";
  return r.substr(i, n - 2 * i);
}

static int count_cyc_syl(const string& w) {
  if (w.empty()) return 0;
  int s = 0, n = (int)w.size();
  for (int i = 0; i < n; ++i)
    if (tolower((unsigned char)w[i]) != tolower((unsigned char)w[(i + 1) % n])) ++s;
  return s == 0 ? 1 : s;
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

static vector<string> build_s123_level2_basis() {
  vector<string> images = {"aBc", "bCa", "cAb", "CbA", "AcB", "BaC"};
  vector<string> blocks = {"ab", "aba", "abba", "ab", "aba", "abba"};
  string alph = "abcABC";
  for (int k = 0; k < 2; ++k) {
    vector<string> nxt;
    for (const string& w : images) {
      string s;
      for (char ch : w) s += blocks[alph.find(ch)];
      nxt.push_back(s);
    }
    blocks = nxt;
  }
  for (int i = 0; i < 6; ++i) assert(blocks[i].size() == 27);
  vector<string> basis = {
      reduce_w(blocks[1] + inv_w(blocks[0])),
      reduce_w(blocks[2] + inv_w(blocks[0])),
      reduce_w(blocks[0] + blocks[3]),
      reduce_w(blocks[0] + blocks[4]),
      reduce_w(blocks[0] + blocks[5]),
  };
  vector<size_t> exp_lens = {50, 54, 54, 54, 54};
  for (int i = 0; i < 5; ++i) assert(basis[i].size() == exp_lens[i]);
  return basis;
}

static vector<string> gen_roots(int max_len) {
  string alph = "abAB";
  set<string> seen;
  vector<string> out;
  function<void(string&, int)> dfs = [&](string& cur, int L) {
    if ((int)cur.size() == L) {
      if (L > 1 && cur[0] == inv_c(cur.back())) return;
      string best = cur;
      for (int i = 0; i < L; ++i) {
        string r = cur.substr(i) + cur.substr(0, i);
        best = min(best, r);
        best = min(best, inv_w(r));
      }
      if (!seen.count(best)) {
        seen.insert(best);
        out.push_back(best);
      }
      return;
    }
    for (char c : alph) {
      if (!cur.empty() && cur.back() == inv_c(c)) continue;
      cur.push_back(c);
      dfs(cur, L);
      cur.pop_back();
    }
  };
  for (int L = 1; L <= max_len; ++L) {
    string cur;
    dfs(cur, L);
  }
  return out;
}

struct HWWAndQ4Syl {
  array<array<int, 33>, 35 * 35> tail34{};
  using El36 = array<uint8_t, 37>;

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
      int j = stoi(key.substr(0, comma)), i = stoi(key.substr(comma + 1));
      assert(1 <= i && i <= j && j <= 34 && val.size() == 33);
      for (int c = 0; c < 33; c++) tail34[35 * i + j][c] = val[c] - '0';
      loaded++;
    }
    assert(loaded > 0);
  }

  El36 mul36(const El36& A, const El36& B) const {
    array<uint8_t, 35> exps{};
    for (int i = 1; i <= 34; ++i) exps[i] = A[i];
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
      for (int j = start; j <= 34; j++)
        for (int r = 0; r < suf[j]; r++) {
          self(self, j);
          for (int k : hww_ns::rel[j][i]) self(self, k);
        }
    };
    for (int i = 1; i <= 34; ++i)
      for (int r = 0; r < B[i]; ++r) ins(ins, i);
    int z35 = (A[35] + B[35]) % 5, z36 = (A[36] + B[36]) % 5;
    for (int t = 0; t < 35 * 35; t++) {
      if (!extras[t]) continue;
      z35 = (z35 + extras[t] * tail34[t][31]) % 5;
      z36 = (z36 + extras[t] * tail34[t][32]) % 5;
    }
    El36 out{};
    for (int i = 1; i <= 34; ++i) out[i] = exps[i];
    out[35] = uint8_t(z35);
    out[36] = uint8_t(z36);
    return out;
  }

  El36 pow36(const El36& A, int e) const {
    El36 cur{};
    e = ((e % 25) + 25) % 25;
    for (int r = 0; r < e; ++r) cur = mul36(cur, A);
    return cur;
  }
  El36 inv36(const El36& A) const { return pow36(A, 24); }
  El36 comm36(const El36& A, const El36& B) const {
    return mul36(inv36(A), mul36(inv36(B), mul36(A, B)));
  }

  El36 eval36(const string& s) const {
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
      for (int j = start; j <= 34; j++)
        for (int r = 0; r < suf[j]; r++) {
          self(self, j);
          for (int k : hww_ns::rel[j][i]) self(self, k);
        }
    };
    for (char c : s) {
      int g = (c == 'a') ? 1 : (c == 'A') ? -1 : (c == 'b') ? 2 : -2;
      if (g > 0) ins(ins, g);
      else {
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
    El36 out{};
    for (int i = 1; i <= 34; ++i) out[i] = exps[i];
    out[35] = uint8_t(z35);
    out[36] = uint8_t(z36);
    return out;
  }
};

struct Grid41Group {
  static constexpr int N = 41;
  using Row = array<uint8_t, N + 1>;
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
    for (; j <= N; ++j)
      for (int k = 0; k < copy[j]; ++k) {
        append(v, j);
        for (int c : tail[i][j]) append(v, c);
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
  Row pow_k(const Row& x, int k) const {
    Row r{};
    if (k < 0) {
      Row ix = inv(x);
      for (int t = 0; t < -k; ++t) r = mul(r, ix);
    } else {
      for (int t = 0; t < k; ++t) r = mul(r, x);
    }
    return r;
  }
  Row comm(const Row& x, const Row& y) const {
    return mul(inv(x), mul(inv(y), mul(x, y)));
  }
  Row eval(const string& w) const {
    Row ga = unit(1), gb = unit(2), gA = inv(ga), gB = inv(gb), cur{};
    for (char c : w) {
      if (c == 'a') cur = mul(cur, ga);
      else if (c == 'A') cur = mul(cur, gA);
      else if (c == 'b') cur = mul(cur, gb);
      else if (c == 'B') cur = mul(cur, gB);
      else assert(false);
    }
    return cur;
  }
  static int lead_idx(const Row& r) {
    for (int i = 1; i <= N; ++i)
      if (r[i]) return i;
    return 0;
  }
};

template <int M>
struct PolySub {
  using Vec = array<uint8_t, M + 1>;
  array<Vec, M + 1> basis{};
  array<bool, M + 1> has{};
  function<Vec(const Vec&, const Vec&)> mulF;
  function<Vec(const Vec&)> invF;

  PolySub(function<Vec(const Vec&, const Vec&)> m, function<Vec(const Vec&)> iv)
      : mulF(std::move(m)), invF(std::move(iv)) {
    has.fill(false);
  }

  Vec pw(const Vec& a, int e) const {
    Vec r{};
    if (e < 0) {
      Vec ia = invF(a);
      for (int k = 0; k < -e; ++k) r = mulF(r, ia);
    } else {
      for (int k = 0; k < e; ++k) r = mulF(r, a);
    }
    return r;
  }

  bool sift_add(Vec g) {
    while (true) {
      int p = -1;
      for (int i = 1; i <= M; ++i)
        if (g[i] != 0) {
          p = i;
          break;
        }
      if (p == -1) return false;
      if (!has[p]) {
        static const int inv5[5] = {0, 1, 3, 2, 4};
        Vec gk = pw(g, inv5[g[p]]);
        assert(gk[p] == 1);
        basis[p] = gk;
        has[p] = true;
        sift_add(pw(gk, 5));
        return true;
      }
      g = mulF(pw(basis[p], -int(g[p])), g);
    }
  }

  void close() {
    bool ch = true;
    while (ch) {
      ch = false;
      vector<int> idxs;
      for (int i = 1; i <= M; ++i)
        if (has[i]) idxs.push_back(i);
      for (int i : idxs) {
        if (sift_add(pw(basis[i], 5))) ch = true;
        for (int j : idxs) {
          Vec c = mulF(invF(basis[i]), mulF(invF(basis[j]), mulF(basis[i], basis[j])));
          if (sift_add(c)) ch = true;
        }
      }
    }
  }

  int dim() const {
    int d = 0;
    for (int i = 1; i <= M; ++i)
      if (has[i]) ++d;
    return d;
  }

  bool contains(Vec g) const {
    for (int i = 1; i <= M; ++i) {
      if (g[i] == 0) continue;
      if (!has[i]) return false;
      g = mulF(pw(basis[i], -int(g[i])), g);
    }
    return true;
  }
};

static hww_ns::V hww_mul_trunc(hww_ns::V a, const hww_ns::V& b, int mc) {
  for (int i = 1; i <= mc; ++i)
    for (int r = 0; r < b[i]; ++r) hww_ns::append(a, i);
  for (int j = mc + 1; j <= 34; ++j) a[j] = 0;
  return a;
}
static hww_ns::V hww_pow_trunc(const hww_ns::V& a, int e, int mc) {
  hww_ns::V res{};
  e = mod5(e);
  for (int r = 0; r < e; ++r) res = hww_mul_trunc(res, a, mc);
  return res;
}
static hww_ns::V hww_inv_trunc(const hww_ns::V& a, int mc) {
  return hww_pow_trunc(a, 4, mc);
}

static pair<int, bool> rank_and_in_span(vector<vector<int64_t>> rows, vector<int64_t> target,
                                        int64_t P) {
  int ncols = (int)target.size();
  auto modp = [&](int64_t x) {
    x %= P;
    return x < 0 ? x + P : x;
  };
  auto invp = [&](int64_t a) {
    int64_t res = 1, e = P - 2;
    a = modp(a);
    while (e > 0) {
      if (e & 1) res = (res * a) % P;
      a = (a * a) % P;
      e >>= 1;
    }
    return res;
  };
  vector<vector<int64_t>> ech(ncols);
  vector<bool> has(ncols, false);
  int rnk = 0;
  for (auto& r : rows) {
    for (int j = 0; j < ncols; ++j) r[j] = modp(r[j]);
    for (int j = 0; j < ncols; ++j) {
      if (!r[j]) continue;
      if (!has[j]) {
        int64_t iv = invp(r[j]);
        for (int k = j; k < ncols; ++k) r[k] = (r[k] * iv) % P;
        ech[j] = r;
        has[j] = true;
        rnk++;
        break;
      }
      int64_t f = r[j];
      for (int k = j; k < ncols; ++k) r[k] = modp(r[k] - f * ech[j][k]);
    }
  }
  for (int j = 0; j < ncols; ++j) target[j] = modp(target[j]);
  for (int j = 0; j < ncols; ++j) {
    if (!target[j]) continue;
    if (!has[j]) return {rnk, false};
    int64_t f = target[j];
    for (int k = j; k < ncols; ++k) target[k] = modp(target[k] - f * ech[j][k]);
  }
  return {rnk, true};
}

}  // namespace

int main(int argc, char** argv) {
  (void)argc;
  const char* argv0 = argv ? argv[0] : nullptr;
  HWWAndQ4Syl q4(argv0);
  Grid41Group g41(argv0);
  vector<string> basis = build_s123_level2_basis();
  const string wchi_word =
      reduce_w(basis[0] + basis[0] + basis[1] + basis[2] + basis[2] + basis[3] + basis[3] + basis[4]);
  const auto e_wchi36 = q4.eval36(wchi_word);
  const auto e_b1_36 = q4.eval36(basis[1]);
  const int classCut[13] = {0, 2, 3, 5, 8, 10, 14, 18, 22, 28, 31, 33, 34};

  // =========================================================================
  // PART 1: Nilpotent filtration, Q_{4-syl} & Grid41 collapses, and HWW-free Q16
  // =========================================================================
  vector<int> exp_ab_dims = {0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4};
  vector<int> exp_idx_log5 = {0, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3};
  for (int cl = 1; cl <= 12; ++cl) {
    int mc = classCut[cl];
    PolySub<34> subH(
        [mc](const auto& x, const auto& y) {
          hww_ns::V vx{}, vy{};
          for (int i = 1; i <= mc; ++i) {
            vx[i] = x[i];
            vy[i] = y[i];
          }
          auto vr = hww_mul_trunc(vx, vy, mc);
          array<uint8_t, 35> out{};
          for (int i = 1; i <= mc; ++i) out[i] = uint8_t(vr[i]);
          return out;
        },
        [mc](const auto& x) {
          hww_ns::V vx{};
          for (int i = 1; i <= mc; ++i) vx[i] = x[i];
          auto vr = hww_inv_trunc(vx, mc);
          array<uint8_t, 35> out{};
          for (int i = 1; i <= mc; ++i) out[i] = uint8_t(vr[i]);
          return out;
        });
    for (const string& bw : basis) {
      auto e = q4.eval36(bw);
      array<uint8_t, 35> v{};
      for (int i = 1; i <= mc; ++i) v[i] = e[i];
      subH.sift_add(v);
    }
    subH.close();
    PolySub<34> derH(subH.mulF, subH.invF);
    vector<array<uint8_t, 35>> hgens;
    for (int i = 1; i <= mc; ++i)
      if (subH.has[i]) hgens.push_back(subH.basis[i]);
    for (const auto& x : hgens)
      for (const auto& y : hgens)
        derH.sift_add(subH.mulF(subH.invF(x), subH.mulF(subH.invF(y), subH.mulF(x, y))));
    derH.close();
    bool ch = true;
    while (ch) {
      ch = false;
      for (int i = 1; i <= mc; ++i)
        if (derH.has[i])
          for (const auto& x : hgens) {
            auto cm =
                subH.mulF(subH.invF(derH.basis[i]), subH.mulF(subH.invF(x), subH.mulF(derH.basis[i], x)));
            if (derH.sift_add(cm)) ch = true;
          }
      if (ch) derH.close();
    }
    int ab = subH.dim() - derH.dim();
    int idx = mc - subH.dim();
    assert(ab == exp_ab_dims[cl] && idx == exp_idx_log5[cl]);
    array<uint8_t, 35> v_wchi{}, v_b1{};
    bool wchi_nz = false;
    for (int i = 1; i <= mc; ++i) {
      v_wchi[i] = e_wchi36[i];
      v_b1[i] = e_b1_36[i];
      if (v_wchi[i]) wchi_nz = true;
    }
    assert(subH.contains(v_wchi) && derH.contains(v_wchi));
    assert(wchi_nz == (cl >= 3));
    if (cl >= 6) assert(!derH.contains(v_b1));
  }
  cout << "[Part 1] R(2,5)/gamma_{c+1} (c=1..12, cuts 2,3,5,8,10,14,18,22,28,31,33,34): "
          "index [Q_c : H_c] = 5^[1,1,2,3..3] (125 from c=4..12); "
          "dim(H_c / H_c') = [1,2,2,3,3,4,4,4,4,4,4,4] (W_chi in H_c', W_chi != 1 for c>=3)."
       << endl;

  // Q_{4-syl} (5^36) check
  {
    PolySub<36> subQ4([&](const auto& x, const auto& y) { return q4.mul36(x, y); },
                      [&](const auto& x) { return q4.inv36(x); });
    PolySub<37> subQ4_chi(
        [&](const auto& A, const auto& B) {
          HWWAndQ4Syl::El36 a{}, b{};
          for (int i = 1; i <= 36; ++i) {
            a[i] = A[i];
            b[i] = B[i];
          }
          auto c = q4.mul36(a, b);
          array<uint8_t, 38> out{};
          for (int i = 1; i <= 36; ++i) out[i] = c[i];
          out[37] = uint8_t((A[37] + B[37]) % 5);
          return out;
        },
        [&](const auto& A) {
          HWWAndQ4Syl::El36 a{};
          for (int i = 1; i <= 36; ++i) a[i] = A[i];
          auto c = q4.inv36(a);
          array<uint8_t, 38> out{};
          for (int i = 1; i <= 36; ++i) out[i] = c[i];
          out[37] = uint8_t((5 - A[37]) % 5);
          return out;
        });
    vector<pair<int, int>> exp_b5 = {{0, 0}, {0, 0}, {1, 3}, {3, 4}, {2, 1}};
    for (int idx = 0; idx < 5; ++idx) {
      auto e = q4.eval36(basis[idx]);
      auto e5 = q4.pow36(e, 5);
      assert(int(e5[35]) == exp_b5[idx].first && int(e5[36]) == exp_b5[idx].second);
      subQ4.sift_add(e);
      array<uint8_t, 38> ec{};
      for (int i = 1; i <= 36; ++i) ec[i] = e[i];
      ec[37] = (idx == 1) ? 1 : 0;
      subQ4_chi.sift_add(ec);
    }
    subQ4.close();
    subQ4_chi.close();
    PolySub<36> fratQ4(subQ4.mulF, subQ4.invF);
    vector<HWWAndQ4Syl::El36> gens;
    for (int i = 1; i <= 36; ++i)
      if (subQ4.has[i]) gens.push_back(subQ4.basis[i]);
    for (const auto& x : gens) {
      fratQ4.sift_add(q4.pow36(x, 5));
      for (const auto& y : gens) fratQ4.sift_add(q4.comm36(x, y));
    }
    fratQ4.close();
    assert(subQ4.dim() == 33 && fratQ4.dim() == 29 && (subQ4.dim() - fratQ4.dim()) == 4);
    assert(subQ4_chi.dim() == 34 && subQ4_chi.has[37]);
    cout << "[Part 1] Q_{4-syl} (5^36): |H_{Q4}|=5^33, |H' H^5|=5^29, dim(H/H'H^5)=4 "
            "(chi killed: pivot 37 present; basis^5 = [(0,0),(0,0),(1,3),(3,4),(2,1)])."
         << endl;
  }

  // Grid41 (5^41, class 15) check
  {
    PolySub<41> subG41([&](const auto& x, const auto& y) { return g41.mul(x, y); },
                       [&](const auto& x) { return g41.inv(x); });
    PolySub<42> subG41_chi(
        [&](const auto& A, const auto& B) {
          Grid41Group::Row a{}, b{};
          for (int i = 1; i <= 41; ++i) {
            a[i] = A[i];
            b[i] = B[i];
          }
          auto c = g41.mul(a, b);
          array<uint8_t, 43> out{};
          for (int i = 1; i <= 41; ++i) out[i] = c[i];
          out[42] = uint8_t((A[42] + B[42]) % 5);
          return out;
        },
        [&](const auto& A) {
          Grid41Group::Row a{};
          for (int i = 1; i <= 41; ++i) a[i] = A[i];
          auto c = g41.inv(a);
          array<uint8_t, 43> out{};
          for (int i = 1; i <= 41; ++i) out[i] = c[i];
          out[42] = uint8_t((5 - A[42]) % 5);
          return out;
        });
    for (int idx = 0; idx < 5; ++idx) {
      auto e = g41.eval(basis[idx]);
      subG41.sift_add(e);
      array<uint8_t, 43> ec{};
      for (int i = 1; i <= 41; ++i) ec[i] = e[i];
      ec[42] = (idx == 1) ? 1 : 0;
      subG41_chi.sift_add(ec);
    }
    subG41.close();
    subG41_chi.close();
    PolySub<41> fratG41(subG41.mulF, subG41.invF);
    vector<Grid41Group::Row> gens;
    for (int i = 1; i <= 41; ++i)
      if (subG41.has[i]) gens.push_back(subG41.basis[i]);
    for (const auto& x : gens) {
      fratG41.sift_add(g41.pow_k(x, 5));
      for (const auto& y : gens) fratG41.sift_add(g41.comm(x, y));
    }
    fratG41.close();
    bool ch = true;
    while (ch) {
      ch = false;
      for (int i = 1; i <= 41; ++i)
        if (fratG41.has[i])
          for (const auto& x : gens)
            if (fratG41.sift_add(g41.comm(fratG41.basis[i], x))) ch = true;
      if (ch) fratG41.close();
    }
    assert(subG41.dim() == 38 && fratG41.dim() == 34 && (subG41.dim() - fratG41.dim()) == 4);
    assert(subG41_chi.dim() == 39 && subG41_chi.has[42]);
    cout << "[Part 1] Grid41 (5^41, class 15): |H_{G41}|=5^38, |H' H^5|=5^34, dim(H/H'H^5)=4 "
            "(chi killed: pivot 42 present even while J_2 != 1 and L_47 != 1)."
         << endl;
  }

  // HWW-free Q16 = N_{2,3}(F_5)^5 / ker(w_Z) & degree-3 polynomial homomorphism thetaHom check
  {
    struct N23 {
      int x = 0, y = 0, z = 0, u = 0, v = 0;
      bool operator==(const N23& o) const {
        return x == o.x && y == o.y && z == o.z && u == o.u && v == o.v;
      }
    };
    auto mulN = [](const N23& A, const N23& B) -> N23 {
      int nz = mod5(A.z + A.y * B.x);
      return {mod5(A.x + B.x), mod5(A.y + B.y), mod5(nz + B.z),
              mod5(A.u + B.u + A.z * B.x + A.y * choose2_mod5(B.x)),
              mod5(A.v + B.v + nz * B.y + choose2_mod5(A.y) * B.x)};
    };
    auto powN = [&](N23 A, int k) {
      N23 r{};
      k = mod5(k);
      for (int i = 0; i < k; ++i) r = mulN(r, A);
      return r;
    };
    array<N23, 5> rowN = {N23{1, 0, 0, 0, 0}, N23{0, 1, 0, 0, 0}, powN(N23{0, 1, 0, 0, 0}, 4),
                          powN(N23{1, 0, 0, 0, 0}, 4), N23{}};
    auto evalWN = [&](const string& str) -> pair<array<N23, 5>, int> {
      array<N23, 5> outs{};
      int s = 0;
      for (int i0 = 0; i0 < 5; ++i0) {
        int i = i0;
        N23 cur{};
        for (char c : str) {
          if (c == 'a') i = (i + 1) % 5;
          else if (c == 'A') i = (i + 4) % 5;
          else if (c == 'b') cur = mulN(cur, rowN[i]);
          else if (c == 'B') cur = mulN(cur, powN(rowN[i], 4));
          else assert(false);
        }
        outs[i0] = cur;
        if (i0 == 0) s = i;
      }
      return {outs, s};
    };
    const int WU[5] = {1, 0, 4, 0, 1}, WV[5] = {0, 2, 3, 2, 0};
    auto inSubE = [&](const array<N23, 5>& p) -> bool {
      int x0 = p[0].x, x1 = p[1].x, x2 = p[2].x;
      if (p[3].x != mod5(3 * x0 + 4 * x1 + 4 * x2) || p[4].x != x0) return false;
      if (p[0].y != mod5(x0 + x1) || p[1].y != mod5(x0 + x2) ||
          p[2].y != mod5(3 * x0 + 4 * x2) || p[3].y != mod5(x0 + x2) ||
          p[4].y != mod5(4 * x0 + 4 * x1 + 4 * x2))
        return false;
      int z0 = p[0].z, z1 = p[1].z, z2 = p[2].z;
      int exp_z3 = mod5(4 * z1 + 2 * z2 + 4 * x0 + x1 + 4 * x2 + 4 * x0 * x0 + 3 * x0 * x2 + 3 * x2 * x2);
      int exp_z4 = mod5(4 * z0 + 2 * z2 + x0 + 4 * x1 + x2 + 4 * x0 * x2 + x2 * x2);
      return p[3].z == exp_z3 && p[4].z == exp_z4;
    };
    auto thetaOf = [&](const array<N23, 5>& p) -> int {
      int w = 0;
      for (int h = 0; h < 5; ++h) w = mod5(w + WU[h] * p[h].u + WV[h] * p[h].v);
      int x0 = p[0].x, x1 = p[1].x, x2 = p[2].x;
      int z0 = p[0].z, z1 = p[1].z, z2 = p[2].z;
      int pw = mod5(4 * z0 + 3 * z1 + 4 * z2 + 2 * x1 + 4 * x2 + x0 * x0 + 2 * x0 * x1 +
                    4 * x0 * x2 + 2 * x1 * x2 + 2 * x2 * x2 + 2 * x0 * x0 * x0 +
                    3 * x0 * x0 * x2 + 3 * x2 * x2 * x2);
      return mod5(w - pw);
    };
    for (int idx = 0; idx < 5; ++idx) {
      auto [p, s] = evalWN(basis[idx]);
      assert(s == 0 && inSubE(p));
      assert(thetaOf(p) == (idx == 1 ? 1 : 0));
    }
    auto roots4 = gen_roots(4);
    assert(roots4.size() == 25);
    for (const string& r : roots4) {
      auto [p, s] = evalWN(r + r + r + r + r);
      assert(s == 0);
      for (int h = 0; h < 5; ++h) assert(p[h] == N23{});
    }
    vector<pair<string, int>> wit = {
        {"aabaB", 1}, {"abbaab", 1}, {"aBaaBB", 1}, {"aBBaaB", 4}};
    for (const auto& [rt, chg] : wit) {
      auto [p, s] = evalWN(rt + rt + rt + rt + rt);
      assert(s == 0 && inSubE(p) && thetaOf(p) == chg);
    }
    cout << "[Part 1] HWW-free Q16 / SubE (5^7) / thetaHom: 25/25 G_4 roots -> 0; "
            "basis -> (0,1,0,0,0); (a^2 b a B)^5 -> 1, S124 Z -> 1, S128 U^5 -> 1, S128 V^5 -> 4."
         << endl;
  }

  // =========================================================================
  // PART 2: Exact 125-coset Reidemeister-Schreier homology of \widetilde{H}
  //         (built HWW-free in 1 + I subset F_5<X,Y>/I^5, cross-checked vs 8-coord HWW)
  // =========================================================================
  {
    using Mag4 = array<uint8_t, 32>;
    auto mulM = [](const Mag4& A, const Mag4& B) {
      Mag4 C{};
      for (int L1 = 0; L1 <= 4; ++L1)
        for (int m1 = 0; m1 < (1 << L1); ++m1) {
          uint8_t a = A[(1 << L1) + m1];
          if (!a) continue;
          for (int L2 = 0; L1 + L2 <= 4; ++L2)
            for (int m2 = 0; m2 < (1 << L2); ++m2) {
              uint8_t b = B[(1 << L2) + m2];
              if (!b) continue;
              int idx = (1 << (L1 + L2)) + ((m1 << L2) | m2);
              C[idx] = uint8_t((C[idx] + int(a) * int(b)) % 5);
            }
        }
      return C;
    };
    auto powM = [&](const Mag4& A, int k) {
      Mag4 cur{};
      cur[1] = 1;
      k = mod5(k);
      for (int r = 0; r < k; ++r) cur = mulM(cur, A);
      return cur;
    };
    Mag4 m_a{}, m_b{};
    m_a[1] = 1;
    m_a[2] = 1;  // 1 + X
    m_b[1] = 1;
    m_b[3] = 1;  // 1 + Y
    Mag4 m_A = powM(m_a, 4), m_B = powM(m_b, 4);
    auto evalM = [&](const string& w) {
      Mag4 cur{};
      cur[1] = 1;
      for (char c : w) {
        if (c == 'a') cur = mulM(cur, m_a);
        else if (c == 'b') cur = mulM(cur, m_b);
        else if (c == 'A') cur = mulM(cur, m_A);
        else if (c == 'B') cur = mulM(cur, m_B);
        else assert(false);
      }
      return cur;
    };
    array<Mag4, 32> hm_bas{};
    array<bool, 32> hm_has{};
    hm_has.fill(false);
    auto siftM = [&](Mag4 g) {
      for (int i = 2; i < 32; ++i) {
        if (!g[i]) continue;
        if (!hm_has[i]) {
          static const int inv5[5] = {0, 1, 3, 2, 4};
          hm_bas[i] = powM(g, inv5[g[i]]);
          hm_has[i] = true;
          return true;
        }
        g = mulM(powM(hm_bas[i], -int(g[i])), g);
      }
      return false;
    };
    for (const string& bw : basis) siftM(evalM(bw));
    bool ch_m = true;
    while (ch_m) {
      ch_m = false;
      for (int i = 2; i < 32; ++i)
        if (hm_has[i])
          for (int j = 2; j < 32; ++j)
            if (hm_has[j])
              if (siftM(mulM(powM(hm_bas[i], 4), mulM(powM(hm_bas[j], 4), mulM(hm_bas[i], hm_bas[j])))))
                ch_m = true;
    }
    int hm_pivs = 0;
    for (int i = 2; i < 32; ++i)
      if (hm_has[i]) hm_pivs++;
    assert(hm_pivs == 5);  // |H_{M(2,5)}| = 5^5 inside |M(2,5)| = 5^8 (HWW-free)
    auto right_coset_keyM = [&](Mag4 g) {
      for (int i = 2; i < 32; ++i)
        if (g[i] && hm_has[i]) g = mulM(powM(hm_bas[i], -int(g[i])), g);
      return g;
    };

    map<Mag4, int> coset_id;
    vector<Mag4> coset_rep;
    vector<array<int, 4>> ctab;
    vector<pair<int, int>> tree_par;
    Mag4 idM{};
    idM[1] = 1;
    coset_id[right_coset_keyM(idM)] = 0;
    coset_rep.push_back(idM);
    ctab.push_back({-1, -1, -1, -1});
    tree_par.push_back({-1, -1});
    array<Mag4, 4> gensM = {m_a, m_b, m_A, m_B};
    queue<int> bfs;
    bfs.push(0);
    while (!bfs.empty()) {
      int u = bfs.front();
      bfs.pop();
      for (int c = 0; c < 4; ++c) {
        auto nxt = mulM(coset_rep[u], gensM[c]);
        auto key = right_coset_keyM(nxt);
        if (!coset_id.count(key)) {
          int v = (int)coset_rep.size();
          coset_id[key] = v;
          coset_rep.push_back(nxt);
          ctab.push_back({-1, -1, -1, -1});
          tree_par.push_back({u, c});
          bfs.push(v);
        }
        ctab[u][c] = coset_id[key];
      }
    }
    assert(coset_rep.size() == 125);

    // Cross-check 1-to-1 agreement with the 8-coordinate class-4 slice of HWW.hpp:
    {
      auto eval8 = [&](const string& w) {
        auto e = q4.eval36(w);
        array<uint8_t, 8> out{};
        for (int i = 0; i < 8; ++i) out[i] = e[i + 1];
        return out;
      };
      auto mul8 = [&](const array<uint8_t, 8>& A, const array<uint8_t, 8>& B) {
        HWWAndQ4Syl::El36 a36{}, b36{};
        for (int i = 0; i < 8; ++i) {
          a36[i + 1] = A[i];
          b36[i + 1] = B[i];
        }
        auto c36 = q4.mul36(a36, b36);
        array<uint8_t, 8> out{};
        for (int i = 0; i < 8; ++i) out[i] = c36[i + 1];
        return out;
      };
      auto pow8 = [&](const array<uint8_t, 8>& A, int k) {
        array<uint8_t, 8> cur{};
        k = mod5(k);
        for (int r = 0; r < k; ++r) cur = mul8(cur, A);
        return cur;
      };
      array<array<uint8_t, 8>, 8> h4_bas{};
      array<bool, 8> h4_has{};
      h4_has.fill(false);
      auto sift8 = [&](array<uint8_t, 8> g) {
        for (int i = 0; i < 8; ++i) {
          if (!g[i]) continue;
          if (!h4_has[i]) {
            static const int inv5[5] = {0, 1, 3, 2, 4};
            h4_bas[i] = pow8(g, inv5[g[i]]);
            h4_has[i] = true;
            return true;
          }
          g = mul8(pow8(h4_bas[i], -int(g[i])), g);
        }
        return false;
      };
      for (const string& bw : basis) sift8(eval8(bw));
      bool ch = true;
      while (ch) {
        ch = false;
        for (int i = 0; i < 8; ++i)
          if (h4_has[i])
            for (int j = 0; j < 8; ++j)
              if (h4_has[j])
                if (sift8(mul8(pow8(h4_bas[i], 4), mul8(pow8(h4_bas[j], 4), mul8(h4_bas[i], h4_bas[j])))))
                  ch = true;
      }
      auto right_coset_key8 = [&](array<uint8_t, 8> g) {
        for (int i = 0; i < 8; ++i)
          if (g[i] && h4_has[i]) g = mul8(pow8(h4_bas[i], -int(g[i])), g);
        return g;
      };
      map<array<uint8_t, 8>, int> cid8;
      vector<array<uint8_t, 8>> crep8;
      vector<array<int, 4>> ctab8;
      array<uint8_t, 8> id8{};
      cid8[right_coset_key8(id8)] = 0;
      crep8.push_back(id8);
      ctab8.push_back({-1, -1, -1, -1});
      array<array<uint8_t, 8>, 4> gens8 = {eval8("a"), eval8("b"), eval8("A"), eval8("B")};
      queue<int> q8;
      q8.push(0);
      while (!q8.empty()) {
        int u = q8.front();
        q8.pop();
        for (int c = 0; c < 4; ++c) {
          auto nxt = mul8(crep8[u], gens8[c]);
          auto key = right_coset_key8(nxt);
          if (!cid8.count(key)) {
            int v = (int)crep8.size();
            cid8[key] = v;
            crep8.push_back(nxt);
            ctab8.push_back({-1, -1, -1, -1});
            q8.push(v);
          }
          ctab8[u][c] = cid8[key];
        }
      }
      assert(ctab8 == ctab);
    }

    vector<array<int, 2>> edge_var(125, {-1, -1}), is_tree(125, {0, 0});
    for (int v = 1; v < 125; ++v) {
      auto [p, c] = tree_par[v];
      if (c < 2) is_tree[p][c] = 1;
      else is_tree[v][c - 2] = 1;
    }
    int nvars = 0;
    for (int u = 0; u < 125; ++u)
      for (int c = 0; c < 2; ++c)
        if (!is_tree[u][c]) edge_var[u][c] = nvars++;
    assert(nvars == 126);

    auto trace_loop_vec = [&](int start_coset, const string& w) {
      vector<int64_t> vec(nvars, 0);
      int u = start_coset;
      for (char ch_c : w) {
        if (ch_c == 'a' || ch_c == 'b') {
          int c = (ch_c == 'a') ? 0 : 1;
          int var = edge_var[u][c];
          if (var != -1) vec[var] += 1;
          u = ctab[u][c];
        } else {
          int c_inv = (ch_c == 'A') ? 2 : 3;
          int v = ctab[u][c_inv];
          int var = edge_var[v][c_inv - 2];
          if (var != -1) vec[var] -= 1;
          u = v;
        }
      }
      assert(u == start_coset);
      return vec;
    };

    vector<vector<int64_t>> basis_vecs;
    for (int i = 0; i < 5; ++i) basis_vecs.push_back(trace_loop_vec(0, basis[i]));
    vector<int64_t> wchi_vec(nvars, 0);
    int coeffs[5] = {2, 1, 2, 2, 1};
    for (int i = 0; i < 5; ++i)
      for (int j = 0; j < nvars; ++j) wchi_vec[j] += coeffs[i] * basis_vecs[i][j];

    auto roots8 = gen_roots(8);
    vector<string> r_c5c5, r_g2, r_g2syl, r_g3, r_g4, r_g4_plus_q5, r_g5, r_g4syl, r_g6, r_g7, r_g8;
    for (const string& r : roots8) {
      int L = (int)r.size(), syl = count_cyc_syl(r);
      if (L == 1) r_c5c5.push_back(r);
      if (L <= 2) r_g2.push_back(r);
      if (syl <= 2) r_g2syl.push_back(r);
      if (L <= 3) r_g3.push_back(r);
      if (L <= 4) r_g4.push_back(r);
      if (L <= 5) r_g5.push_back(r);
      if (syl <= 4) r_g4syl.push_back(r);
      if (L <= 6) r_g6.push_back(r);
      if (L <= 7) r_g7.push_back(r);
      if (L <= 8) r_g8.push_back(r);
    }
    r_g4_plus_q5 = r_g4;
    r_g4_plus_q5.push_back("aabaB");

    auto is_prim_f2 = [](const string& r) {
      if (r.size() < 2) return false;
      for (size_t d = 1; d < r.size(); ++d)
        if (r.size() % d == 0 && r.substr(d) + r.substr(0, d) == r) return false;
      return true;
    };
    auto is_prim_c5c5 = [&](const string& r) {
      if (!is_prim_f2(r)) return false;
      string rr = r + r;
      for (size_t i = 0; i < r.size(); ++i)
        if (rr[i] == rr[i + 1] && rr[i + 1] == rr[i + 2]) return false;
      return true;
    };

    struct PresExpect {
      string name;
      const vector<string>* rlist;
      size_t exp_rsize;
      int exp_prim_f2;
      int exp_prim_c5c5;
      int exp_f5;
      int exp_imH;
      bool exp_killed;
      int exp_q;
    };
    vector<PresExpect> specs = {
        {"C_5*C_5", &r_c5c5, 2, 0, 0, 77, 5, false, 72},
        {"G_2", &r_g2, 6, 2, 2, 29, 5, false, 24},
        {"G_{2-syl}", &r_g2syl, 72, 56, 8, 5, 5, false, 0},
        {"G_3", &r_g3, 12, 6, 6, 5, 5, false, 0},
        {"G_4", &r_g4, 25, 15, 11, 5, 5, false, 0},
        {"G_4+(a^2baB)^5", &r_g4_plus_q5, 26, 16, 12, 4, 4, true, 0},
        {"G_5", &r_g5, 51, 39, 27, 4, 4, true, 0},
        {"G_{4-syl}", &r_g4syl, 358, 330, 68, 4, 4, true, 0},
        {"G_6", &r_g6, 117, 97, 59, 4, 4, true, 0},
        {"G_7", &r_g7, 275, 253, 139, 4, 4, true, 0},
        {"G_8", &r_g8, 693, 658, 332, 4, 4, true, 0},
    };
    vector<vector<int64_t>> g4_rel_rows;
    for (const auto& sp : specs) {
      assert(sp.rlist->size() == sp.exp_rsize);
      int pf2 = 0, pc5 = 0;
      for (const string& r : *sp.rlist) {
        if (is_prim_f2(r)) pf2++;
        if (is_prim_c5c5(r)) pc5++;
      }
      assert(pf2 == sp.exp_prim_f2 && pc5 == sp.exp_prim_c5c5);
      vector<vector<int64_t>> rel_rows;
      for (const string& r : *sp.rlist) {
        string r5 = r + r + r + r + r;
        for (int u = 0; u < 125; ++u) rel_rows.push_back(trace_loop_vec(u, r5));
      }
      if (sp.name == "G_4") g4_rel_rows = rel_rows;
      auto [rnk5, killed5] = rank_and_in_span(rel_rows, wchi_vec, 5);
      auto [rnkQ, _] = rank_and_in_span(rel_rows, wchi_vec, 1000003);
      auto aug = rel_rows;
      for (int i = 0; i < 5; ++i) aug.push_back(basis_vecs[i]);
      auto [aug_r, __] = rank_and_in_span(aug, vector<int64_t>(nvars, 0), 5);
      int dim_f5 = nvars - rnk5, dim_imH = aug_r - rnk5, dim_q = nvars - rnkQ;
      assert(dim_f5 == sp.exp_f5 && dim_imH == sp.exp_imH && killed5 == sp.exp_killed &&
             dim_q == sp.exp_q);
    }
    // HWW-free S130 check on \widetilde{H}_{G_4} = \pi_{M(2,5)}^{-1}(H_{M(2,5)}):
    // In H_1(\widetilde{H}_{G_4}; F_5), [W_chi] equals every coset transport of (a^2 b a B)^5!
    {
      string q5 = "aabaBaabaBaabaBaabaBaabaB";
      for (int u = 0; u < 125; ++u) {
        auto v_u = trace_loop_vec(u, q5);
        vector<int64_t> diff_u(nvars, 0);
        for (int j = 0; j < nvars; ++j) diff_u[j] = wchi_vec[j] - v_u[j];
        auto [rnk_g4, eq_mod_g4] = rank_and_in_span(g4_rel_rows, diff_u, 5);
        assert(rnk_g4 == 121 && eq_mod_g4);
      }
    }
    cout << "[Part 2] 125-coset Schreier homology of pi_n^{-1}(H_R) (126 gens; rlist sizes "
            "2,6,72,12,25,26,51,358,117,275,693): dim_F5 = 77 (C5*C5), 29 (G_2), "
            "5 (G_{2-syl}, G_3, G_4: [W_chi] SURVIVES, matching every coset lift of (a^2baB)^5) -> "
            "4 (G_4+(a^2baB)^5..G_8: [W_chi] KILLED); dim_F1000003 = 72, 24, 0..0."
         << endl;
  }

  // =========================================================================
  // PART 3: Wreath hierarchy M_c^5 \rtimes C_5 across classes c in {3, 4, 5, 6}
  //         (and c in {8, 12} under --deep)
  // =========================================================================
  bool deep = (argc > 1 && string(argv[1]) == "--deep");
  {
    auto roots6 = gen_roots(6);
    vector<string> r_g4, r_g5, r_g4syl, r_g6;
    for (const string& r : roots6) {
      int L = (int)r.size(), syl = count_cyc_syl(r);
      if (L <= 4) r_g4.push_back(r);
      if (L <= 5) r_g5.push_back(r);
      if (syl <= 4) r_g4syl.push_back(r);
      if (L <= 6) r_g6.push_back(r);
    }
    // Check G_{4-syl} includes length-7/8 4-syllable roots too!
    for (const string& r : gen_roots(8))
      if (r.size() > 6 && count_cyc_syl(r) <= 4) r_g4syl.push_back(r);

    vector<int> classes = {3, 4, 5, 6};
    if (deep) {
      classes.push_back(8);
      classes.push_back(12);
    }
    for (int cl : classes) {
      int mc = classCut[cl];
      hww_ns::V gu{}, gv{};
      gu[1] = 1;
      gv[2] = 1;
      array<hww_ns::V, 5> row = {gu, gv, hww_inv_trunc(gv, mc), hww_inv_trunc(gu, mc), hww_ns::V{}};
      auto eval_wr = [&](const string& w) {
        array<hww_ns::V, 5> outs{};
        int s = 0;
        for (int i0 = 0; i0 < 5; ++i0) {
          int i = i0;
          hww_ns::V cur{};
          for (char c : w) {
            if (c == 'a') i = (i + 1) % 5;
            else if (c == 'A') i = (i + 4) % 5;
            else if (c == 'b') cur = hww_mul_trunc(cur, row[i], mc);
            else if (c == 'B') cur = hww_mul_trunc(cur, hww_inv_trunc(row[i], mc), mc);
            else assert(false);
          }
          outs[i0] = cur;
          if (i0 == 0) s = i;
        }
        return make_pair(outs, s);
      };

      // 3a. Projected kernel K_c <= H_{wr,c} <= M_c^5 of H_{joint,c} -> H_R in R(2,5) x M_c^5 x F_5
      struct BaseEl {
        array<hww_ns::V, 5> p{};
        uint8_t chi = 0;
      };
      auto mulB = [&](const BaseEl& A, const BaseEl& B) {
        BaseEl C;
        for (int h = 0; h < 5; ++h) C.p[h] = hww_mul_trunc(A.p[h], B.p[h], mc);
        C.chi = uint8_t((A.chi + B.chi) % 5);
        return C;
      };
      auto powB = [&](const BaseEl& A, int e) {
        BaseEl cur{};
        e = mod5(e);
        for (int r = 0; r < e; ++r) cur = mulB(cur, A);
        return cur;
      };
      auto commB = [&](const BaseEl& A, const BaseEl& B) {
        return mulB(powB(mulB(B, A), 4), mulB(A, B));
      };
      int D_base = 5 * mc + 1;
      auto get_c = [&](const BaseEl& A, int idx) -> int {
        if (idx <= 5 * mc) {
          int off = idx - 1;
          return A.p[off / mc][(off % mc) + 1];
        }
        return A.chi;
      };

      vector<BaseEl> kbas(5 * mc + 1);
      vector<bool> khas(5 * mc + 1, false);
      auto siftK_add = [&](BaseEl g) {
        g.chi = 0;
        for (int i = 1; i <= 5 * mc; ++i) {
          int v = get_c(g, i);
          if (!v) continue;
          if (!khas[i]) {
            static const int inv5[5] = {0, 1, 3, 2, 4};
            kbas[i] = powB(g, inv5[v]);
            khas[i] = true;
            return true;
          }
          g = mulB(powB(kbas[i], 5 - v), g);
        }
        return false;
      };
      auto in_K = [&](BaseEl g) {
        g.chi = 0;
        for (int i = 1; i <= 5 * mc; ++i) {
          int v = get_c(g, i);
          if (!v) continue;
          if (!khas[i]) return false;
          g = mulB(powB(kbas[i], 5 - v), g);
        }
        return true;
      };

      int exp_ker = (cl == 3) ? 2 : (5 * mc - 27);
      {
        struct Tup {
          hww_ns::V r{};
          array<hww_ns::V, 5> p{};
          uint8_t chi = 0;
        };
        auto mulT = [&](const Tup& A, const Tup& B) {
          Tup C;
          C.r = hww_mul_trunc(A.r, B.r, 34);
          for (int h = 0; h < 5; ++h) C.p[h] = hww_mul_trunc(A.p[h], B.p[h], mc);
          C.chi = uint8_t((A.chi + B.chi) % 5);
          return C;
        };
        auto powT = [&](const Tup& A, int e) {
          Tup cur{};
          e = mod5(e);
          for (int r = 0; r < e; ++r) cur = mulT(cur, A);
          return cur;
        };
        auto commT = [&](const Tup& A, const Tup& B) {
          return mulT(powT(mulT(B, A), 4), mulT(A, B));
        };
        int D = 34 + 5 * mc + 1;
        auto get_coord = [&](const Tup& A, int idx) -> int {
          if (idx <= 34) return A.r[idx];
          if (idx <= 34 + 5 * mc) {
            int off = idx - 35;
            return A.p[off / mc][(off % mc) + 1];
          }
          return A.chi;
        };
        vector<Tup> bas(D + 1);
        vector<bool> has(D + 1, false);
        auto sift = [&](Tup g) {
          for (int i = 1; i <= D; ++i) {
            int v = get_coord(g, i);
            if (!v) continue;
            if (!has[i]) {
              static const int inv5[5] = {0, 1, 3, 2, 4};
              bas[i] = powT(g, inv5[v]);
              has[i] = true;
              return true;
            }
            g = mulT(powT(bas[i], 5 - v), g);
          }
          return false;
        };
        for (int idx = 0; idx < 5; ++idx) {
          Tup t;
          auto e36 = q4.eval36(basis[idx]);
          for (int i = 1; i <= 34; ++i) t.r[i] = e36[i];
          t.p = eval_wr(basis[idx]).first;
          t.chi = (idx == 1) ? 1 : 0;
          sift(t);
        }
        bool ch = true;
        while (ch) {
          ch = false;
          vector<int> idxs;
          for (int i = 1; i <= D; ++i)
            if (has[i]) idxs.push_back(i);
          for (size_t a = 0; a < idxs.size(); ++a)
            for (size_t b = 0; b < a; ++b)
              if (sift(commT(bas[idxs[a]], bas[idxs[b]]))) ch = true;
        }
        int tot = 0, ker = 0;
        for (int i = 1; i <= D; ++i)
          if (has[i]) {
            tot++;
            if (i > 34) {
              ker++;
              BaseEl kb;
              kb.p = bas[i].p;
              siftK_add(kb);
            }
          }
        assert(tot - ker == 31 && ker == exp_ker && !has[D]);
        bool chk = true;
        while (chk) {
          chk = false;
          vector<int> idxs;
          for (int i = 1; i <= 5 * mc; ++i)
            if (khas[i]) idxs.push_back(i);
          for (size_t a = 0; a < idxs.size(); ++a)
            for (size_t b = 0; b < a; ++b)
              if (siftK_add(commB(kbas[idxs[a]], kbas[idxs[b]]))) chk = true;
        }
        int kdim = 0;
        for (int i = 1; i <= 5 * mc; ++i)
          if (khas[i]) kdim++;
        assert(kdim == exp_ker);
      }

      // 3b. Normal closures N_{G_4}, N_{G_5}, N_{G_{4-syl}}, N_{G_6} in the marked wreath image
      //     W_{wr,c} = <rho_{wr,c}(a), rho_{wr,c}(b)> <= M_c^5 \rtimes C_5 (all contained in M_c^5)
      auto conj_a = [&](const BaseEl& N) {
        BaseEl C;
        for (int h = 0; h < 5; ++h) C.p[h] = N.p[(h + 4) % 5];
        return C;
      };
      auto conj_b = [&](const BaseEl& N) {
        BaseEl C;
        for (int h = 0; h < 5; ++h)
          C.p[h] = hww_mul_trunc(hww_inv_trunc(row[h], mc), hww_mul_trunc(N.p[h], row[h], mc), mc);
        return C;
      };
      BaseEl wchi_wr{};
      {
        auto [outs, s] = eval_wr(wchi_word);
        assert(s == 0);
        wchi_wr.p = outs;
      }
      auto check_norm = [&](const vector<string>& rlist, int exp_ndim, bool exp_chi_descends,
                            bool expect_eq_K) {
        vector<BaseEl> nbas(5 * mc + 1);
        vector<bool> nhas(5 * mc + 1, false);
        auto siftN = [&](BaseEl g) {
          for (int i = 1; i <= 5 * mc; ++i) {
            int v = get_c(g, i);
            if (!v) continue;
            if (!nhas[i]) {
              static const int inv5[5] = {0, 1, 3, 2, 4};
              nbas[i] = powB(g, inv5[v]);
              nhas[i] = true;
              return true;
            }
            g = mulB(powB(nbas[i], 5 - v), g);
          }
          return false;
        };
        auto lead_mod_N = [&](BaseEl g) {
          for (int i = 1; i <= 5 * mc; ++i) {
            int v = get_c(g, i);
            if (!v) continue;
            if (!nhas[i]) return i;
            g = mulB(powB(nbas[i], 5 - v), g);
          }
          return 0;
        };
        for (const string& r : rlist) {
          auto [outs, s] = eval_wr(r + r + r + r + r);
          assert(s == 0);
          BaseEl b;
          b.p = outs;
          siftN(b);
        }
        bool ch = true;
        while (ch) {
          ch = false;
          vector<int> idxs;
          for (int i = 1; i <= 5 * mc; ++i)
            if (nhas[i]) idxs.push_back(i);
          for (int i : idxs) {
            if (siftN(conj_a(nbas[i]))) ch = true;
            if (siftN(conj_b(nbas[i]))) ch = true;
            for (int j : idxs)
              if (j < i && siftN(commB(nbas[i], nbas[j]))) ch = true;
          }
        }
        int ndim = 0;
        for (int i = 1; i <= 5 * mc; ++i)
          if (nhas[i]) {
            ndim++;
            // Verify N_{G_*} <= K_c <= H_{wr,c} explicitly on every pivot (including N_{G_{4-syl}}):
            assert(in_K(nbas[i]));
          }
        assert(ndim == exp_ndim);
        if (expect_eq_K) {
          // Sift every projected 3a kernel pivot into N_{G_6} to prove K_c <= N_{G_6} and hence K_c == N_{G_6}:
          for (int i = 1; i <= 5 * mc; ++i)
            if (khas[i]) assert(lead_mod_N(kbas[i]) == 0);
        }
        // Literal ordered word W_chi = b_0^2 b_1 b_2^2 b_3^2 b_4 remains non-identity (lead 3) mod N_{G_*}:
        assert(lead_mod_N(wchi_wr) == 3);
        if (cl >= 6 && expect_eq_K) {
          assert(nhas[4] && nhas[5] && lead_mod_N(commB(nbas[5], nbas[4])) == 0);
          BaseEl cm54 = commB(nbas[5], nbas[4]);
          int first_nz = 0;
          for (int i = 1; i <= 5 * mc; ++i)
            if (get_c(cm54, i)) {
              first_nz = i;
              break;
            }
          assert(first_nz == 12);  // N_{G_6} = K_c is genuinely non-abelian for c >= 6
        }

        vector<BaseEl> hbas(D_base + 1);
        vector<bool> hhas(D_base + 1, false);
        auto siftH = [&](BaseEl g) {
          for (int i = 1; i <= D_base; ++i) {
            int v = get_c(g, i);
            if (!v) continue;
            if (!hhas[i]) {
              static const int inv5[5] = {0, 1, 3, 2, 4};
              hbas[i] = powB(g, inv5[v]);
              hhas[i] = true;
              return true;
            }
            g = mulB(powB(hbas[i], 5 - v), g);
          }
          return false;
        };
        for (int i = 1; i <= 5 * mc; ++i)
          if (nhas[i]) siftH(nbas[i]);
        for (int idx = 0; idx < 5; ++idx) {
          BaseEl b;
          b.p = eval_wr(basis[idx]).first;
          b.chi = (idx == 1) ? 1 : 0;
          siftH(b);
        }
        ch = true;
        while (ch) {
          ch = false;
          vector<int> idxs;
          for (int i = 1; i <= D_base; ++i)
            if (hhas[i]) idxs.push_back(i);
          for (size_t a = 0; a < idxs.size(); ++a)
            for (size_t b = 0; b < a; ++b)
              if (siftH(commB(hbas[idxs[a]], hbas[idxs[b]]))) ch = true;
        }
        // Build [H_{wr,c}, H_{wr,c}] * N_{G_*} in M_c^5 and sift W_chi against it explicitly:
        vector<BaseEl> dnbas(5 * mc + 1);
        vector<bool> dnhas(5 * mc + 1, false);
        auto siftDN = [&](BaseEl g) {
          g.chi = 0;
          for (int i = 1; i <= 5 * mc; ++i) {
            int v = get_c(g, i);
            if (!v) continue;
            if (!dnhas[i]) {
              static const int inv5[5] = {0, 1, 3, 2, 4};
              dnbas[i] = powB(g, inv5[v]);
              dnhas[i] = true;
              return true;
            }
            g = mulB(powB(dnbas[i], 5 - v), g);
          }
          return false;
        };
        auto in_DN = [&](BaseEl g) {
          g.chi = 0;
          for (int i = 1; i <= 5 * mc; ++i) {
            int v = get_c(g, i);
            if (!v) continue;
            if (!dnhas[i]) return false;
            g = mulB(powB(dnbas[i], 5 - v), g);
          }
          return true;
        };
        array<BaseEl, 5> bgens5{};
        for (int idx = 0; idx < 5; ++idx) bgens5[idx].p = eval_wr(basis[idx]).first;
        for (int i = 1; i <= 5 * mc; ++i)
          if (nhas[i]) siftDN(nbas[i]);
        for (int a = 0; a < 5; ++a)
          for (int b = 0; b < a; ++b)
            siftDN(commB(bgens5[a], bgens5[b]));
        ch = true;
        while (ch) {
          ch = false;
          vector<int> idxs;
          for (int i = 1; i <= 5 * mc; ++i)
            if (dnhas[i]) idxs.push_back(i);
          for (int i : idxs) {
            for (int r = 0; r < 5; ++r)
              if (siftDN(commB(dnbas[i], bgens5[r]))) ch = true;
            for (int j : idxs)
              if (j < i && siftDN(commB(dnbas[i], dnbas[j]))) ch = true;
          }
        }
        assert((!hhas[D_base]) == exp_chi_descends);
        assert(in_DN(wchi_wr) == (!exp_chi_descends));
      };

      check_norm(r_g4, 0, true, false);
      check_norm(r_g5, (cl == 3) ? 2 : (5 * mc - 30), false, (cl == 3));
      check_norm(r_g4syl, (cl == 3) ? 2 : (5 * mc - 28), false, (cl == 3));
      check_norm(r_g6, (cl == 3) ? 2 : (5 * mc - 27), false, true);
      cout << "[Part 3] Wreath M_" << cl << "^5 \\rtimes C_5 (" << (5 * mc)
           << " coords): log_5|K_c|=" << exp_ker
           << ", log_5|N_{G4}|=0 (chi descends), log_5|N_{G5}|="
           << ((cl == 3) ? 2 : (5 * mc - 30))
           << " (chi fails to descend; literal W_chi lead=3 != 0), log_5|N_{G4syl}|="
           << ((cl == 3) ? 2 : (5 * mc - 28)) << " (<= K_c), log_5|N_{G6}|=" << exp_ker
           << " (N_{G6} == K_c verified both ways)." << endl;
    }
  }

  // =========================================================================
  // PART 4: S120 25-cell Adian 18-block shear grid W_{k,i} across (U,V), (D,E), (A_*,B_*)
  // =========================================================================
  auto audit_s120_grid = [&](const string& label, const string& uw, const string& vw,
                             size_t exp_min_lit, size_t exp_max_lit, size_t exp_min_short,
                             size_t exp_max_short, int exp_q4_nz, int exp_g41_nz,
                             bool check_row_law) {
    auto conj_str = [&](const string& w, const string& g) { return reduce_w(inv_w(g) + w + g); };
    auto pow_str_short = [&](const string& w, int k) {
      k = mod5(k);
      if (k == 0) return string("");
      string base = (k <= 2) ? w : inv_w(w);
      int rep = (k <= 2) ? k : (5 - k);
      string out;
      for (int r = 0; r < rep; ++r) out += base;
      return reduce_w(out);
    };
    auto pow_str_lit = [&](const string& w, int k) {
      if (k == 0) return string("");
      string base = (k > 0) ? w : inv_w(w);
      int rep = (k > 0) ? k : -k;
      string out;
      for (int r = 0; r < rep; ++r) out += base;
      return reduce_w(out);
    };
    string D_s = reduce_w(vw + uw + uw + vw);
    string a_sh = pow_str_short(D_s, 2), s_sh = pow_str_short(vw, 3);
    string b_sh = conj_str(a_sh, s_sh), c_sh = conj_str(b_sh, s_sh);
    string a_lt = pow_str_lit(D_s, 2), s_lt = pow_str_lit(vw, 3);
    string b_lt = conj_str(a_lt, s_lt), c_lt = conj_str(b_lt, s_lt);
    size_t min_short = 1000000000ULL, max_short = 0;
    size_t min_lit = 1000000000ULL, max_lit = 0;
    array<array<string, 5>, 5> lit_words;
    for (int k = 0; k < 5; ++k) {
      string sk_sh = reduce_w(pow_str_short(a_sh, k) + s_sh);
      string mk_sh = reduce_w(conj_str(c_sh, pow_str_short(b_sh, k)) + pow_str_short(b_sh, -2) + a_sh);
      string sk_lt = reduce_w(pow_str_lit(a_lt, k) + s_lt);
      string mk_lt = reduce_w(conj_str(c_lt, pow_str_lit(b_lt, k)) + pow_str_lit(b_lt, -2) + a_lt);
      for (int i = 0; i < 5; ++i) {
        string xki_sh = conj_str(a_sh, pow_str_short(sk_sh, i));
        string mc_sh = conj_str(mk_sh, xki_sh);
        string Wki_sh = cyclic_w(inv_w(mk_sh) + inv_w(mc_sh) + mk_sh + mc_sh);
        min_short = min(min_short, Wki_sh.size());
        max_short = max(max_short, Wki_sh.size());

        string xki_lt = conj_str(a_lt, pow_str_lit(sk_lt, i));
        string mc_lt = conj_str(mk_lt, xki_lt);
        string Wki_lt_lin = reduce_w(inv_w(mk_lt) + inv_w(mc_lt) + mk_lt + mc_lt);
        lit_words[k][i] = Wki_lt_lin;
        string Wki_lt = cyclic_w(Wki_lt_lin);
        min_lit = min(min_lit, Wki_lt.size());
        max_lit = max(max_lit, Wki_lt.size());
      }
    }
    assert(min_lit == exp_min_lit && max_lit == exp_max_lit);
    assert(min_short == exp_min_short && max_short == exp_max_short);

    auto u36 = q4.eval36(uw), v36 = q4.eval36(vw);
    auto conj36 = [&](const auto& X, const auto& G) { return q4.mul36(q4.inv36(G), q4.mul36(X, G)); };
    auto D36 = q4.mul36(v36, q4.mul36(u36, q4.mul36(u36, v36)));
    auto a36 = q4.pow36(D36, 2), s36 = q4.pow36(v36, 3);
    auto b36 = conj36(a36, s36), c36 = conj36(b36, s36);

    auto u41 = g41.eval(uw), v41 = g41.eval(vw);
    auto conj41 = [&](const auto& X, const auto& G) { return g41.mul(g41.inv(G), g41.mul(X, G)); };
    auto D41 = g41.mul(v41, g41.mul(u41, g41.mul(u41, v41)));
    auto a41 = g41.pow_k(D41, 2), s41 = g41.pow_k(v41, 3);
    auto b41 = conj41(a41, s41), c41 = conj41(b41, s41);

    int nz_r = 0, nz_q4 = 0, nz_q6 = 0, nz_g41 = 0;
    for (int k = 0; k < 5; ++k) {
      auto sk36 = q4.mul36(q4.pow36(a36, k), s36);
      auto mk36 = q4.mul36(conj36(c36, q4.pow36(b36, k)), q4.mul36(q4.pow36(b36, -2), a36));
      auto sk41 = g41.mul(g41.pow_k(a41, k), s41);
      auto mk41 = g41.mul(conj41(c41, g41.pow_k(b41, k)), g41.mul(g41.pow_k(b41, -2), a41));
      for (int i = 0; i < 5; ++i) {
        auto xki36 = conj36(a36, q4.pow36(sk36, i));
        auto W36 = q4.comm36(mk36, conj36(mk36, xki36));
        assert(q4.eval36(lit_words[k][i]) == W36);
        int leadR = 0;
        for (int idx = 1; idx <= 34; ++idx)
          if (W36[idx]) {
            leadR = idx;
            break;
          }
        if (leadR) nz_r++;
        if (leadR || W36[35] || W36[36]) nz_q4++;
        if (leadR || W36[36]) nz_q6++;
        if (check_row_law) {
          assert(int(W36[35]) == mod5(2 * (1 - k)) && int(W36[36]) == 0);
        }

        auto xki41 = conj41(a41, g41.pow_k(sk41, i));
        auto W41 = g41.comm(mk41, conj41(mk41, xki41));
        assert(g41.eval(lit_words[k][i]) == W41);
        int leadG = Grid41Group::lead_idx(W41);
        if (exp_g41_nz == 20) assert((leadG != 0) == (k != 1));
        if (leadG) {
          nz_g41++;
          assert(leadG == 35 && g41.weight[leadG] == 10);
        }
      }
    }
    assert(nz_r == 0 && nz_q4 == exp_q4_nz && nz_q6 == 0 && nz_g41 == exp_g41_nz);
    cout << "[Part 4] S120 25-cell grid [m_k, m_k^{x_{k,i}}] on " << label
         << " (|u|+|v|=" << (uw.size() + vw.size()) << "): cyc_len_lit=[" << min_lit << ".."
         << max_lit << "] (mod5-shortened=[" << min_short << ".." << max_short
         << "]), nz_R=0/25, nz_Q4=" << nz_q4 << "/25, nz_Q6=0/25, nz_Grid41=" << nz_g41 << "/25."
         << endl;
  };
  audit_s120_grid("(U,V)", "ababbaaba", "bbaabaabab", 1336, 8400, 1104, 5040, 0, 0, false);
  audit_s120_grid("(D,E)", "BAbAA", "abbABAbAABABA", 1068, 6720, 876, 4032, 0, 20, false);
  audit_s120_grid("(A_*,B_*)", "aBAAbb", "BaBAAbba", 946, 5848, 774, 3512, 20, 20, true);

  cout << "All AdianCharacterAndGridAudit checks passed (" << (deep ? "--deep" : "default") << ")."
       << endl;
  return 0;
}
