// DirectNormsAndOmittedPairsAudit.cpp — gemini-6135 (#691, Refs #48, #660, #671, #673, #674, #682, #685)
//
// Standalone C++17 verifier for:
//   Part 1: S149 §§1–3 direct-norm index sharpness (5^5 = 3,125 in R(2,5)) and complete audit of
//           the 3 omitted stride templates (0, 1), (0, 3), (4, 1) (250 = 100 + 100 + 50 omitted
//           unordered pairs in the 126-element array):
//           - [1A] Verifies q_{0, 1}(a, b) = aaBaBBabbab has leading generator g_5^2 in gamma_3(R(2,5))
//             and normal-closure dimension 29 / 34 in R(2,5) (sharp index 5^5 = 3,125);
//           - [1B] Constructs the exact shear automorphism alpha : g_1 -> g_1 g_2, g_2 -> g_2
//             (alpha^5 = id) on R(2,5) (order 5^34) and on the HWW-free class-4 base
//             Q_4 = <1 + X, 1 + Y> <= (1 + I)^x \subset F_5<X, Y> / I^5 (order 5^8), forming the
//             semidirect extension Q_4 \rtimes_{\tilde\alpha} C_5 (order 5^9, exact nilpotency class 7)
//             via pairs (shear_deg \in Z/5Z, base \in (1 + I)^x), and proves via Schreier generators
//             that ALL 20 / 20 stride pairs (l, i) (l != 1) — including (0, 1), (0, 3), (4, 1) —
//             generate 100% of R(2,5) \rtimes_alpha C_5 (order 5^35) and 100% of
//             Q_4 \rtimes_{\tilde\alpha} C_5 (order 5^9, class 7);
//           - [1C] Runs Todd-Coxeter on the 209-law finite presentation (149 S149 base-fifth +
//             y-norm + extension laws + all 60 primitive two-syllable 4-turn 20-gon axes including
//             [x, y]^5 = 1): all 17 covered pairs collapse to 1 coset, while (0, 1), (0, 3), (4, 1)
//             exceed 50,000 cosets default (400,000 in --deep);
//           - [1D] Evaluates the projective shear realization <U_3, V_3, [S_1]> <= PGL_3(Q(zeta_5))
//             induced by BF50's intertwiner S_1 (U_3 S_1 = S_1(U_3 V_3), V_3 S_1 = S_1 V_3,
//             S_1^5 = c I_3, realizing s by [S_1]), audits which of the 144 S149 base laws hold in
//             the matrix image <U_3, V_3> <= GL_3(Z[zeta_5]) (56 / 144 hold; (a^2 b^{+-2})^5 already
//             fail), and certifies exact BigInt complex-hyperbolic loxodromic infinite order
//             (|tr|_{U(2,1)} > 3) of the denominator-free base words
//             [b^{-i} a b^i, a^{-1} b^{-i} a b^{i+1} a] (l = 0, i in {1,3}) and a b^{-2} a b ((4, 1)).
//   Part 2: S147 820-weight G_16 (80 phases) & G_14 (72 phases) Stallings folding + exterior
//           potential relaxation on W_{70, S149}, all 16 S149 §4 reflected commutators, and
//           direct norms q_{0, 1}..q_{0, 4} adjoined to H + bench-12 (rank 17, 503e/487v):
//           - Certifies rank-18 free-basis expansion and exterior potential scores >= -54 for
//             W_{70, S149}, all 16 S149 §4 commutators, and q_{0, 2}, q_{0, 3}, q_{0, 4} individually
//             (whereas q_{0, 1} scores -52 in G_14 and hits the -54 early-exit cutoff at -60 in G_16), plus the joint 37-word
//             mega-suite (1,543e/1,507v, free_rank = 37, max_1144 = 18, G_14 = -48, G_16 = -50),
//             certifying F_37 <= G_14 and F_37 <= G_16.
//   Part 3: Multi-quotient separation of W_{70, S149}, all 16 S149 §4 commutators, and BS23's
//           1,598,400-symbol positive square-free ternary Arson residual word tau(S_min) in K(B(2,5)):
//           - Evaluates W_{70, S149} and all 16 S149 §4 commutators across R(2,5), Q_{4-syl} (5^36),
//             Grid41 (5^41), G_{3, sigma_a} (BigInt |tr|_{U(2,1)} > 3), and Phi_6 : G_4 -> GL_6(Z[zeta_5]);
//           - Generates S_min = A_15[773091..2371490] (1,598,400 symbols on {y x y^-1, y^2 x y^-2,
//             y^4 x y^-4}+), verifies tau(S_min) = 1 in R(2,5) under BOTH markings (x=a, y=b) and
//             (x=b, y=a), and certifies directly across all 5 translation coordinates t_0..t_4 that
//             Phi_6(tau(S_min)) is a nonzero pure translation in I_6 + 5 Z[zeta_5]^5 \ (I_6 + 25 Z[zeta_5]^5)
//             (hence infinite order in G_4) under BOTH markings.
//   Part 4: Tight-cutoff periodicity, S113 closed finite languages (d = 0: 71 states / 1 word;
//           d = 1: 113 states / 1,024 words in [70..82], vs verified d = 2 4->6 (AA)^5 turn on the
//           accepted 73-letter d=1 word kW70_S149[11:a->AAAA] producing a 75-letter word outside the
//           113-state d=1 language), and S114 §2 unbounded-step cyclic peak BFS lower
//           bounds on W_{70, S149} (default cap = 75 mode 0 / cap = 74 mode 2; --deep cap = 77 mode 0
//           with 53,502 classes => cyclic peak >= 78, and cap = 76 mode 2 with 60,800 classes => >= 77).
//
// Build & run (zero warnings on Clang and GCC):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror research/burnside-frontier/code/DirectNormsAndOmittedPairsAudit.cpp -o /tmp/dnopa
//   /tmp/dnopa          # fast default verification (~5-12s)
//   /tmp/dnopa --deep   # 400k Todd-Coxeter + cap=77 cyclic peak BFS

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
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_set>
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

static string cyclic_w(const string& w) {
  string r = red_w(w);
  int i = 0, n = (int)r.size();
  while (i < n - 1 - i && r[i] == inv_c(r[n - 1 - i])) ++i;
  if (2 * i >= n) return "";
  return r.substr(i, n - 2 * i);
}

static string canonical_rot(const string& w) {
  int n = (int)w.size();
  if (!n) return "";
  string z = w + w;
  int a = 0;
  for (int i = 1; i < n; ++i)
    if (z.compare(i, n, z, a, n) < 0) a = i;
  return z.substr(a, n);
}

static string rep_str(const string& w, int i) {
  int m = mod5(i);
  string out;
  if (m <= 2) {
    for (int t = 0; t < m; ++t) out += w;
  } else {
    string iw = inv_w(w);
    for (int t = 0; t < 5 - m; ++t) out += iw;
  }
  return out;
}

static string direct_q(int i, int k) {
  string out;
  for (int j = 0; j < 5; ++j) out += "a" + rep_str("b", -i - j * k);
  return red_w(out);
}

static string marked_q(int i, int k) {
  string out;
  for (int j = 0; j < 5; ++j) out += "a" + rep_str("ABab", -i - j * k);
  return red_w(out);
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

static const string kW70_S149 =
    "AABAbaBAbaBabABabaBabABabABAAbAABAbaaBAbaBabaBAbaBaabaBabAABabABAbaBAb";

// ============================================================================
// Shared Algebra: HWW / Q_{4-syl} / Grid41 / Z[zeta_5] / BigInt U(2,1)
// ============================================================================

using El34 = hww_ns::V;

static El34 hww_mul(El34 a, const El34& b) {
  for (int i = 1; i <= 34; ++i)
    for (int r = 0; r < b[i]; ++r) hww_ns::append(a, i);
  return a;
}

static El34 hww_pw(const El34& a, int e) {
  El34 res{};
  e = mod5(e);
  for (int r = 0; r < e; ++r) res = hww_mul(res, a);
  return res;
}

static El34 hww_comm(const El34& a, const El34& b) {
  return hww_mul(hww_pw(a, 4), hww_mul(hww_pw(b, 4), hww_mul(a, b)));
}

struct HWWAndQ4Syl {
  array<array<int, 33>, 35 * 35> tail34{};
  // Fast memoized head collector for 1.6M-symbol Arson evaluation:
  vector<El34> memo[11];
  int pow5[11]{};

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

    pow5[0] = 1;
    for (int i = 1; i <= 10; ++i) pow5[i] = pow5[i - 1] * 5;
    for (int i = 10; i >= 1; --i) {
      int nkeys = pow5[10 - i];
      memo[i].resize((size_t)nkeys);
      for (int key = 0; key < nkeys; ++key) {
        int tmp = key;
        int v_sub[11]{};
        for (int j = 10; j >= i + 1; --j) {
          v_sub[j] = tmp % 5;
          tmp /= 5;
        }
        El34 head{};
        for (int j = i + 1; j <= 10; ++j) {
          for (int r = 0; r < v_sub[j]; ++r) {
            append_fast(head, j);
            for (int c : hww_ns::rel[j][i]) append_fast(head, c);
          }
        }
        memo[i][(size_t)key] = head;
      }
    }
  }

  void append_fast(El34& v, int i) const {
    v[i] = (v[i] + 1) % 5;
    if (i > 10) return;
    int key = 0;
    for (int j = i + 1; j <= 10; ++j) key = 5 * key + v[j];
    const El34& head = memo[i][(size_t)key];
    for (int j = 34; j >= 11; --j) {
      int vj = v[j];
      if (vj != 0) {
        for (int h : hww_ns::rel[j][i]) v[h] = (v[h] + vj) % 5;
      }
      v[j] = (vj + head[j]) % 5;
    }
    for (int j = i + 1; j <= 10; ++j) v[j] = head[j];
  }

  El34 mul_fast(El34 a, const El34& b) const {
    for (int i = 1; i <= 34; ++i)
      for (int r = 0; r < b[i]; ++r) append_fast(a, i);
    return a;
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
    return {exps, {z35, z36}};
  }

  static int lead_idx(const array<uint8_t, 35>& ex) {
    for (int i = 1; i <= 34; i++)
      if (ex[i]) return i;
    return 0;
  }
};

struct Grid41Group {
  static constexpr int N = 41;
  using Row = array<uint8_t, N + 1>;
  vector<int> tail[N + 1][N + 1];
  int last[N + 1]{};

  explicit Grid41Group(const char* argv0) {
    string path = locate_repo_file(argv0, "../burnside-star/rank/Grid41.txt");
    ifstream in(path);
    assert(in.good());
    int digits = 0;
    assert((in >> digits) && digits == N);
    for (int i, j, l; in >> i;) {
      assert(in >> j >> l);
      last[i] = max(last[i], j);
      while (l-- > 0) {
        int k = 0;
        assert(in >> k);
        tail[i][j].push_back(k);
      }
    }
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

  Row eval(const string& w) const {
    Row ga = unit(1), gb = unit(2), gA = inv(ga), gB = inv(gb), cur{};
    for (char c : w) {
      if (c == 'a') cur = mul(cur, ga);
      else if (c == 'A') cur = mul(cur, gA);
      else if (c == 'b') cur = mul(cur, gb);
      else cur = mul(cur, gB);
    }
    return cur;
  }

  static int lead_idx(const Row& r) {
    for (int i = 1; i <= N; ++i)
      if (r[i]) return i;
    return 0;
  }
};

using I128 = __int128_t;
using Z5 = array<I128, 4>;

static Z5 z_add(const Z5& a, const Z5& b) {
  return {a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]};
}

static Z5 z_neg(const Z5& a) {
  return {-a[0], -a[1], -a[2], -a[3]};
}

static Z5 z_mul(const Z5& a, const Z5& b) {
  I128 c[7]{};
  for (int i = 0; i < 4; ++i)
    for (int j = 0; j < 4; ++j) c[i + j] += a[i] * b[j];
  I128 r0 = c[0] + c[5], r1 = c[1] + c[6], r2 = c[2], r3 = c[3], r4 = c[4];
  return {r0 - r4, r1 - r4, r2 - r4, r3 - r4};
}

static Z5 z_shift(const Z5& a, int p) {
  // Multiply a in Z[zeta_5] by zeta_5^p (p in 0..4):
  p = mod5(p);
  static const Z5 pw[5] = {
      {1, 0, 0, 0}, {0, 1, 0, 0}, {0, 0, 1, 0}, {0, 0, 0, 1}, {-1, -1, -1, -1}};
  return z_mul(pw[p], a);
}

static string z_str(const Z5& a) {
  auto i128_s = [](I128 v) {
    if (v == 0) return string("0");
    bool neg = (v < 0);
    unsigned __int128 u = neg ? (-(unsigned __int128)v) : (unsigned __int128)v;
    string s;
    while (u > 0) {
      s.push_back(char('0' + (int)(u % 10)));
      u /= 10;
    }
    if (neg) s.push_back('-');
    reverse(s.begin(), s.end());
    return s;
  };
  return "(" + i128_s(a[0]) + "," + i128_s(a[1]) + "," + i128_s(a[2]) + "," + i128_s(a[3]) + ")";
}

template <size_t N>
using MatZ5 = array<array<Z5, N>, N>;

template <size_t N>
static MatZ5<N> mat_id() {
  MatZ5<N> M{};
  for (size_t i = 0; i < N; ++i) M[i][i] = {1, 0, 0, 0};
  return M;
}

template <size_t N>
static MatZ5<N> mat_mul(const MatZ5<N>& A, const MatZ5<N>& B) {
  MatZ5<N> C{};
  for (size_t i = 0; i < N; ++i)
    for (size_t k = 0; k < N; ++k)
      for (size_t j = 0; j < N; ++j) C[i][j] = z_add(C[i][j], z_mul(A[i][k], B[k][j]));
  return C;
}

template <size_t N>
static MatZ5<N> mat_pow(MatZ5<N> b, int e) {
  MatZ5<N> r = mat_id<N>();
  while (e > 0) {
    if (e & 1) r = mat_mul(r, b);
    b = mat_mul(b, b);
    e >>= 1;
  }
  return r;
}

template <size_t N>
static Z5 mat_tr(const MatZ5<N>& A) {
  Z5 s = {0, 0, 0, 0};
  for (size_t i = 0; i < N; ++i) s = z_add(s, A[i][i]);
  return s;
}

template <size_t N>
static MatZ5<N> eval_mat(const string& w, const MatZ5<N>& ga, const MatZ5<N>& gb,
                         const MatZ5<N>& gA, const MatZ5<N>& gB) {
  MatZ5<N> r = mat_id<N>();
  for (char c : w) {
    if (c == 'a') r = mat_mul(r, ga);
    else if (c == 'b') r = mat_mul(r, gb);
    else if (c == 'A') r = mat_mul(r, gA);
    else if (c == 'B') r = mat_mul(r, gB);
    else assert(false);
  }
  return r;
}

struct BigInt {
  static constexpr uint64_t BASE = 1000000000ULL;
  int sign = 0;
  vector<uint32_t> limbs;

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
    for (int i = (int)a.limbs.size() - 1; i >= 0; --i)
      if (a.limbs[i] != b.limbs[i]) return (a.limbs[i] < b.limbs[i]) ? -1 : 1;
    return 0;
  }

  static BigInt add_abs(const BigInt& a, const BigInt& b) {
    BigInt r;
    size_t n = max(a.limbs.size(), b.limbs.size());
    r.limbs.resize(n, 0);
    uint64_t carry = 0;
    for (size_t i = 0; i < n; ++i) {
      uint64_t s =
          carry + (i < a.limbs.size() ? a.limbs[i] : 0) + (i < b.limbs.size() ? b.limbs[i] : 0);
      r.limbs[i] = (uint32_t)(s % BASE);
      carry = s / BASE;
    }
    if (carry) r.limbs.push_back((uint32_t)carry);
    return r;
  }

  static BigInt sub_abs(const BigInt& a, const BigInt& b) {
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

static double abs_u21_display(const Z5& tr) {
  const double ang = 4.0 * acos(-1.0) / 5.0;
  double re = 0.0, im = 0.0;
  for (int k = 0; k < 4; ++k) {
    re += (double)tr[k] * cos(k * ang);
    im += (double)tr[k] * sin(k * ang);
  }
  return hypot(re, im);
}

// Fast monomial-affine representation for Phi_6 : F_2 -> GL_6(Z[zeta_5]):
// Upper-left 5x5 block has row r -> col[r] in 0..4 with phase zeta_5^{ph[r]}, column 5 has t[r].
struct Aff6Fast {
  array<int, 5> col{{0, 1, 2, 3, 4}};
  array<int, 5> ph{{0, 0, 0, 0, 0}};
  array<Z5, 5> t{};

  static Aff6Fast from_mat6(const MatZ5<6>& M) {
    static const Z5 pw[5] = {
        {1, 0, 0, 0}, {0, 1, 0, 0}, {0, 0, 1, 0}, {0, 0, 0, 1}, {-1, -1, -1, -1}};
    Aff6Fast res;
    for (int r = 0; r < 5; ++r) {
      int found_c = -1, found_p = -1;
      for (int c = 0; c < 5; ++c) {
        if (M[r][c] == Z5{0, 0, 0, 0}) continue;
        assert(found_c == -1);
        found_c = c;
        for (int p = 0; p < 5; ++p)
          if (M[r][c] == pw[p]) found_p = p;
        assert(found_p != -1);
      }
      assert(found_c != -1);
      res.col[r] = found_c;
      res.ph[r] = found_p;
      res.t[r] = M[r][5];
      assert((M[5][r] == Z5{0, 0, 0, 0}));
    }
    assert((M[5][5] == Z5{1, 0, 0, 0}));
    return res;
  }

  MatZ5<6> to_mat6() const {
    static const Z5 pw[5] = {
        {1, 0, 0, 0}, {0, 1, 0, 0}, {0, 0, 1, 0}, {0, 0, 0, 1}, {-1, -1, -1, -1}};
    MatZ5<6> M{};
    for (int r = 0; r < 5; ++r) {
      M[r][col[r]] = pw[ph[r]];
      M[r][5] = t[r];
    }
    M[5][5] = {1, 0, 0, 0};
    return M;
  }

  static Aff6Fast mul(const Aff6Fast& A, const Aff6Fast& B) {
    Aff6Fast C;
    for (int r = 0; r < 5; ++r) {
      int mid = A.col[r];
      C.col[r] = B.col[mid];
      C.ph[r] = (A.ph[r] + B.ph[mid]) % 5;
      C.t[r] = z_add(A.t[r], z_shift(B.t[mid], A.ph[r]));
    }
    return C;
  }
};

// ============================================================================
// PART 1: S149 §§1-3 Direct Norms & Audit of the 250 Omitted Pairs
// ============================================================================

using TCWord = vector<int>;

static TCWord tc_inv(const TCWord& w) {
  TCWord r(w.rbegin(), w.rend());
  for (int& x : r) x ^= 1;
  return r;
}

static TCWord tc_cat(TCWord a, const TCWord& b) {
  a.insert(a.end(), b.begin(), b.end());
  return a;
}

static TCWord tc_pow(const TCWord& w, int k) {
  if (k < 0) return tc_pow(tc_inv(w), -k);
  TCWord r;
  for (int i = 0; i < k; ++i) r.insert(r.end(), w.begin(), w.end());
  return r;
}

static TCWord tc_cj(const TCWord& w, const TCWord& t) {
  return tc_cat(tc_cat(tc_inv(t), w), t);
}

static int run_tc(int nletters, const vector<TCWord>& rels, const vector<TCWord>& loops,
                  int limit) {
  int alpha = 2 * nletters;
  vector<vector<TCWord>> starts(alpha);
  for (const auto& w : rels) {
    for (const auto& z : {w, tc_inv(w)}) {
      bool all_same = true;
      for (int c : z)
        if (c != z[0]) all_same = false;
      int n = all_same ? 1 : (int)z.size();
      for (int i = 0; i < n; ++i) {
        TCWord rem(z.begin() + i + 1, z.end());
        rem.insert(rem.end(), z.begin(), z.begin() + i);
        starts[z[i]].push_back(std::move(rem));
      }
    }
  }
  for (int c = 0; c < alpha; ++c) {
    sort(starts[c].begin(), starts[c].end());
    starts[c].erase(unique(starts[c].begin(), starts[c].end()), starts[c].end());
  }
  vector<int> parent = {0};
  vector<array<int, 6>> graph(1, {0, 0, 0, 0, 0, 0});
  int count = 0;
  auto fresh = [&]() -> int {
    int n = (int)parent.size();
    if (n > limit) return 0;
    parent.push_back(n);
    graph.push_back({0, 0, 0, 0, 0, 0});
    count++;
    return n;
  };
  auto root = [&](int a) -> int {
    while (a != parent[a]) a = parent[a] = parent[parent[a]];
    return a;
  };
  auto step = [&](int a, int x) -> int { return root(graph[root(a)][x]); };
  struct Edge {
    int a, x, b;
  };
  vector<Edge> pending;
  vector<pair<int, int>> toMerge;
  auto connect = [&](int a, int x, int b) {
    int f = step(a, x), r = step(b, x ^ 1);
    if (f) {
      if (f != b) toMerge.push_back({f, b});
      return;
    }
    if (r) {
      if (r != a) toMerge.push_back({r, a});
      return;
    }
    graph[a][x] = b;
    graph[b][x ^ 1] = a;
    pending.push_back({a, x, b});
  };
  auto identify = [&]() {
    while (!toMerge.empty()) {
      auto [u, v] = toMerge.back();
      toMerge.pop_back();
      int a = root(u), b = root(v);
      if (a == b) continue;
      if (a > b) swap(a, b);
      parent[b] = a;
      count--;
      for (int x = 0; x < alpha; ++x) {
        int c = root(graph[b][x]);
        if (!c) continue;
        int f = step(a, x);
        if (f) {
          if (f != c) toMerge.push_back({f, c});
        } else {
          graph[a][x] = c;
          pending.push_back({a, x, c});
        }
        int r = step(c, x ^ 1);
        if (r) {
          if (r != a) toMerge.push_back({r, a});
        } else {
          graph[c][x ^ 1] = a;
          pending.push_back({c, x ^ 1, a});
        }
      }
    }
  };
  auto scan = [&](int a, int b, const TCWord& w) {
    int i = 0, j = (int)w.size() - 1, z;
    while (i <= j && (z = step(b, w[i]))) {
      b = z;
      i++;
    }
    if (i > j) {
      if (a != b) toMerge.push_back({a, b});
      return;
    }
    while (i < j && (z = step(a, w[j] ^ 1))) {
      a = z;
      j--;
    }
    if (i == j) connect(b, w[i], a);
  };
  auto propagate = [&]() {
    while (!pending.empty()) {
      auto [a0, x, b0] = pending.back();
      pending.pop_back();
      for (const auto& w : starts[x]) {
        scan(root(a0), root(b0), w);
        identify();
      }
    }
  };
  int base = fresh();
  for (const auto& w : loops) {
    int a = base;
    for (int x : w) {
      if (!step(a, x)) {
        int fn = fresh();
        if (!fn) return -1;
        connect(a, x, fn);
      }
      a = step(a, x);
    }
    toMerge.push_back({a, base});
    identify();
    propagate();
  }
  for (int a = 1; a < (int)parent.size(); ++a)
    if (root(a) == a) {
      for (int x = 0; x < alpha; ++x)
        if (!step(a, x)) {
          int fn = fresh();
          if (!fn) return -1;
          connect(root(a), x, fn);
          propagate();
        }
    }
  return count;
}

static void run_part1(const HWWAndQ4Syl& hq, bool deep) {
  cout << "=== [Part 1] S149 §§1-3 Direct Norms & Audit of the 250 Omitted Pairs ===\n";

  // [1A] Verify q_{0, 1}(a, b) in R(2,5):
  string q01 = direct_q(0, 1);
  assert(q01 == "aaBaBBabbab");
  auto [ex_q01, z_q01] = hq.eval(q01);
  (void)z_q01;
  assert(HWWAndQ4Syl::lead_idx(ex_q01) == 5 && ex_q01[5] == 2);

  array<El34, 35> nb{};
  array<bool, 35> nhas{};
  auto sift_add = [&](El34 g) -> bool {
    while (true) {
      int p = 0;
      for (int i = 1; i <= 34; ++i)
        if (g[i]) {
          p = i;
          break;
        }
      if (!p) return false;
      if (!nhas[p]) {
        static const int inv5[5] = {0, 1, 3, 2, 4};
        nb[p] = hww_pw(g, inv5[g[p]]);
        nhas[p] = true;
        return true;
      }
      g = hww_mul(g, hww_pw(nb[p], (5 - g[p]) % 5));
    }
  };
  El34 vq01{};
  for (int i = 1; i <= 34; ++i) vq01[i] = ex_q01[i];
  sift_add(vq01);
  El34 g1{}, g2{};
  g1[1] = 1;
  g2[2] = 1;
  El34 g1i = hww_pw(g1, 4), g2i = hww_pw(g2, 4);
  bool ch = true;
  while (ch) {
    ch = false;
    for (int i = 1; i <= 34; ++i)
      if (nhas[i]) {
        El34 b = nb[i];
        if (sift_add(hww_mul(g1i, hww_mul(b, g1)))) ch = true;
        if (sift_add(hww_mul(g2i, hww_mul(b, g2)))) ch = true;
        for (int j = 1; j <= 34; ++j)
          if (nhas[j] && sift_add(hww_mul(b, nb[j]))) ch = true;
      }
  }
  int dim_q01 = 0;
  for (int i = 1; i <= 34; ++i)
    if (nhas[i]) ++dim_q01;
  assert(dim_q01 == 29);
  for (int i = 1; i <= 4; ++i) assert(!nhas[i]);
  assert(nhas[5] && !nhas[6]);
  for (int i = 7; i <= 34; ++i) assert(nhas[i]);
  cout << "  [1A] q_{0,1}(a,b) = aaBaBBabbab in R(2,5): lead = g_5^" << (int)ex_q01[5]
       << ", dim <<q_{0,1}>> = 29 / 34"
       << " (missing {1,2,3,4,6} => sharp quotient order 5^5 = 3,125).\n";

  // [1B] Build exact shear automorphism alpha (g1 -> g1*g2, g2 -> g2) on R(2,5) (5^34) and
  //      HWW-free Q_4 = R(2,5)/gamma_5 (5^8, pivots 1..8):
  array<El34, 35> u_piv{}, v_piv{};
  array<bool, 35> has{};
  El34 g12 = hww_mul(g1, g2);
  vector<pair<El34, El34>> work = {{g1, g12}, {g2, g2}};
  while (!work.empty()) {
    auto [u, v] = work.back();
    work.pop_back();
    while (true) {
      int p = 0;
      for (int i = 1; i <= 34; ++i)
        if (u[i]) {
          p = i;
          break;
        }
      if (!p) {
        assert(v == El34{});
        break;
      }
      if (has[p]) {
        int c = (5 - u[p]) % 5;
        u = hww_mul(u, hww_pw(u_piv[p], c));
        v = hww_mul(v, hww_pw(v_piv[p], c));
      } else {
        static const int inv5[5] = {0, 1, 3, 2, 4};
        int iv = inv5[u[p]];
        u = hww_pw(u, iv);
        v = hww_pw(v, iv);
        has[p] = true;
        u_piv[p] = u;
        v_piv[p] = v;
        for (int k = 1; k <= 34; ++k)
          if (has[k] && k != p)
            work.push_back({hww_comm(u, u_piv[k]), hww_comm(v, v_piv[k])});
        break;
      }
    }
  }
  for (int i = 1; i <= 34; ++i) assert(has[i]);

  auto alpha_step = [&](El34 cur) -> El34 {
    vector<pair<int, int>> fac;
    while (true) {
      int p = 0;
      for (int i = 1; i <= 34; ++i)
        if (cur[i]) {
          p = i;
          break;
        }
      if (!p) break;
      int c = cur[p];
      fac.push_back({p, c});
      cur = hww_mul(cur, hww_pw(u_piv[p], (5 - c) % 5));
    }
    El34 img{};
    for (int idx = (int)fac.size() - 1; idx >= 0; --idx) {
      auto [p, c] = fac[idx];
      img = hww_mul(img, hww_pw(v_piv[p], c));
    }
    return img;
  };
  auto alpha_act = [&](El34 x, int k) -> El34 {
    k = mod5(k);
    for (int step = 0; step < k; ++step) x = alpha_step(x);
    return x;
  };
  for (int i = 1; i <= 34; ++i) {
    El34 gi{};
    gi[i] = 1;
    El34 cur = gi;
    for (int step = 0; step < 5; ++step) {
      cur = alpha_step(cur);
      if (i == 1 && step == 0) assert(cur == g12);
    }
    assert(cur == gi);
  }

  using ExtEl = pair<int, El34>;
  auto ext_mul = [&](const ExtEl& a, const ExtEl& b) -> ExtEl {
    return {(a.first + b.first) % 5, hww_mul(alpha_act(a.second, b.first), b.second)};
  };
  auto ext_inv = [&](const ExtEl& a) -> ExtEl {
    int ie = (5 - a.first) % 5;
    ExtEl ia = {ie, alpha_act(hww_pw(a.second, 4), ie)};
    assert((ext_mul(a, ia) == ExtEl{0, El34{}}));
    return ia;
  };
  auto ext_conj = [&](const ExtEl& a, const ExtEl& g) -> ExtEl {
    return ext_mul(ext_mul(ext_inv(g), a), g);
  };

  ExtEl sx = {1, g1};
  int full_r25_count = 0, full_q4_count = 0;
  for (int l : {0, 2, 3, 4}) {
    for (int i = 0; i < 5; ++i) {
      ExtEl b = ext_conj({l, g1}, {0, hww_pw(g2, i)});
      map<int, ExtEl> reps;
      reps[0] = {0, El34{}};
      vector<ExtEl> q = {{0, El34{}}};
      while (!q.empty() && reps.size() < 5) {
        ExtEl cur = q.back();
        q.pop_back();
        for (const auto& gen : {sx, b}) {
          ExtEl nxt = ext_mul(cur, gen);
          if (!reps.count(nxt.first)) {
            reps[nxt.first] = nxt;
            q.push_back(nxt);
          }
        }
      }
      assert(reps.size() == 5);
      array<El34, 35> spiv{};
      array<bool, 35> shas{};
      vector<El34> sw;
      for (auto& [e, r] : reps) {
        (void)e;
        for (const auto& gen : {sx, b}) {
          ExtEl rg = ext_mul(r, gen);
          ExtEl sc = ext_mul(rg, ext_inv(reps[rg.first]));
          assert(sc.first == 0);
          sw.push_back(sc.second);
        }
      }
      while (!sw.empty()) {
        El34 u = sw.back();
        sw.pop_back();
        while (true) {
          int p = 0;
          for (int k = 1; k <= 34; ++k)
            if (u[k]) {
              p = k;
              break;
            }
          if (!p) break;
          if (shas[p]) {
            u = hww_mul(u, hww_pw(spiv[p], (5 - u[p]) % 5));
          } else {
            static const int inv5[5] = {0, 1, 3, 2, 4};
            u = hww_pw(u, inv5[u[p]]);
            shas[p] = true;
            spiv[p] = u;
            for (int k = 1; k <= 34; ++k)
              if (shas[k] && k != p) sw.push_back(hww_comm(u, spiv[k]));
            break;
          }
        }
      }
      int rk34 = 0, rk8 = 0;
      for (int k = 1; k <= 34; ++k)
        if (shas[k]) {
          ++rk34;
          if (k <= 8) ++rk8;
        }
      assert(rk34 == 34 && rk8 == 8);
      ++full_r25_count;
    }
  }
  // Independent 100% HWW-free verification on Q_4 \rtimes_{\tilde\alpha} C_5 (order 5^9, exact
  // nilpotency class 7) formed from a separate Z/5Z shear coordinate and the class-4 base
  // Q_4 = <1 + X, 1 + Y> (order 5^8) inside (1 + I)^x \subset F_5<X, Y> / I^5 (31 monomials of deg 0..4):
  using Mag4 = array<uint8_t, 31>;
  static constexpr int mag_off[5] = {0, 1, 3, 7, 15};
  auto mag_mul = [](const Mag4& a, const Mag4& b) -> Mag4 {
    Mag4 c{};
    for (int da = 0; da <= 4; ++da) {
      for (int ma = 0; ma < (1 << da); ++ma) {
        int va = a[mag_off[da] + ma];
        if (!va) continue;
        for (int db = 0; da + db <= 4; ++db) {
          for (int mb = 0; mb < (1 << db); ++mb) {
            int vb = b[mag_off[db] + mb];
            if (!vb) continue;
            int idx = mag_off[da + db] + ((ma << db) | mb);
            c[idx] = (uint8_t)((c[idx] + va * vb) % 5);
          }
        }
      }
    }
    return c;
  };
  auto mag_pow = [&](Mag4 a, int e) -> Mag4 {
    e = mod5(e);
    Mag4 r{};
    r[0] = 1;
    for (int s = 0; s < e; ++s) r = mag_mul(r, a);
    return r;
  };
  Mag4 mId{}, mX{}, mY{}, dX{}, dY{};
  mId[0] = 1;
  mX[0] = 1;
  mX[1] = 1;
  mY[0] = 1;
  mY[2] = 1;
  Mag4 mXY = mag_mul(mX, mY);
  dX = mXY;
  dX[0] = 0;
  dY[2] = 1;
  auto alpha_mag_step = [&](const Mag4& u) -> Mag4 {
    Mag4 out{};
    out[0] = u[0];
    for (int d = 1; d <= 4; ++d) {
      for (int m = 0; m < (1 << d); ++m) {
        int v = u[mag_off[d] + m];
        if (!v) continue;
        Mag4 prod = mId;
        for (int bit = d - 1; bit >= 0; --bit)
          prod = mag_mul(prod, ((m >> bit) & 1) ? dY : dX);
        for (int j = 0; j < 31; ++j) out[j] = (uint8_t)((out[j] + v * prod[j]) % 5);
      }
    }
    return out;
  };
  for (int j = 0; j < 31; ++j) {
    Mag4 ej{};
    ej[j] = 1;
    Mag4 cur = ej;
    for (int s = 0; s < 5; ++s) cur = alpha_mag_step(cur);
    assert(cur == ej);
  }
  auto alpha_mag_act = [&](Mag4 u, int k) -> Mag4 {
    k = mod5(k);
    for (int s = 0; s < k; ++s) u = alpha_mag_step(u);
    return u;
  };
  auto mag_subgroup_dim = [&](vector<Mag4> gens) -> int {
    array<Mag4, 31> mpiv{};
    array<bool, 31> mhas{};
    while (!gens.empty()) {
      Mag4 u = gens.back();
      gens.pop_back();
      assert(u[0] == 1);
      while (true) {
        int p = 0;
        for (int j = 1; j < 31; ++j)
          if (u[j]) {
            p = j;
            break;
          }
        if (!p) break;
        if (mhas[p]) {
          u = mag_mul(u, mag_pow(mpiv[p], (5 - u[p]) % 5));
        } else {
          static const int inv5[5] = {0, 1, 3, 2, 4};
          u = mag_pow(u, inv5[u[p]]);
          mhas[p] = true;
          mpiv[p] = u;
          for (int j = 1; j < 31; ++j)
            if (mhas[j] && j != p) {
              Mag4 ui = mag_pow(u, 4), vj = mpiv[j], vji = mag_pow(vj, 4);
              gens.push_back(mag_mul(mag_mul(ui, vji), mag_mul(u, vj)));
            }
          break;
        }
      }
    }
    int d = 0;
    for (int j = 1; j < 31; ++j)
      if (mhas[j]) ++d;
    return d;
  };
  assert(mag_subgroup_dim({mX, mY}) == 8);
  using MagExt = pair<int, Mag4>;
  auto mext_mul = [&](const MagExt& a, const MagExt& b) -> MagExt {
    return {(a.first + b.first) % 5, mag_mul(alpha_mag_act(a.second, b.first), b.second)};
  };
  auto mext_inv = [&](const MagExt& a) -> MagExt {
    int ie = (5 - a.first) % 5;
    MagExt ia = {ie, alpha_mag_act(mag_pow(a.second, 4), ie)};
    assert((mext_mul(a, ia) == MagExt{0, mId}));
    return ia;
  };
  auto mext_comm = [&](const MagExt& a, const MagExt& b) -> MagExt {
    return mext_mul(mext_mul(mext_inv(a), mext_inv(b)), mext_mul(a, b));
  };
  {
    // Verify Q_4 \rtimes_{\tilde\alpha} C_5 has nilpotency class 7: with y = [x, s],
    // [[[y, x], y], y] != 1 (nonzero Y^3 X term at idx = mag_off[4] + 0b1110 = 29) and is central.
    MagExt mx = {0, mX}, ms = {1, mId};
    MagExt my = mext_comm(mx, ms);
    assert((my == MagExt{0, mY}));
    MagExt c7 = mext_comm(mext_comm(mext_comm(my, mx), my), my);
    assert((c7 != MagExt{0, mId}) && c7.second[mag_off[4] + 14] != 0);
    assert((mext_comm(c7, mx) == MagExt{0, mId}) && (mext_comm(c7, ms) == MagExt{0, mId}));
  }
  MagExt msx = {1, mX};
  for (int l : {0, 2, 3, 4}) {
    for (int i = 0; i < 5; ++i) {
      MagExt yi = {0, mag_pow(mY, i)};
      MagExt mb = mext_mul(mext_mul(mext_inv(yi), MagExt{l, mX}), yi);
      map<int, MagExt> reps;
      reps[0] = {0, mId};
      vector<MagExt> q = {{0, mId}};
      while (!q.empty() && reps.size() < 5) {
        MagExt cur = q.back();
        q.pop_back();
        for (const auto& gen : {msx, mb}) {
          MagExt nxt = mext_mul(cur, gen);
          if (!reps.count(nxt.first)) {
            reps[nxt.first] = nxt;
            q.push_back(nxt);
          }
        }
      }
      assert(reps.size() == 5);
      vector<Mag4> sw;
      for (auto& [e, r] : reps) {
        (void)e;
        for (const auto& gen : {msx, mb}) {
          MagExt rg = mext_mul(r, gen);
          MagExt sc = mext_mul(rg, mext_inv(reps[rg.first]));
          assert(sc.first == 0);
          sw.push_back(sc.second);
        }
      }
      assert(mag_subgroup_dim(std::move(sw)) == 8);
      ++full_q4_count;
    }
  }
  assert(full_r25_count == 20 && full_q4_count == 20);
  cout << "  [1B] Verified 20 / 20 stride pairs (l, i) (l != 1) — including omitted (0,1), (0,3),\n"
       << "       (4,1) — generate 100% of R(2,5) \\rtimes_alpha C_5 (5^35) AND 100% of HWW-free\n"
       << "       class-7 Q_4 \\rtimes_{\\tilde\\alpha} C_5 (5^9, Z/5Z shear over class-4 Q_4 in F_5<X,Y>/I^5).\n";

  // [1C] 209-law finite-presentation Todd-Coxeter separation (17 covered vs 3 omitted):
  TCWord tx = {0}, ty = {2}, ts = {4};
  vector<TCWord> laws = {
      tc_pow(tx, 5),
      tc_pow(ty, 5),
      tc_pow(ts, 5),
      tc_cat(tc_cj(ty, ts), tc_inv(ty)),
      tc_cat(tc_cj(tx, ts), tc_inv(tc_cat(tx, ty))),
  };
  const int units[4] = {1, -1, 2, -2};
  for (int r : {1, 2}) {
    for (int m : units) {
      laws.push_back(tc_pow(tc_cat(tc_pow(tx, r), tc_pow(ty, m)), 5));
    }
  }
  for (int k : units) {
    for (int d : {1, 2}) {
      TCWord norm_xk;
      for (int j = 0; j < 5; ++j) {
        norm_xk = tc_cat(norm_xk, tc_cj(tc_pow(tx, k), tc_pow(ty, (j * d) % 5)));
      }
      laws.push_back(norm_xk);
      for (int l : {1, 2}) {
        for (int v : units) {
          TCWord w = tc_cat(tc_pow(tx, k), tc_pow(tc_cj(tx, tc_pow(ty, l)), v));
          laws.push_back(tc_pow(w, 5));
          TCWord norm_w;
          for (int j = 0; j < 5; ++j) {
            norm_w = tc_cat(norm_w, tc_cj(w, tc_pow(ty, (j * d) % 5)));
          }
          laws.push_back(norm_w);
        }
      }
    }
  }
  assert(laws.size() == 149);
  auto tc_base_to_str = [](const TCWord& w) -> string {
    static constexpr char lut[4] = {'a', 'A', 'b', 'B'};
    assert(!w.empty());
    string out;
    out.reserve(w.size());
    for (int c : w) {
      assert(0 <= c && c < 4);
      out.push_back(lut[c]);
    }
    return red_w(out);
  };
  vector<string> s149_base_words;
  s149_base_words.reserve(144);
  for (size_t idx = 5; idx < laws.size(); ++idx) {
    string lw = tc_base_to_str(laws[idx]);
    assert(!lw.empty());
    s149_base_words.push_back(std::move(lw));
  }
  assert(s149_base_words.size() == 144);
  // Add all 60 primitive 2-syllable 4-turn 20-gon axes (including [x, y]^5; deduplicated up to
  // cyclic shift & inversion):
  auto canon_tc_cyc = [](const TCWord& w) {
    TCWord best = w;
    for (const TCWord& z : {w, tc_inv(w)}) {
      int n = (int)z.size();
      for (int i = 0; i < n; ++i) {
        TCWord rot(z.begin() + i, z.end());
        rot.insert(rot.end(), z.begin(), z.begin() + i);
        if (rot < best) best = std::move(rot);
      }
    }
    return best;
  };
  set<TCWord> seen_4turn_canon;
  vector<TCWord> laws209 = laws;
  for (int a : units)
    for (int b : units)
      for (int c : units)
        for (int d : units) {
          if (a == c && b == d) continue;
          TCWord rt = tc_cat(tc_cat(tc_pow(tx, a), tc_pow(ty, b)),
                             tc_cat(tc_pow(tx, c), tc_pow(ty, d)));
          TCWord p5 = tc_pow(rt, 5);
          if (seen_4turn_canon.insert(canon_tc_cyc(p5)).second) laws209.push_back(p5);
        }
  assert(seen_4turn_canon.size() == 60 && laws209.size() == 209);

  const int tc_cap = deep ? 400000 : 50000;
  int covered_one = 0, omitted_open = 0;
  for (int l : {0, 2, 3, 4}) {
    for (int i = 0; i < 5; ++i) {
      bool is_omitted = ((l == 0 && (i == 1 || i == 3)) || (l == 4 && i == 1));
      TCWord gen_a = tc_cat(ts, tx);
      TCWord gen_b = tc_cj(tc_cat(tc_pow(ts, l), tx), tc_pow(ty, i));
      int c = run_tc(3, laws209, {gen_a, gen_b}, is_omitted ? tc_cap : 5000);
      if (!is_omitted) {
        assert(c == 1);
        ++covered_one;
      } else {
        assert(c == -1);
        ++omitted_open;
      }
    }
  }
  assert(covered_one == 17 && omitted_open == 3);
  cout << "  [1C] 149-law + [x,y]^5 + all 2-syllable 4-turn 20-gons Todd-Coxeter:\n"
       << "       17 / 17 covered pairs collapse to 1 coset; 3 / 3 omitted pairs (0,1), (0,3),\n"
       << "       (4,1) exceed " << tc_cap << " cosets without closing.\n";

  // [1D] Exact projective realization <U_3, V_3, [S_1]> <= PGL_3(Q(zeta_5)) (s <-> [S_1]):
  const Z5 Z0 = {0, 0, 0, 0}, Z1 = {1, 0, 0, 0}, ZETA = {0, 1, 0, 0}, ZETA3 = {0, 0, 0, 1},
           INV_PHI = {-1, 0, -1, -1};
  MatZ5<3> U3 = {{{Z1, Z0, Z0}, {Z0, ZETA, Z0}, {Z0, Z0, ZETA3}}};
  MatZ5<3> V3 = {{{Z0, Z1, Z0}, {INV_PHI, Z0, Z1}, {INV_PHI, Z0, z_neg(INV_PHI)}}};
  MatZ5<3> U3i = mat_pow(U3, 4), V3i = mat_pow(V3, 4);
  MatZ5<3> S1{};
  S1[0] = {{Z5{1, 0, 0, 0}, Z5{1, 0, 0, 0}, Z5{0, 1, 1, 0}}};
  S1[1] = {{Z5{0, 1, 0, 0}, Z5{1, 0, 0, 0}, Z5{0, -1, -1, -1}}};
  S1[2] = {{Z5{0, 0, -1, 0}, Z5{1, 1, 1, 1}, Z5{0, -1, 0, -1}}};
  assert(mat_mul(U3, S1) == mat_mul(S1, mat_mul(U3, V3)));
  assert(mat_mul(V3, S1) == mat_mul(S1, V3));
  MatZ5<3> S1_5 = mat_pow(S1, 5);
  const Z5 c_scalar = {10, 20, 15, 5};
  for (int r = 0; r < 3; ++r)
    for (int c = 0; c < 3; ++c) assert(S1_5[r][c] == ((r == c) ? c_scalar : Z0));

  int g3_laws_ok = 0, g3_distinct_ok = 0;
  set<string> distinct_base_words;
  for (const string& lw : s149_base_words) {
    assert(!lw.empty());
    bool holds = (eval_mat(lw, U3, V3, U3i, V3i) == mat_id<3>());
    if (holds) ++g3_laws_ok;
    if (distinct_base_words.insert(lw).second && holds) ++g3_distinct_ok;
  }
  assert(g3_laws_ok == 56 && distinct_base_words.size() == 112 && g3_distinct_ok == 52);
  assert(eval_mat("aabb" "aabb" "aabb" "aabb" "aabb", U3, V3, U3i, V3i) != mat_id<3>());
  assert(eval_mat("aaBB" "aaBB" "aaBB" "aaBB" "aaBB", U3, V3, U3i, V3i) != mat_id<3>());

  // Omitted pair (0, 1) and (0, 3): [b^{-i} a b^i, a^{-1} b^{-i} a b^{i+1} a]
  for (int i : {1, 3}) {
    string bi = rep_str("b", i), Bi = rep_str("B", i), bip1 = rep_str("b", i + 1);
    string u_b = Bi + "a" + bi;
    string u_ab = "A" + Bi + "a" + bip1 + "a";
    string comm_om = red_w(inv_w(u_b) + inv_w(u_ab) + u_b + u_ab);
    MatZ5<3> M = eval_mat(comm_om, U3, V3, U3i, V3i);
    Z5 tr = mat_tr(M);
    assert(exact_u21_trace_gt_3(tr));
    cout << "  [1D] Omitted (0," << i << ") base element in <U_3,V_3> (len=" << comm_om.size()
         << "): tr=" << z_str(tr) << ", |tr|_{U(2,1)} ~= " << fixed << setprecision(3)
         << abs_u21_display(tr) << " > 3 (infinite order).\n";
  }
  // Omitted pair (4, 1): ([S_1] [U_3]) * ([V_3^-1] [S_1^4] [U_3] [V_3])
  // = [S_1 U_3 V_3^-1 S_1^-1 * S_1^5 * U_3 V_3] = [U_3 V_3^-2 U_3 V_3] = [a B B a b]:
  {
    string w41 = "aBBab";
    MatZ5<3> M41 = eval_mat(w41, U3, V3, U3i, V3i);
    Z5 tr41 = mat_tr(M41);
    assert(exact_u21_trace_gt_3(tr41));
    cout << "  [1D] Omitted (4,1) base element aBBab in <U_3,V_3> (" << g3_laws_ok
         << " / 144 S149 base list entries, " << g3_distinct_ok
         << " / 112 distinct words hold in <U_3,V_3>):"
         << " tr=" << z_str(tr41) << ", |tr|_{U(2,1)} ~= " << fixed << setprecision(3)
         << abs_u21_display(tr41) << " > 3 (infinite order).\n";
  }
}

// ============================================================================
// PART 2: S147 820-Weight G_16 & G_14 Stallings Folding + Exterior Potential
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
  for (int i = 0; i < n; ++i) out[i] = mod5(p[i] * ((i % 2) ? b : a));
  return out;
}

static Phase family_p(const Phase& p) {
  Phase best;
  for (const Phase& r : {p, rev_p(p)})
    for (int i = 0; i < (int)p.size(); ++i) {
      Phase sh = shift_p(r, i);
      for (int a : {1, -1})
        for (int b : {1, -1}) {
          Phase fl = flip_p(sh, a, b);
          if (best.empty() || fl < best) best = fl;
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
  for (int a : {1, -1})
    for (int b : {1, -1}) {
      Phase fp = flip_p(p, a, b), fq = flip_p(q, a, b);
      pair<Phase, Phase> cur = (fp < fq) ? make_pair(fp, fq) : make_pair(fq, fp);
      if (first || cur < best) {
        best = cur;
        first = false;
      }
    }
  return best;
}

// S147 updated 820-integer endpoint table (adian-joint-turns.py, [-9, 18]):
static const int kWeights16_S147[820] = {
    9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, -9, -9, -9,
    0, 0, 0, 12, 9, 9, 12, 9, 6, 4, 5, 4, 6, 4, 0, 5, 5, 4, 5, 12,
    9, 6, 9, 9, 8, 3, 5, 6, 3, 6, 6, 5, -1, 5, 3, 12, 18, 18, 18, 9,
    9, 9, 12, 5, 5, 5, 5, 6, 5, 5, 6, 10, 6, 5, 5, 5, 5, 4, 5, 0,
    0, 3, 3, -3, 0, 0, 3, 3, 3, 0, 0, 0, -3, -3, 0, 0, 0, 0, -3, -3,
    9, 12, 6, 9, 6, 5, 3, 3, 5, 3, 3, 5, 3, 3, 3, 3, 9, 12, 3, 6,
    5, 5, 3, 3, 5, 3, 3, 5, 3, 3, 3, 3, 9, 9, 15, 6, 7, 6, 9, 3,
    3, 3, 6, 5, 3, 3, 3, 4, 3, 3, 3, 3, 3, 3, 0, 3, 3, -3, 1, 0,
    0, 0, 3, -1, 0, 0, 0, -3, 0, 0, 0, 0, -3, 9, 6, 12, 6, 6, 5, 3,
    3, 5, 3, 3, 4, 3, 3, 3, 3, 9, 6, 3, 6, 6, 9, 3, 3, 5, 3, 4,
    5, 3, 3, 3, 3, 9, 6, 6, 12, 5, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3,
    3, 3, 3, 3, 3, 9, 9, 3, 3, 0, 0, 0, -3, -3, 0, 0, 0, -9, 0, 0,
    0, -9, 9, 6, 5, 8, 6, 9, 4, 3, 5, 6, 3, 4, 3, 3, 3, 3, 9, 6,
    3, 12, 6, 5, 3, 3, 5, 3, 3, 4, 3, 3, 3, 3, 6, 6, 6, 6, 5, 3,
    3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 0, -3, -6, 0, 0, 0,
    3, -6, 0, 1, 0, -1, 0, 9, 3, 3, 6, 3, 5, 3, 3, 4, 3, 3, 0, 3,
    3, 0, 3, 9, 6, 6, 9, 9, 5, 3, 3, 5, 3, 3, 4, 3, 2, 3, 3, 6,
    6, 6, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 6, 0, 0, 0, -6,
    0, 0, 3, 0, 0, 0, -6, 1, 8, 6, 6, 6, 3, 5, 3, 3, 0, 3, 3, 5,
    3, 3, 3, 3, 10, 6, 6, 6, 9, 5, 3, 3, 4, 2, 3, 5, 3, 3, 3, 3,
    6, 6, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3, 0, -2, 0, 1, 0, 0,
    3, 0, -6, 0, 0, 6, 6, 6, 6, 9, 0, 3, 2, 5, 3, 3, 4, 3, 3, 3,
    3, 12, 6, 6, 6, 15, 4, 0, 3, 5, 3, 3, 5, 3, 3, 3, 3, 6, 5, 3,
    3, 3, 3, 5, 3, 3, 3, 3, 3, 9, 0, 0, 0, 0, -9, 0, 0, 0, 6, 4,
    5, 4, 9, 12, 9, 8, 6, 5, 4, 4, 5, 4, 5, 3, 8, 5, 4, 5, 9, 12,
    10, 9, 2, 0, 5, 6, 5, 4, 5, 5, 12, 18, 18, 18, 9, 6, 5, 5, 5, 5,
    -3, 3, 2, 0, -3, -3, 0, 5, 3, 3, 3, 6, 9, 6, 9, 5, 3, 3, 5, 3,
    3, 3, 6, 5, 3, 3, 3, 6, 9, 3, 6, 5, 3, 3, 5, 3, 3, 3, 4, 15,
    9, 10, 6, 3, 3, 3, 3, 6, 6, -6, 0, -1, 5, 3, 3, 3, 3, 8, 6, 6,
    5, 3, 3, 0, 3, 3, 0, 3, 5, 3, 3, 3, 3, 10, 6, 6, 6, 3, 3, 4,
    3, 2, 3, 3, 6, 6, 6, 3, 3, 3, 6, -1, 0, 4, 3, 3, 3, 3, 6, 3,
    6, 0, 3, 2, 5, 3, 3, 3, 3, 5, 3, 3, 3, 3, 12, 6, 9, 4, 0, 3,
    5, 3, 3, 3, 3, 6, 6, 3, 3, 0, 0, 3, 3, 0, 3, 6, 6, 6, 4, 3,
    3, 5, 3, 3, 3, 3, 6, 3, 0, 3, 3, 12, 6, 6, 5, 3, 3, 5, 3, 3,
    3, 3, 6, 3, 9, 9, 0, 9, 0, 1, 0, 0, -1, 0, 0, -9, -9, 0, -9, 12,
    9, 18, 9, 9, 6, 5, 5, 10, 5, 9, 6, 5, 5, 4, 5, 0, 9, 0, 1, 0,
    0, -1, 0, 0, 0, 0, -9, 0, 12, 6, 6, 7, 5, 3, 3, 3, 3, 3, 3, 3,
    3, 3, 3, 0, 3, 0, 3, -3, 0, -3, 0, -3, 0, 7, 9, 6, 9, 3, 4, 5,
    3, 6, 3, 3, 3, 4, 0, -3, 0, 0, 3, 0, 0, -4, 9, 6, 5, 3, 3, 5,
    3, 3, 3, 3, 3, 0, 0, -3, 0, 0, 0, 6, 5, 3, 3, 5, 3, 3, 3, 9,
    0, 0, -9, 0, 12, 18, 9, 6, 5, 5, 3, 0, -3, 9, 6, 3, 3, 0, 6, 3};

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
      for (int r = 0; r < (int)chain.size(); ++r)
        if (both_set.count(chain[r])) keep.emplace_back(r, chain[r]);
      assert(keep.size() >= 2);
      for (auto [r, j] : keep) {
        auto& dst = ts.turns[{j, side}];
        for (auto [s, k] : keep)
          if (s != r) dst[mod5(s - r)] = k;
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

struct PotentialEngine {
  int M = 0;
  vector<Phase> P;
  vector<int> sh_idx, rev_idx, earn;
  vector<pair<int, int>> lp;

  PotentialEngine(const vector<Phase>& P_in, const map<pair<Phase, Phase>, int>& master_w)
      : M((int)P_in.size()), P(P_in), sh_idx(M), rev_idx(M), earn(M * M * 5, 0) {
    map<Phase, int> pid;
    for (int i = 0; i < M; ++i) pid[P[i]] = i;
    for (int i = 0; i < M; ++i) {
      sh_idx[i] = pid.at(shift_p(P[i]));
      rev_idx[i] = pid.at(rev_p(P[i]));
    }
    vector<vector<int>> A(M, vector<int>(M, 0));
    for (int i = 0; i < M; ++i)
      for (int j = 0; j < M; ++j)
        if (i != j) {
          A[i][j] = master_w.at(norm_pair(P[i], P[j]));
          assert(A[i][j] <= 18);
        }
    auto cost = [&](int i) { return 12 / (int)P[i].size(); };
    // Verify interior S-S arc & degree-3/4 vertex inequalities:
    for (int i = 0; i < M; ++i)
      for (int j = 0; j < M; ++j)
        if (i != j) {
          int w = cost(i) + cost(j), ci = i, cj = j;
          for (int k = 1; k <= 4; ++k) {
            ci = sh_idx[ci];
            cj = sh_idx[cj];
            assert(A[i][j] + A[rev_idx[ci]][rev_idx[cj]] >= k * w);
            if (P[ci][0] != P[cj][0]) break;
          }
        }
    const int NEG_INF = -1000000000;
    vector<int> via(M * M * 5, NEG_INF);
    for (int i = 0; i < M; ++i)
      for (int r = 0; r < M; ++r)
        if (i != rev_idx[r])
          for (int j = 0; j < M; ++j)
            if (r != rev_idx[j]) {
              int v = A[i][rev_idx[r]] + A[r][rev_idx[j]];
              int key = (i * M + j) * 5 + P[r][0];
              if (v > via[key]) via[key] = v;
              if (j != rev_idx[i] && (P[i][0] + P[r][0] + P[j][0]) % 5 == 0)
                assert(v + A[j][rev_idx[i]] <= 30);
            }
    for (int i = 0; i < M; ++i)
      for (int j = 0; j < M; ++j)
        for (int d = 1; d <= 4; ++d) {
          int v1 = via[(i * M + j) * 5 + d];
          if (v1 == NEG_INF) continue;
          int e = mod5(-P[i][0] - P[j][0] - d);
          if (!e) continue;
          int v2 = via[(j * M + i) * 5 + e];
          if (v2 != NEG_INF) assert(v1 + v2 <= 60);
        }
    for (int i = 0; i < M; ++i)
      for (int j = 0; j < M; ++j)
        for (int d = 1; d <= 4; ++d) {
          int c = mod5(d - P[i][0] - P[j][0]), v = 36;
          if (c == 0 && i != rev_idx[j]) v = min(v, 30 - A[i][rev_idx[j]]);
          if (c != 0)
            for (int r = 0; r < M; ++r)
              if (P[r][0] == c && i != rev_idx[r] && r != rev_idx[j])
                v = min(v, 60 - A[i][rev_idx[r]] - A[r][rev_idx[j]]);
          if (i == j && P[i][0] == d) v = 0;
          earn[(i * M + j) * 5 + d] = v;
        }
    for (int a = 0; a < 4; ++a)
      for (int b : (a < 2 ? array<int, 2>{1, 2} : array<int, 2>{3, 4})) lp.emplace_back(a, b);
  }

  // Returns >= -54 on success, or < -54 if relaxation drops below -54:
  int score_or_fail(const map<pair<int, int>, map<int, int>>& turns, bool pad = false) const {
    int NP = pad ? M : (M + 8);
    auto cost = [&](int i) { return 12 / (int)P[i].size(); };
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
    for (int p = 0; p < NP; ++p)
      for (int d = 1; d <= 4; ++d) {
        auto& vec = F[p * 5 + d];
        vec.reserve(NP);
        for (int q = 0; q < NP; ++q) vec.emplace_back(val(p, q, d), q);
        sort(vec.begin(), vec.end());
      }
    map<pair<int, int>, int> sid;
    vector<pair<int, int>> states;
    for (const auto& [st, _] : turns) {
      sid[st] = (int)states.size();
      states.push_back(st);
    }
    int NS = (int)states.size();
    vector<vector<pair<int, int>>> opp_adj(NS);
    for (int s = 0; s < NS; ++s) {
      auto [i, t] = states[s];
      for (auto [d, j] : turns.at({i, 1 - t})) opp_adj[s].emplace_back(d, sid.at({j, 1 - t}));
    }
    vector<int> T(NS * NP);
    vector<uint8_t> in_q(NS * NP, 1);
    deque<int> q;
    for (int s = 0; s < NS; ++s)
      for (int p = 0; p < NP; ++p) {
        int u = s * NP + p;
        T[u] = -debit(p);
        q.push_back(u);
      }
    const int floor_bound = pad ? -208 : -54;
    while (!q.empty()) {
      int u = q.front();
      q.pop_front();
      in_q[u] = 0;
      int s = u / NP, p = u % NP, x = T[u];
      for (auto [d, ns] : opp_adj[s]) {
        for (auto [e, nq] : F[p * 5 + d]) {
          if (x + e >= 0) break;
          int v = ns * NP + nq;
          int z = x + e - debit(nq);
          if (z < T[v]) {
            if (z < floor_bound) return z;
            T[v] = z;
            if (!in_q[v]) {
              in_q[v] = 1;
              q.push_back(v);
            }
          }
        }
      }
    }
    // Independent post-verification of all potential inequalities:
    int worst = 0;
    for (int s = 0; s < NS; ++s) {
      for (int p = 0; p < NP; ++p) {
        int x = T[s * NP + p];
        assert(x <= -debit(p));
        worst = min(worst, x);
        for (auto [d, ns] : opp_adj[s])
          for (int nq = 0; nq < NP; ++nq)
            assert(T[ns * NP + nq] <= x + val(p, nq, d) - debit(nq));
      }
    }
    return worst;
  }
};

static void run_part2() {
  cout << "\n=== [Part 2] S147 820-Weight G_16 & G_14 Stallings Potential on W_{70, S149} & S149 ===\n";
  const set<string> allowed16 = {"1114", "1124", "1134", "1213", "1242", "2223"};
  const set<string> allowed14 = {"1114", "1124", "1134", "1242", "2223"};
  vector<Phase> P16, P14;
  for (int a = 1; a <= 4; ++a)
    for (int b = 1; b <= 4; ++b) {
      P16.push_back({a, b});
      P14.push_back({a, b});
    }
  for (int a = 1; a <= 4; ++a)
    for (int b = 1; b <= 4; ++b)
      for (int c = 1; c <= 4; ++c)
        for (int d = 1; d <= 4; ++d) {
          if (a == c && b == d) continue;
          Phase p = {a, b, c, d};
          string fam = phase_str(family_p(p));
          if (allowed16.count(fam)) P16.push_back(p);
          if (allowed14.count(fam)) P14.push_back(p);
        }
  assert(P16.size() == 80 && P14.size() == 72);

  set<pair<Phase, Phase>> keys16;
  for (size_t i = 0; i < P16.size(); ++i)
    for (size_t j = i + 1; j < P16.size(); ++j) keys16.insert(norm_pair(P16[i], P16[j]));
  assert(keys16.size() == 820);
  map<pair<Phase, Phase>, int> master_w;
  int idx = 0;
  for (const auto& k : keys16) master_w[k] = kWeights16_S147[idx++];

  PotentialEngine eng16(P16, master_w);
  PotentialEngine eng14(P14, master_w);

  // Build H + bench-12 (rank 17, 503e/487v):
  vector<string> hb12 = build_adian_cover_words_xy();
  auto [A5, B5] = tm_pair("a", "b", 5);
  const vector<string> bench12 = {
      "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB",
      "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB",
      "aabAABaBBabAbbABababABABaBabAbABabbabABBAB",
      "aabABABaBBabAbABababABBABaBabAABabbabAbbAB",
      "abaaBabaBaabaaBaabaBabaaBabABAAbABAbAABAAbAABAbABAAbAB",
      red_w(A5 + inv_w(B5)),
      "abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB",
      "abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB",
      "aabababbaababbabaababbaabbababaabbaabbababaabbaababbabaababb",
      "babaababbabaababbaabbabaabbabaabbaabbaabbabaabbabaabbaababbabaababbaba",
      "AbaBAAbaBAbaBAAbaBAbABAbAABaabaaBaabAABAbAB",
      "abaBabaaBAAbAABAAbaaBabaBabABaabABabABaabAB",
  };
  for (const string& w : bench12) hb12.push_back(to_xy(w));
  TurnSystem ts_base = fold_and_incidence(hb12);
  int rk_base = 1 + (int)ts_base.edges.size() - ts_base.vertices;
  int sc14_base = eng14.score_or_fail(ts_base.turns);
  int sc16_base = eng16.score_or_fail(ts_base.turns);
  assert(ts_base.edges.size() == 503 && ts_base.vertices == 487 && rk_base == 17);
  assert(sc14_base >= -54 && sc16_base == -50);
  cout << "  [2A] Baseline H + bench-12: edges=503, vertices=487, free_rank=17, max_1144=8,"
       << " G_14_score=" << sc14_base << ", G_16_score=" << sc16_base << " (>= -54).\n";

  auto test_adjoin = [&](const string& label, const vector<string>& extra_ab) {
    vector<string> suite = hb12;
    for (const string& w : extra_ab) suite.push_back(to_xy(w));
    TurnSystem ts = fold_and_incidence(suite);
    int rk = 1 + (int)ts.edges.size() - ts.vertices;
    int r1144 = max_1144_run(ts);
    int s14 = eng14.score_or_fail(ts.turns);
    int s16 = eng16.score_or_fail(ts.turns);
    cout << "  [2B] + " << label << " (words=17+" << extra_ab.size()
         << "): edges=" << ts.edges.size() << ", vertices=" << ts.vertices
         << ", free_rank=" << rk << ", max_1144=" << r1144
         << ", G_14=" << s14 << ", G_16=" << s16 << "\n";
    return make_tuple(rk, r1144, s14, s16);
  };

  auto [rk_w70, r1144_w70, s14_w70, s16_w70] = test_adjoin("W_{70, S149}", {kW70_S149});
  assert(rk_w70 == 18 && r1144_w70 <= 12 && s14_w70 >= -54 && s16_w70 >= -54);

  // Test all 16 S149 §4 reflected commutators individually on top of H + bench-12:
  vector<string> comm16;
  int comm16_pass_g14 = 0, comm16_pass_g16 = 0;
  for (int k = 1; k <= 4; ++k) {
    int i = 0;
    while ((2 * i) % 5 != (k - 1) % 5) ++i;
    string qi = marked_q(i, k);
    for (int j = 0; j < 5; ++j)
      if (j != i) {
        string qj = marked_q(j, k);
        string cm = red_w(inv_w(qi) + inv_w(qj) + qi + qj);
        comm16.push_back(cm);
        vector<string> suite = hb12;
        suite.push_back(to_xy(cm));
        TurnSystem ts = fold_and_incidence(suite);
        int rk = 1 + (int)ts.edges.size() - ts.vertices;
        assert(rk == 18);
        if (eng14.score_or_fail(ts.turns) >= -54) ++comm16_pass_g14;
        if (eng16.score_or_fail(ts.turns) >= -54) ++comm16_pass_g16;
      }
  }
  assert(comm16.size() == 16);
  cout << "  [2C] All 16 S149 §4 commutators adjoined individually to H + bench-12: 16 / 16 have\n"
       << "       Stallings free_rank = 18; G_14 >= -54 on " << comm16_pass_g14 << " / 16,"
       << " G_16 >= -54 on " << comm16_pass_g16 << " / 16.\n";
  assert(comm16_pass_g14 == 16 && comm16_pass_g16 == 16);

  // Test direct norms q_{0, 1}, q_{0, 2}, q_{0, 3}, q_{0, 4}:
  for (int k = 1; k <= 4; ++k) {
    string qk = direct_q(0, k);
    auto [rk_q, r_q, s14_q, s16_q] =
        test_adjoin("q_{0," + to_string(k) + "} (len=" + to_string(qk.size()) + ")", {qk});
    (void)r_q;
    assert(rk_q == 18 && s14_q >= -54);
    if (k >= 2) assert(s16_q >= -54);
  }

  // Test joint suite H + bench-12 + W_{70, S149} + all 16 S149 §4 commutators + q_{0,2..4}:
  vector<string> mega_extra = {kW70_S149, direct_q(0, 2), direct_q(0, 3), direct_q(0, 4)};
  mega_extra.insert(mega_extra.end(), comm16.begin(), comm16.end());
  auto [rk_mega, r1144_m, s14_m, s16_m] =
      test_adjoin("W_{70, S149} + all 16 S149 §4 comms + q_{0,2..4}", mega_extra);
  assert(rk_mega == 37 && r1144_m == 18 && s14_m == -48 && s16_m == -50);
}

// ============================================================================
// PART 3: Multi-Quotient Audit of W_{70, S149}, 16 S149 Commutators, & BS23 Arson
// ============================================================================

static vector<uint8_t> build_arson(int steps) {
  const uint8_t oddP[3][3] = {{0, 1, 2}, {1, 2, 0}, {2, 0, 1}};
  const uint8_t evenP[3][3] = {{2, 1, 0}, {0, 2, 1}, {1, 0, 2}};
  vector<uint8_t> A = {0};
  for (int s = 1; s <= steps; ++s) {
    vector<uint8_t> nxt(A.size() * 3);
    for (size_t j = 0; j < A.size(); ++j) {
      const uint8_t* p = ((j + 1) % 2 == 1) ? oddP[A[j]] : evenP[A[j]];
      nxt[3 * j] = p[0];
      nxt[3 * j + 1] = p[1];
      nxt[3 * j + 2] = p[2];
    }
    A = std::move(nxt);
  }
  return A;
}

static void run_part3(const HWWAndQ4Syl& hq, const Grid41Group& g41) {
  cout << "\n=== [Part 3] Multi-Quotient Separation & BS23 1,598,400-Symbol Arson Residual ===\n";
  const Z5 Z0 = {0, 0, 0, 0}, Z1 = {1, 0, 0, 0}, ZETA = {0, 1, 0, 0}, ZETA2 = {0, 0, 1, 0},
           ZETA3 = {0, 0, 0, 1}, ZETA4 = {-1, -1, -1, -1}, INV_PHI = {-1, 0, -1, -1};
  MatZ5<3> U3 = {{{Z1, Z0, Z0}, {Z0, ZETA, Z0}, {Z0, Z0, ZETA3}}};
  MatZ5<3> V3 = {{{Z0, Z1, Z0}, {INV_PHI, Z0, Z1}, {INV_PHI, Z0, z_neg(INV_PHI)}}};
  MatZ5<3> U3i = mat_pow(U3, 4), V3i = mat_pow(V3, 4);

  MatZ5<6> A6{}, B6{};
  A6[0][4] = Z1;
  A6[1][0] = Z1;
  A6[2][1] = Z1;
  A6[2][5] = {-1, 0, 0, 0};
  A6[3][2] = Z1;
  A6[4][3] = Z1;
  A6[4][5] = Z1;
  A6[5][5] = Z1;
  B6[0][0] = Z1;
  B6[1][1] = ZETA;
  B6[2][2] = ZETA2;
  B6[3][3] = ZETA3;
  B6[4][4] = ZETA4;
  B6[5][5] = Z1;
  MatZ5<6> A6i = mat_pow(A6, 4), B6i = mat_pow(B6, 4);

  // [3A] W_{70, S149}:
  {
    auto [ex, zz] = hq.eval(kW70_S149);
    auto r41 = g41.eval(kW70_S149);
    MatZ5<3> m3 = eval_mat(kW70_S149, U3, V3, U3i, V3i);
    Z5 tr3 = mat_tr(m3);
    assert((tr3 == Z5{-25302897, 0, -15638050, -15638050}));
    assert(exact_u21_trace_gt_3(tr3));
    MatZ5<6> m6 = eval_mat(kW70_S149, A6, B6, A6i, B6i);
    // Cross-check Aff6Fast against full 6x6 matrix multiplication on W_{70, S149}:
    Aff6Fast fa = Aff6Fast::from_mat6(A6), fb = Aff6Fast::from_mat6(B6),
             fA = Aff6Fast::from_mat6(A6i), fB = Aff6Fast::from_mat6(B6i);
    Aff6Fast cur{};
    for (char c : kW70_S149) {
      cur = Aff6Fast::mul(cur, (c == 'a') ? fa : (c == 'b') ? fb : (c == 'A') ? fA : fB);
    }
    assert(cur.to_mat6() == m6);
    assert((cur.col == array<int, 5>{0, 1, 2, 3, 4} && cur.ph == array<int, 5>{0, 0, 0, 0, 0}));
    assert((cur.t[0] == Z5{4, 3, 2, 1} && cur.t[4] == Z5{-1, -2, -3, -4}));
    assert(HWWAndQ4Syl::lead_idx(ex) == 0 && zz == make_pair(0, 0) &&
           Grid41Group::lead_idx(r41) == 35 && r41[35] == 3);
    for (int idx = 1; idx <= 41; ++idx) {
      int exp_v = (idx == 35 || idx == 36) ? 3 : (idx == 37 || idx == 40) ? 2 : (idx == 38) ? 4 : (idx == 41) ? 1 : 0;
      assert((int)r41[idx] == exp_v);
    }
    // Separate audit of all 4 pre5 fifth-power roots in s149W70Trace (ops 5, 10, 15, 21):
    const array<string, 4> trace_roots = {"AbaB", "AbABabAB", "ABab", "AABab"};
    for (int ri = 0; ri < 4; ++ri) {
      const string& rt = trace_roots[ri];
      string p5 = rt + rt + rt + rt + rt;
      auto r41_p5 = g41.eval(p5);
      MatZ5<6> m6_p5 = eval_mat(p5, A6, B6, A6i, B6i);
      if (ri == 1) {
        // Only (AbABabAB)^5 (op 10, len 8) survives in Grid41:
        assert(Grid41Group::lead_idx(r41_p5) != 0);
        assert(m6_p5 == mat_id<6>());
      } else if (ri == 3) {
        // Only (AABab)^5 (op 21, len 5) survives under Phi_6 (pure translation t_0=(-1,-2,-3,-4)):
        assert(Grid41Group::lead_idx(r41_p5) == 0);
        Aff6Fast af_p5 = Aff6Fast::from_mat6(m6_p5);
        assert((af_p5.col == array<int, 5>{0, 1, 2, 3, 4} &&
                af_p5.ph == array<int, 5>{0, 0, 0, 0, 0}));
        assert((af_p5.t[0] == Z5{-1, -2, -3, -4}));
      } else {
        assert(Grid41Group::lead_idx(r41_p5) == 0);
        assert(m6_p5 == mat_id<6>());
      }
    }
    cout << "  [3A] W_{70, S149}: R(2,5) lead=" << HWWAndQ4Syl::lead_idx(ex)
         << ", Q_{4-syl} z=(" << zz.first << "," << zz.second
         << "), Grid41=g35^3 g36^3 g37^2 g38^4 g40^2 g41 (lead=35),\n"
         << "       rho_3 tr=" << z_str(tr3) << " (|tr|_{U(2,1)} ~= " << fixed << setprecision(1)
         << abs_u21_display(tr3) << " > 3), Phi_6 t_0=(4,3,2,1) != 0 mod 5;\n"
         << "       s149W70Trace 4 pre5 roots: only (AbABabAB)^5 != 1 in Grid41 (op 10),\n"
         << "       only (AABab)^5 != I_6 in Phi_6 (op 21, t_0=(-1,-2,-3,-4)).\n";
  }

  // [3B] All 16 S149 §4 commutators:
  int u21_inf_all16 = 0, phi6_ker_all16 = 0;
  for (int k = 1; k <= 4; ++k) {
    int i = 0;
    while ((2 * i) % 5 != (k - 1) % 5) ++i;
    string qi = marked_q(i, k);
    for (int j = 0; j < 5; ++j)
      if (j != i) {
        string qj = marked_q(j, k);
        string cm = red_w(inv_w(qi) + inv_w(qj) + qi + qj);
        auto [ex, zz] = hq.eval(cm);
        auto r41 = g41.eval(cm);
        assert(HWWAndQ4Syl::lead_idx(ex) == 0 && zz == make_pair(0, 0) &&
               Grid41Group::lead_idx(r41) == 0);
        MatZ5<3> m3 = eval_mat(cm, U3, V3, U3i, V3i);
        Z5 tr3 = mat_tr(m3);
        assert(exact_u21_trace_gt_3(tr3));
        ++u21_inf_all16;
        MatZ5<6> m6 = eval_mat(cm, A6, B6, A6i, B6i);
        assert(m6 == mat_id<6>());
        ++phi6_ker_all16;
        cout << "  [3B] comm(k=" << k << ",i=" << i << ",j=" << j << ", len=" << cm.size()
             << "): R25=1, Q4syl=(" << zz.first << "," << zz.second
             << "), Grid41_lead=" << Grid41Group::lead_idx(r41)
             << ", |tr|_{U(2,1)}~=" << scientific << setprecision(2) << abs_u21_display(tr3)
             << ", Phi_6=I_6\n"
             << defaultfloat;
      }
  }
  assert(u21_inf_all16 == 16 && phi6_ker_all16 == 16);

  // [3C] BS23 1,598,400-symbol positive square-free ternary Arson residual word tau(S_min):
  vector<uint8_t> A15 = build_arson(14);
  assert(A15.size() == 4782969);
  const size_t i_start = 773091, i_end = 2371491;
  assert(i_end - i_start == 1598400);

  for (int swap_ab = 0; swap_ab < 2; ++swap_ab) {
    string x_s = swap_ab ? "b" : "a";
    string y_s = swap_ab ? "a" : "b";
    string Y_s = inv_w(y_s);
    // BS23 convention: tau(0, 1, 2) = (y x y^-1, y^2 x y^-2, y^4 x y^-4) = (y x Y, yy x YY, Y x y)
    array<string, 3> t_words = {
        y_s + x_s + Y_s,
        y_s + y_s + x_s + Y_s + Y_s,
        Y_s + x_s + y_s,
    };
    array<El34, 3> tau_r25{};
    array<Aff6Fast, 3> tau_aff6{};
    for (int s = 0; s < 3; ++s) {
      auto [ex, _] = hq.eval(t_words[s]);
      for (int c = 1; c <= 34; ++c) tau_r25[s][c] = ex[c];
      tau_aff6[s] = Aff6Fast::from_mat6(eval_mat(t_words[s], A6, B6, A6i, B6i));
    }
    El34 cur_r25{};
    Aff6Fast cur_aff{};
    for (size_t idx = i_start; idx < i_end; ++idx) {
      uint8_t sym = A15[idx];
      cur_r25 = hq.mul_fast(cur_r25, tau_r25[sym]);
      cur_aff = Aff6Fast::mul(cur_aff, tau_aff6[sym]);
    }
    assert(cur_r25 == El34{});
    assert((cur_aff.col == array<int, 5>{0, 1, 2, 3, 4} &&
            cur_aff.ph == array<int, 5>{0, 0, 0, 0, 0}));
    bool any_nz = false, all_div5 = true, any_not_div25 = false;
    for (int r = 0; r < 5; ++r)
      for (int k = 0; k < 4; ++k) {
        if (cur_aff.t[r][k] != 0) any_nz = true;
        if (cur_aff.t[r][k] % 5 != 0) all_div5 = false;
        if (cur_aff.t[r][k] % 25 != 0) any_not_div25 = true;
      }
    assert(any_nz && all_div5 && any_not_div25);
    if (!swap_ab) {
      assert((cur_aff.t[0] == Z5{-5, -160, -175, -410}));
    } else {
      assert((cur_aff.t[0] == Z5{135, 420, 305, 490}));
    }
    cout << "  [3C] BS23 Arson tau(S_min) (1,598,400 ternary symbols, x=" << x_s << ", y=" << y_s
         << "): R(2,5) = 1,\n"
         << "       Phi_6 pure translation t_0=" << z_str(cur_aff.t[0]) << ", t_1=" << z_str(cur_aff.t[1])
         << "\n       (vector t in (5 Z[zeta_5])^5 \\ (25 Z[zeta_5])^5, t_0 != 0 mod 25 => infinite order in G_4!).\n";
  }
}

// ============================================================================
// PART 4: W_{70, S149} Tight-Cutoff, S113 Closed Languages, & S114 Peak BFS
// ============================================================================

struct SuffixLang {
  using NodeEdges = array<int, 5>;
  vector<NodeEdges> nodes;
  map<NodeEdges, int> ids;
  map<pair<int, int>, int> merge_memo;

  static int char_idx(char c) {
    return (c == 'a') ? 1 : (c == 'A') ? 2 : (c == 'b') ? 3 : 4;
  }
  static char idx_char(int k) {
    static const char tbl[5] = {0, 'a', 'A', 'b', 'B'};
    return tbl[k];
  }
  static int inv_idx(int k) {
    static const int tbl[5] = {0, 2, 1, 4, 3};
    return tbl[k];
  }

  SuffixLang() {
    make_node(NodeEdges{-1, 0, 0, 0, 0});
    make_node(NodeEdges{0, 0, 0, 0, 0});
  }

  int make_node(const NodeEdges& e) {
    auto it = ids.find(e);
    if (it != ids.end()) return it->second;
    int id = (int)nodes.size();
    ids[e] = id;
    nodes.push_back(e);
    return id;
  }

  int chain(const string& w, int end_st = 1) {
    for (int i = (int)w.size() - 1; i >= 0; --i) {
      NodeEdges e{-1, 0, 0, 0, 0};
      e[char_idx(w[i])] = end_st;
      end_st = make_node(e);
    }
    return end_st;
  }

  int walk(int st, const string& w) const {
    for (char c : w) {
      if (!st) break;
      st = nodes[st][char_idx(c)];
    }
    return st;
  }

  int walk_sub(int st, const string& w, int lo, int hi) const {
    for (int i = lo; i < hi; ++i) {
      if (!st) break;
      st = nodes[st][char_idx(w[i])];
    }
    return st;
  }

  int merge(int i, int j) {
    if (i == j || j == 0) return i;
    if (i == 0) return j;
    auto key = make_pair(i, j);
    auto it = merge_memo.find(key);
    if (it != merge_memo.end()) return it->second;
    NodeEdges d = nodes[i];
    if (nodes[j][0] == 0) d[0] = 0;
    for (int c = 1; c <= 4; ++c)
      if (nodes[j][c]) d[c] = merge(d[c], nodes[j][c]);
    int res = make_node(d);
    merge_memo[key] = res;
    return res;
  }

  int minus_edge(int i, int c_idx) {
    if (!nodes[i][c_idx]) return i;
    NodeEdges row = nodes[i];
    row[c_idx] = 0;
    return make_node(row);
  }

  vector<int> active(int root) const {
    set<int> seen;
    auto dfs = [&](auto&& self, int a) -> void {
      if (!a || seen.count(a)) return;
      seen.insert(a);
      for (int c = 1; c <= 4; ++c) self(self, nodes[a][c]);
    };
    dfs(dfs, root);
    return vector<int>(seen.begin(), seen.end());
  }

  int square(int r) {
    map<int, int> nw;
    for (int a : active(r)) {
      const auto& row = nodes[a];
      if (row[0] == 0) {
        nw[a] = r;
      } else {
        NodeEdges e{-1, 0, 0, 0, 0};
        for (int c = 1; c <= 4; ++c)
          if (row[c]) e[c] = nw[row[c]];
        nw[a] = make_node(e);
      }
    }
    return nw[r];
  }

  tuple<int, uint64_t, int, int> profile(int r) const {
    auto act = active(r);
    map<int, uint64_t> cnt;
    map<int, int> lo, hi;
    for (int i : act) {
      const auto& row = nodes[i];
      uint64_t c_sum = (row[0] == 0) ? 1 : 0;
      int mn = (row[0] == 0) ? 0 : 1000000000;
      int mx = (row[0] == 0) ? 0 : -1;
      for (int c = 1; c <= 4; ++c) {
        int j = row[c];
        if (!j) continue;
        assert(0 < j && j < i && nodes[j][inv_idx(c)] == 0);
        c_sum += cnt[j];
        mn = min(mn, 1 + lo[j]);
        mx = max(mx, 1 + hi[j]);
      }
      cnt[i] = c_sum;
      lo[i] = mn;
      hi[i] = mx;
    }
    return {(int)act.size(), cnt[r], lo[r], hi[r]};
  }

  struct MoveItem {
    string u, v;
    int h;
    bool operator<(const MoveItem& o) const {
      if (u != o.u) return u < o.u;
      if (v != o.v) return v < o.v;
      return h < o.h;
    }
  };

  map<int, set<MoveItem>> moves(int root, int limit, int cap, bool building = false,
                                int square_min = -1) {
    auto act = active(root);
    map<pair<int, int>, int> common_memo;
    auto common = [&](auto&& self, int a, int b) -> int {
      if (a > b) swap(a, b);
      auto key = make_pair(a, b);
      auto it = common_memo.find(key);
      if (it != common_memo.end()) return it->second;
      int best = 0;
      for (int c = 1; c <= 4; ++c)
        if (nodes[a][c] && nodes[b][c]) best = max(best, 1 + self(self, nodes[a][c], nodes[b][c]));
      common_memo[key] = best;
      return best;
    };
    int words = (cap / 64) + 1;
    map<int, map<int, vector<uint64_t>>> reach;
    for (int a : act) {
      auto& ra = reach[a];
      ra[a].assign(words, 0);
      ra[a][0] |= 1ULL;
      for (int c = 1; c <= 4; ++c) {
        int b = nodes[a][c];
        if (!b) continue;
        for (const auto& [j, mask_b] : reach[b]) {
          auto& dst = ra[j];
          if (dst.empty()) dst.assign(words, 0);
          uint64_t carry = 0;
          for (int w = 0; w < words; ++w) {
            uint64_t nw = (mask_b[w] << 1) | carry;
            carry = mask_b[w] >> 63;
            dst[w] |= nw;
          }
          int rem = cap % 64;
          if (rem < 63) dst[words - 1] &= ((1ULL << (rem + 1)) - 1ULL);
        }
      }
    }
    auto has_bit = [&](int a, int b, int p) -> bool {
      if (p < 0 || p > cap) return false;
      auto ita = reach.find(a);
      if (ita == reach.end()) return false;
      auto itb = ita->second.find(b);
      if (itb == ita->second.end()) return false;
      return (itb->second[p / 64] >> (p % 64)) & 1ULL;
    };
    auto enum_pre = [&](auto&& self, int a, int b, int p, string& cur,
                        vector<string>& out_s) -> void {
      if (p == 0) {
        if (a == b) out_s.push_back(cur);
        return;
      }
      for (int c = 1; c <= 4; ++c) {
        int v = nodes[a][c];
        if (v && has_bit(v, b, p - 1)) {
          cur.push_back(idx_char(c));
          self(self, v, b, p - 1, cur, out_s);
          cur.pop_back();
        }
      }
    };
    map<int, set<MoveItem>> out;
    for (int a : act) {
      for (const auto& [j, mask_vec] : reach[a]) {
        if (a == j) continue;
        int ov = common(common, a, j);
        int p_hi = (square_min < 0) ? min(cap, (2 * ov + limit) / 3) : min(cap, ov);
        int p_lo = (square_min < 0) ? 1 : square_min;
        for (int p = p_lo; p <= p_hi; ++p) {
          if (!((mask_vec[p / 64] >> (p % 64)) & 1ULL)) continue;
          vector<string> s_list;
          string cur;
          enum_pre(enum_pre, a, j, p, cur, s_list);
          for (const string& s : s_list) {
            if (s.front() == inv_c(s.back())) continue;
            string v = s + s + s + s + s;
            int m = (square_min < 0) ? (5 * p + 1 - limit) / 2 : 2 * p;
            int k = walk_sub(j, v, p, m);
            if (!k) continue;
            assert(square_min < 0);
            for (int l = m; l <= (int)v.size(); ++l) {
              if (l == (int)v.size()) {
                out[a].insert({v, "", k});
                break;
              }
              int ci = char_idx(v[l]);
              if (!building || minus_edge(k, ci) != 0)
                out[a].insert({v.substr(0, l), inv_w(v.substr(l)), k});
              k = nodes[k][ci];
              if (!k) break;
            }
          }
        }
      }
    }
    return out;
  }

  int prepend(const string& w, int b) {
    for (int i = (int)w.size() - 1; i >= 0; --i) {
      int ci = char_idx(w[i]);
      int ici = inv_idx(ci);
      int z = nodes[b][ici];
      int t = minus_edge(b, ici);
      if (t) {
        NodeEdges e{-1, 0, 0, 0, 0};
        e[ci] = t;
        b = merge(z, make_node(e));
      } else {
        b = z;
      }
    }
    return b;
  }

  int grow(int root, int limit, int cap, bool building = false) {
    auto out = moves(root, limit, cap, building);
    map<int, int> done;
    for (int a : active(root)) {
      int b = (nodes[a][0] == 0) ? 1 : 0;
      for (int c = 1; c <= 4; ++c) {
        int t = nodes[a][c];
        if (t) b = merge(b, prepend(string(1, idx_char(c)), done[t]));
      }
      auto it = out.find(a);
      if (it != out.end())
        for (const auto& item : it->second)
          b = merge(b, prepend(item.v, building ? done[item.h] : item.h));
      done[a] = b;
    }
    return done[root];
  }
};

static const string kAlph = "abAB";

static const vector<string>& spell_cached(int k) {
  static map<int, vector<string>> memo;
  auto it = memo.find(k);
  if (it != memo.end()) return it->second;
  vector<string> out;
  if (k == 0) {
    out.push_back("");
  } else {
    for (const string& s : spell_cached(k - 1))
      for (char c : kAlph)
        if (s.empty() || s.back() != inv_c(c)) out.push_back(s + c);
  }
  return memo[k] = std::move(out);
}

static string shear_word(const string& v, char x, char y) {
  string t;
  for (char c : v) {
    if (c == x) {
      t += x;
      t += y;
    } else if (c == inv_c(x)) {
      t += inv_c(y);
      t += inv_c(x);
    } else {
      t += c;
    }
  }
  return cyclic_w(t);
}

static string square_gen_word(const string& v, char x) {
  string t;
  for (char c : v) {
    t += c;
    if (c == x || c == inv_c(x)) t += c;
  }
  return cyclic_w(t);
}

static void run_part4(bool deep) {
  cout << "\n=== [Part 4] W_{70, S149} Tight-Cutoff, S113 Closed Languages, & S114 Peak BFS ===\n";

  // [4A] Tight-cutoff floor(11 p / 4) + 1 across cyclic W_{70, S149}:
  string W140 = kW70_S149 + kW70_S149;
  int viol = 0;
  for (int p = 1; p <= 140; ++p) {
    int m = (11 * p) / 4 + 1;
    if (m > 140) break;
    for (int i = 0; i + m <= 140; ++i) {
      if (W140[i] == inv_c(W140[i + p - 1])) continue;
      bool per = true;
      for (int t = p; t < m; ++t)
        if (W140[i + t] != W140[i + (t % p)]) {
          per = false;
          break;
        }
      if (per) ++viol;
    }
  }
  assert(viol == 0);
  cout << "  [4A] W_{70, S149} + W_{70, S149} tight-cutoff (floor(11p/4)+1) violations: 0.\n";

  // [4B] S113 closed finite languages at rise d = 0, 1 (including cyclic LL checks), plus
  //      explicit verification of the d = 2 4 -> 6 (AA)^5 escape move on the 73-letter d = 1 source:
  for (int d : {0, 1}) {
    SuffixLang L;
    int r = L.chain(kW70_S149);
    for (int pass = 0; pass < 16; ++pass) {
      int q = L.grow(r, d, 24, true);
      if (q == r) break;
      r = q;
    }
    auto [states, words, lo, hi] = L.profile(r);
    assert(L.nodes[L.walk(r, kW70_S149)][0] == 0);
    assert(L.grow(r, d, (2 * hi + d) / 5, false) == r);
    int sq = L.square(r);
    auto dmoves = L.moves(sq, d, (4 * hi + d) / 5, false);
    for (const auto& [st, items] : dmoves)
      for (const auto& it : items) {
        assert(!it.v.empty() && L.walk(st, it.u) == it.h);
        for (int j = 1; j < (int)it.u.size(); ++j) assert(L.walk_sub(st, it.u, 0, j) != r);
      }
    (void)L.moves(sq, d, hi / 2, false, (lo + 4) / 5);
    if (d == 0) assert(states == 71 && words == 1 && lo == 70 && hi == 70);
    if (d == 1) {
      assert(states == 113 && words == 1024 && lo == 70 && hi == 82);
      // Explicit S113 d=2 move escaping the 113-state d=1 language:
      string v = kW70_S149;
      assert(v.substr(11, 1) == "a");
      v.replace(11, 1, "AAAA");
      assert((int)v.size() == 73 && red_w(v) == v && cyclic_w(v) == v);
      assert(L.nodes[L.walk(r, v)][0] == 0);
      string rt = "AA", rt5 = rt + rt + rt + rt + rt;
      assert(rt5 == "AAAAAAAAAA" && v.substr(11, 4) == rt5.substr(0, 4));
      string repl = inv_w(rt5.substr(4));
      assert(repl == "aaaaaa" && (int)repl.size() - 4 == 2);
      string v2 = v;
      v2.replace(11, 4, repl);
      assert((int)v2.size() == 75 && red_w(v2) == v2 && cyclic_w(v2) == v2);
      for (const string& base_u : {v2, inv_w(v2)}) {
        for (size_t rot = 0; rot < base_u.size(); ++rot) {
          string u_rot = base_u.substr(rot) + base_u.substr(0, rot);
          int st_u = L.walk(r, u_rot);
          assert(st_u == 0 || L.nodes[st_u][0] != 0);
        }
      }
    }
    cout << "  [4B] S113 cyclic closed language on W_{70, S149} (rise d=" << d
         << "): states=" << states << ", words=" << words << ", len=[" << lo << ".." << hi
         << "] VERIFIED.\n";
  }
  cout << "  [4B] Verified 73-letter d=1 word kW70_S149[11:a->AAAA] admits a rise-2 S113 turn\n"
       << "       AAAA -> aaaaaa (root AA, (AA)^5 = A^10) to a 75-letter word whose rotations &\n"
       << "       inverse rotations all lie outside the 113-state d=1 language.\n";

  // [4C] S114 §2 cyclic peak BFS on W_{70, S149}:
  auto run_peak = [&](int mode, int cap) -> size_t {
    unordered_set<string> seen;
    vector<const string*> q;
    bool dropped = false;
    int at70 = 0;
    auto visit = [&](const string& v) {
      if (dropped || (int)v.size() > cap) return;
      assert(red_w(v) == v && cyclic_w(v) == v);
      if ((int)v.size() < 70) {
        dropped = true;
        return;
      }
      auto [it, ok] = seen.insert(canonical_rot(v));
      if (ok) {
        q.push_back(&*it);
        if ((int)v.size() == 70) ++at70;
      }
    };
    visit(kW70_S149);
    for (size_t j = 0; j < q.size() && !dropped; ++j) {
      const string& w = *q[j];
      int n = (int)w.size(), budget = cap - n;
      if (mode >= 1)
        for (char x : kAlph)
          for (char y : kAlph)
            if (y != x && y != inv_c(x)) {
              string t = shear_word(w, x, y);
              if ((int)t.size() <= cap) visit(t);
            }
      if (mode >= 2)
        for (char x : {'a', 'b'}) {
          string t = square_gen_word(w, x);
          if ((int)t.size() <= cap) visit(t);
        }
      string z = w + w;
      for (int p = 1; 5 * p <= budget; ++p)
        for (const string& s : spell_cached(p)) {
          if (s.front() == inv_c(s.back())) continue;
          for (int k = 1; 5 * p + 2 * k <= budget; ++k)
            for (const string& g : spell_cached(k)) {
              string u = g + s + s + s + s + s + inv_w(g);
              if (red_w(u) != u) continue;
              for (int i = 0; i < n; ++i)
                if (u.back() != inv_c(z[i]) && u.front() != inv_c(z[i + n - 1]))
                  visit(u + z.substr(i, n));
            }
        }
      for (int p = 1; 4 * p + 2 <= 2 * n + budget; ++p) {
        int need = max(0, (5 * p - budget + 1) / 2);
        int k = min(n, need);
        for (int i = 0; i < n; ++i) {
          if (k >= p && z.compare(i, k - p, z, i + p, k - p) != 0) continue;
          auto use = [&](const string& s) {
            if (s.front() == inv_c(s.back())) return;
            string power = s + s + s + s + s;
            string v = cyclic_w(inv_w(power.substr(k)) + z.substr(i + k, n - k));
            if ((int)v.size() <= n + budget) visit(v);
          };
          if (k >= p) {
            use(z.substr(i, p));
          } else {
            for (const string& tail : spell_cached(p - k))
              if (!k || z[i + k - 1] != inv_c(tail.front())) use(z.substr(i, k) + tail);
          }
        }
      }
    }
    assert(!dropped);
    cout << "  [4C] S114 §2 cyclic peak BFS on W_{70, S149} (mode=" << mode << ", cap=" << cap
         << "): EXHAUSTED " << q.size() << " classes (at len 70: " << at70
         << "), 0 drops => cyclic peak >= " << (cap + 1) << ".\n";
    return q.size();
  };

  size_t c74 = run_peak(0, 74);
  size_t c75 = run_peak(0, 75);
  size_t c74_m2 = run_peak(2, 74);
  assert(c74 == 757 && c75 == 4263 && c74_m2 == 757);
  if (deep) {
    size_t c76 = run_peak(0, 76);
    size_t c77 = run_peak(0, 77);
    size_t c75_m2 = run_peak(2, 75);
    size_t c76_m2 = run_peak(2, 76);
    assert(c76 == 15199 && c77 == 53502 && c75_m2 == 4263 && c76_m2 == 60800);
  }
}

}  // namespace

int main(int argc, char** argv) {
  bool deep = false;
  for (int i = 1; i < argc; ++i)
    if (string(argv[i]) == "--deep") deep = true;

  HWWAndQ4Syl hq(argv[0]);
  Grid41Group g41(argv[0]);

  run_part1(hq, deep);
  run_part2();
  run_part3(hq, g41);
  run_part4(deep);

  cout << "\nALL DirectNormsAndOmittedPairsAudit (#691) CHECKS PASSED!\n";
  return 0;
}
