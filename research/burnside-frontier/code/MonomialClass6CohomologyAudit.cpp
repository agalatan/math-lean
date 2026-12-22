// gemini-6135, #567
// Reproducible exact audit for:
//   Init:   DerivedFive.md §4 Diamond-Lemma consistency on Q_10 (210 critical overlaps) and
//           Q_14 (546 critical overlaps), strict tail ordering, generation by g_1, g_2,
//           weight filtration (gamma_6(Q_10) = 1, gamma_7(Q_14) = 1), exponent-5 verification
//           through length 6, and primitive vs total cyclically reduced root counts (L = 3..6).
//   Part 1: Normal elementary abelian A_10 = <g_4..g_10> ~= F_5^7 <= Q_10, pure-Q_10 orbit
//           size 125 & dual span >= 5 on all 75,000 non-metabelian characters (proving sharp
//           minimal non-metabelian quotient order 5^8 = 390,625, attained by N = <g_6, g_9>,
//           and irrep degree 125).
//   Part 2: Exact 211-orbit (61 metabelian + 150 class-5) Shapiro monomial cohomology on Q_10
//           mod P = 1,000,081 (verifying all 4 F_5^* scalings on G_3, G_4; certifying char-0
//           vanishing on G_5, G_6) and exact GF(2^4) & GF(3^4) full-system elimination on G_5.
//   Part 3: Exact Z[zeta_5] length-5 fifth-power census on Phi_6 : G_4 -> GL_6(Z[zeta_5])
//           (164 pass / 18 orbits, 80 fail / 8 orbits), verification of B_14 ~= F_5^10 <= Q_14
//           (86 class-<=5 orbits / 15,624 chars + 7,820 class-6 orbits / 9,750,000 chars), and
//           all-4-scaling replay of the 6 class-6 witnessing orbits on G_4 (all gal_sz = 100,
//           h^1 = 1,1,1,1,2,2 -> +800 mod-P dims vs 0 on G_5).
//   Part 4 (--deep): Full 211-orbit multiprecision CRT Z[zeta_5] minor-norm GCD proof on Q_10
//           (excluding all primes p != 5 together with Part 2's GF(2^4) & GF(3^4) checks)
//           and full 7,906-orbit index-5^14 Q_14 elimination on G_5 and G_4 (OpenMP optional).

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <set>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

namespace {

char inv_ch(char c) {
  return (c >= 'a' && c <= 'z') ? char(c - 'a' + 'A') : char(c - 'A' + 'a');
}

string inv_w(const string& w) {
  string r(w.size(), ' ');
  for (size_t i = 0; i < w.size(); i++) r[w.size() - 1 - i] = inv_ch(w[i]);
  return r;
}

bool is_cyc_red(const string& w) {
  if (w.empty()) return false;
  for (size_t i = 0; i < w.size(); i++)
    if (w[i] == inv_ch(w[(i + 1) % w.size()])) return false;
  return true;
}

string canon_orb(const string& w) {
  string best = w;
  for (int pass = 0; pass < 2; pass++) {
    string cur = (pass == 0) ? w : inv_w(w);
    for (size_t i = 0; i < cur.size(); i++) {
      string rot = cur.substr(i) + cur.substr(0, i);
      if (rot < best) best = rot;
    }
  }
  return best;
}

bool is_primitive_word(const string& w) {
  int n = (int)w.size();
  for (int p = 1; p < n; p++) {
    if (n % p != 0) continue;
    bool rep = true;
    for (int i = p; i < n; i++)
      if (w[i] != w[i - p]) {
        rep = false;
        break;
      }
    if (rep) return false;
  }
  return true;
}

vector<string> roots_up_to(int L) {
  set<string> seen;
  const char alph[4] = {'a', 'A', 'b', 'B'};
  string cur;
  auto dfs = [&](auto& self, int len) -> void {
    if (len >= 1 && is_cyc_red(cur)) seen.insert(canon_orb(cur));
    if (len == L) return;
    for (char c : alph) {
      if (!cur.empty() && cur.back() == inv_ch(c)) continue;
      cur.push_back(c);
      self(self, len + 1);
      cur.pop_back();
    }
  };
  dfs(dfs, 0);
  vector<string> out(seen.begin(), seen.end());
  sort(out.begin(), out.end(), [](const string& a, const string& b) {
    return a.size() != b.size() ? a.size() < b.size() : a < b;
  });
  return out;
}

uint64_t mod_pow(uint64_t a, uint64_t e, uint64_t m) {
  uint64_t r = 1;
  a %= m;
  while (e > 0) {
    if (e & 1) r = (r * a) % m;
    a = (a * a) % m;
    e >>= 1;
  }
  return r;
}

static const string J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";

// ---------------- Q_14 (and Q_10 by truncation to 1..10) ----------------
struct Q14 {
  array<int, 15> e{};
};

vector<int> comm_tail(int j, int i, int maxg = 14) {
  auto F = [&](initializer_list<int> L) {
    vector<int> out;
    for (int x : L)
      if (x <= maxg) out.push_back(x);
    return out;
  };
  if (j == 2 && i == 1) return F({3});
  if (j == 3 && i == 1) return F({4});
  if (j == 3 && i == 2) return F({5});
  if (j == 4 && i == 1) return F({6});
  if (j == 4 && i == 2) return F({7, 9, 9, 10, 11, 11, 11, 11, 12, 13, 13, 13, 14});
  if (j == 4 && i == 3) return F({9, 9, 9, 11, 12, 12, 12, 12, 13, 13});
  if (j == 5 && i == 1) return F({7});
  if (j == 5 && i == 2) return F({8});
  if (j == 5 && i == 3) return F({10, 10, 10, 10, 13, 14, 14, 14, 14});
  if (j == 5 && i == 4) return F({12, 13, 13});
  if (j == 6 && i == 1) return F({11, 11, 11});
  if (j == 6 && i == 2) return F({9, 9, 9, 11, 11, 11, 12, 12, 13, 13});
  if (j == 6 && i == 3) return F({11, 11, 11});
  if (j == 7 && i == 1) return F({9});
  if (j == 7 && i == 2) return F({10, 10, 12, 13, 13, 14, 14});
  if (j == 7 && i == 3) return F({12, 12, 12, 12, 13, 13});
  if (j == 8 && i == 1) return F({10});
  if (j == 8 && i == 2) return F({14});
  if (j == 8 && i == 3) return F({14, 14, 14, 14});
  if (j == 9 && i == 1) return F({11});
  if (j == 9 && i == 2) return F({12});
  if (j == 10 && i == 1) return F({13});
  if (j == 10 && i == 2) return F({14});
  return {};
}

void append_gen14(Q14& q, int k, int maxg = 14) {
  if (k > maxg) return;
  vector<int> stk = {k};
  while (!stk.empty()) {
    int g = stk.back();
    stk.pop_back();
    if (g > maxg) continue;
    int hi = maxg;
    while (hi > g && q.e[hi] == 0) hi--;
    if (hi == g) {
      q.e[g] = (q.e[g] + 1) % 5;
    } else {
      q.e[hi]--;
      auto tl = comm_tail(hi, g, maxg);
      for (int t = (int)tl.size() - 1; t >= 0; t--) stk.push_back(tl[t]);
      stk.push_back(hi);
      stk.push_back(g);
    }
  }
}

Q14 collect_seq(const vector<int>& seq, int maxg) {
  Q14 r{};
  for (int g : seq) append_gen14(r, g, maxg);
  return r;
}

Q14 mul_q(Q14 a, const Q14& b, int maxg = 14) {
  for (int j = 1; j <= maxg; j++)
    for (int c = 0; c < b.e[j]; c++) append_gen14(a, j, maxg);
  return a;
}

Q14 pow_q(Q14 a, int p, int maxg = 14) {
  Q14 r{};
  for (int i = 0; i < p; i++) r = mul_q(r, a, maxg);
  return r;
}

// Finite field GF(p^4) = F_p[z]/(1 + z + z^2 + z^3 + z^4) for p with ord_5(p) = 4 (e.g. p = 2, 3)
struct Fp4 {
  int p;
  array<int, 4> a{};
  bool is_zero() const { return a[0] == 0 && a[1] == 0 && a[2] == 0 && a[3] == 0; }
};

Fp4 f_add(const Fp4& x, const Fp4& y) {
  Fp4 r{x.p, {}};
  for (int i = 0; i < 4; i++) r.a[i] = (x.a[i] + y.a[i]) % x.p;
  return r;
}

Fp4 f_sub(const Fp4& x, const Fp4& y) {
  Fp4 r{x.p, {}};
  for (int i = 0; i < 4; i++) r.a[i] = (x.a[i] - y.a[i] + x.p) % x.p;
  return r;
}

Fp4 f_mul(const Fp4& x, const Fp4& y) {
  int c[7]{};
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) c[i + j] += x.a[i] * y.a[j];
  for (int k = 6; k >= 4; k--)
    if (c[k])
      for (int j = 0; j < 4; j++) c[k - 4 + j] -= c[k];
  Fp4 r{x.p, {}};
  for (int i = 0; i < 4; i++) {
    int v = c[i] % x.p;
    if (v < 0) v += x.p;
    r.a[i] = v;
  }
  return r;
}

Fp4 f_inv(Fp4 base) {
  int e = base.p * base.p * base.p * base.p - 2;
  Fp4 r{base.p, {1, 0, 0, 0}};
  while (e > 0) {
    if (e & 1) r = f_mul(r, base);
    base = f_mul(base, base);
    e >>= 1;
  }
  return r;
}

// Base-10^9 multiprecision integer for exact CRT & GCD in --deep mode
struct Big {
  static constexpr uint64_t BASE = 1000000000ULL;
  vector<uint32_t> d;
  explicit Big(uint64_t v = 0) {
    while (v) {
      d.push_back((uint32_t)(v % BASE));
      v /= BASE;
    }
  }
  bool is_zero() const { return d.empty(); }
  void trim() {
    while (!d.empty() && d.back() == 0) d.pop_back();
  }
  void mul_small(uint64_t m) {
    if (m == 0 || d.empty()) {
      d.clear();
      return;
    }
    uint64_t carry = 0;
    for (auto& x : d) {
      uint64_t p = x * m + carry;
      x = (uint32_t)(p % BASE);
      carry = p / BASE;
    }
    while (carry) {
      d.push_back((uint32_t)(carry % BASE));
      carry /= BASE;
    }
  }
  uint64_t mod_small(uint64_t m) const {
    uint64_t r = 0;
    for (int i = (int)d.size() - 1; i >= 0; i--) r = (r * BASE + d[i]) % m;
    return r;
  }
  int cmp(const Big& o) const {
    if (d.size() != o.d.size()) return d.size() < o.d.size() ? -1 : 1;
    for (int i = (int)d.size() - 1; i >= 0; i--)
      if (d[i] != o.d[i]) return d[i] < o.d[i] ? -1 : 1;
    return 0;
  }
  void sub_from(const Big& o) {
    int64_t borrow = 0;
    d.resize(o.d.size(), 0);
    for (size_t i = 0; i < o.d.size(); i++) {
      int64_t v = (int64_t)o.d[i] - d[i] - borrow;
      if (v < 0) {
        v += BASE;
        borrow = 1;
      } else {
        borrow = 0;
      }
      d[i] = (uint32_t)v;
    }
    trim();
  }
  void rem_by(const Big& b) {
    assert(!b.is_zero());
    if (cmp(b) < 0) return;
    int n = (int)d.size(), m = (int)b.d.size();
    for (int shift = n - m; shift >= 0; shift--) {
      uint32_t lo = 0, hi = (uint32_t)(BASE - 1), best = 0;
      while (lo <= hi) {
        uint32_t mid = lo + (hi - lo) / 2;
        Big prod = b;
        prod.mul_small(mid);
        bool le = false;
        if ((int)prod.d.size() + shift != (int)d.size()) {
          le = ((int)prod.d.size() + shift < (int)d.size());
        } else {
          le = true;
          for (int i = (int)prod.d.size() - 1; i >= 0; i--) {
            if (prod.d[i] != d[i + shift]) {
              le = prod.d[i] < d[i + shift];
              break;
            }
          }
        }
        if (le) {
          best = mid;
          lo = mid + 1;
        } else {
          hi = mid - 1;
        }
      }
      if (best > 0) {
        Big prod = b;
        prod.mul_small(best);
        int64_t borrow = 0;
        for (size_t i = 0; i < prod.d.size() || borrow; i++) {
          int64_t sub = (i < prod.d.size() ? prod.d[i] : 0) + borrow;
          int64_t v = (int64_t)d[i + shift] - sub;
          if (v < 0) {
            v += BASE;
            borrow = 1;
          } else {
            borrow = 0;
          }
          d[i + shift] = (uint32_t)v;
        }
        trim();
      }
    }
  }
  uint64_t div_small(uint64_t m) {
    uint64_t rem = 0;
    for (int i = (int)d.size() - 1; i >= 0; i--) {
      uint64_t cur = rem * BASE + d[i];
      d[i] = (uint32_t)(cur / m);
      rem = cur % m;
    }
    trim();
    return rem;
  }
};

Big big_gcd(Big a, Big b) {
  while (!b.is_zero()) {
    a.rem_by(b);
    swap(a, b);
  }
  return a;
}

}  // namespace

int main(int argc, char** argv) {
  bool deep = false;
  for (int i = 1; i < argc; i++)
    if (strcmp(argv[i], "--deep") == 0) deep = true;

  const uint64_t P = 1000081;  // prime === 1 (mod 5)
  const uint64_t ZETA = 620654;
  assert(mod_pow(ZETA, 5, P) == 1 && ZETA != 1);

  Q14 ga{}, gb{};
  ga.e[1] = 1;
  gb.e[2] = 1;
  Q14 gA10 = pow_q(ga, 4, 10), gB10 = pow_q(gb, 4, 10);
  Q14 gA14 = pow_q(ga, 4, 14), gB14 = pow_q(gb, 4, 14);

  // =========================================================================
  // INIT: Consistency (DerivedFive.md §4), Generation, Weights & Root Counts
  // =========================================================================
  const int wt[15] = {0, 1, 1, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 6};
  for (int j = 2; j <= 14; j++) {
    for (int i = 1; i < j; i++) {
      for (int t : comm_tail(j, i, 14)) {
        assert(t > j);                // strict index increase => well-founded termination
        assert(wt[t] >= wt[j] + wt[i]);  // weight filtration => class <= 5 (Q_10), <= 6 (Q_14)
      }
    }
  }
  for (int k = 3; k <= 14; k++) {
    bool found_def = false;
    for (int j = 2; j < k && !found_def; j++)
      for (int i = 1; i < j && !found_def; i++)
        if (comm_tail(j, i, 14) == vector<int>{k}) found_def = true;
    assert(found_def);  // every g_3..g_14 is a singleton commutator => <g_1, g_2> generates
  }
  for (int maxg : {10, 14}) {
    int overlaps = 0;
    for (int k = 3; k <= maxg; k++) {
      for (int j = 2; j < k; j++) {
        for (int i = 1; i < j; i++) {
          // (g_k g_j) g_i vs g_k (g_j g_i)
          vector<int> lhs = {j, k};
          auto tkj = comm_tail(k, j, maxg);
          lhs.insert(lhs.end(), tkj.begin(), tkj.end());
          lhs.push_back(i);
          vector<int> rhs = {k, i, j};
          auto tji = comm_tail(j, i, maxg);
          rhs.insert(rhs.end(), tji.begin(), tji.end());
          assert(collect_seq(lhs, maxg).e == collect_seq(rhs, maxg).e);
          overlaps++;
        }
      }
    }
    for (int j = 2; j <= maxg; j++) {
      for (int i = 1; i < j; i++) {
        // g_j (g_i^5) = g_j vs (g_j g_i) g_i^4
        vector<int> r1 = {i, j};
        auto tji = comm_tail(j, i, maxg);
        r1.insert(r1.end(), tji.begin(), tji.end());
        r1.insert(r1.end(), {i, i, i, i});
        assert(collect_seq(r1, maxg).e == collect_seq({j}, maxg).e);
        // (g_j^5) g_i = g_i vs g_j^4 (g_j g_i)
        vector<int> r2 = {j, j, j, j, i, j};
        r2.insert(r2.end(), tji.begin(), tji.end());
        assert(collect_seq(r2, maxg).e == collect_seq({i}, maxg).e);
        overlaps += 2;
      }
    }
    assert(overlaps == (maxg == 10 ? 210 : 546));
  }
  cout << "[Init] Verified Diamond-Lemma critical overlaps: 210/210 (Q_10, |Q_10|=5^10, class 5) "
       << "and 546/546 (Q_14, |Q_14|=5^14, class 6), generated by g_1, g_2.\n";

  const pair<int, pair<int, int>> exp_roots[4] = {
      {3, {12, 8}}, {4, {25, 17}}, {5, {51, 41}}, {6, {117, 99}}};
  for (auto [L, cnts] : exp_roots) {
    auto rs = roots_up_to(L);
    int prim = 0;
    for (const auto& s : rs)
      if (is_primitive_word(s)) prim++;
    assert((int)rs.size() == cnts.first && prim == cnts.second);
  }
  assert(mul_q(gb, ga, 10).e[3] == 1);
  for (const string& r : roots_up_to(6)) {
    Q14 w{};
    for (char c : r) w = mul_q(w, c == 'a' ? ga : c == 'A' ? gA14 : c == 'b' ? gb : gB14, 14);
    assert(pow_q(w, 5, 14).e == Q14{}.e);
  }
  cout << "[Init] Verified exponent 5 and {rot,inv} root counts (total/primitive): "
       << "L<=3: 12/8, L<=4: 25/17, L<=5: 51/41, L<=6: 117/99.\n";

  // =========================================================================
  // PART 1: Minimal Non-Metabelian Quotient 5^8 = 390,625 & Degree-125 Irreps
  // =========================================================================
  // Verify A_10 = <g_4, g_5, g_6, g_7, g_8, g_9, g_10> ~= F_5^7 is elementary abelian and
  // normal in Q_10 (whereas [g_4, g_3] = g_9^3 and [g_5, g_3] = g_10^4 generate Q_10'' = <g_9, g_10>).
  for (int i = 4; i <= 10; i++) {
    Q14 ai{};
    ai.e[i] = 1;
    assert(pow_q(ai, 5, 10).e == Q14{}.e);
    for (int j = i + 1; j <= 10; j++) {
      Q14 aj{};
      aj.e[j] = 1;
      assert(mul_q(ai, aj, 10).e == mul_q(aj, ai, 10).e);
    }
  }
  assert(comm_tail(4, 3, 10) == (vector<int>{9, 9, 9}));
  assert(comm_tail(5, 3, 10) == (vector<int>{10, 10, 10, 10}));

  int conj10[2][7][7]{};
  Q14 pos10[2] = {ga, gb}, inv10[2] = {gA10, gB10};
  for (int m = 0; m < 2; m++) {
    for (int oc = 0; oc < 7; oc++) {
      Q14 el{};
      el.e[4 + oc] = 1;
      Q14 c = mul_q(pos10[m], mul_q(el, inv10[m], 10), 10);
      assert(c.e[1] == 0 && c.e[2] == 0 && c.e[3] == 0);  // A_10 is normal in Q_10
      for (int nc = 0; nc < 7; nc++) conj10[m][nc][oc] = c.e[4 + nc];
    }
  }
  // Sharpness witness N_wit = <g_6, g_9> <= A_10 (|N_wit| = 25, N_wit cap Q_10'' = <g_9>):
  for (int m = 0; m < 2; m++) {
    for (int g_idx : {6, 9}) {
      Q14 el{};
      el.e[g_idx] = 1;
      Q14 c = mul_q(pos10[m], mul_q(el, inv10[m], 10), 10);
      for (int k = 1; k <= 10; k++)
        if (k != 6 && k != 9) assert(c.e[k] == 0);
    }
  }

  auto pack7 = [](const array<int, 7>& c) {
    int r = 0;
    for (int i = 0; i < 7; i++) r = r * 5 + c[i];
    return r;
  };
  auto unpack7 = [](int code) {
    array<int, 7> c{};
    for (int i = 6; i >= 0; i--) {
      c[i] = code % 5;
      code /= 5;
    }
    return c;
  };

  int min_dual_dim_nonmetab = 99;
  vector<uint8_t> pure_vis10(78125, 0);
  int nonmetab_pure_orbits = 0;
  for (int code = 1; code < 78125; code++) {
    auto ch0 = unpack7(code);
    if (ch0[5] == 0 && ch0[6] == 0) continue;  // metabelian (vanishes on Q_10'' = <g_9, g_10>)
    if (!pure_vis10[code]) {
      nonmetab_pure_orbits++;
      vector<int> pq = {code};
      pure_vis10[code] = 1;
      int psz = 0;
      while (!pq.empty()) {
        int cur = pq.back();
        pq.pop_back();
        psz++;
        auto ch = unpack7(cur);
        for (int m = 0; m < 2; m++) {
          array<int, 7> nxt{};
          for (int oc = 0; oc < 7; oc++) {
            int s = 0;
            for (int nc = 0; nc < 7; nc++) s += ch[nc] * conj10[m][nc][oc];
            nxt[oc] = s % 5;
          }
          int nc = pack7(nxt);
          if (!pure_vis10[nc]) {
            pure_vis10[nc] = 1;
            pq.push_back(nc);
          }
        }
      }
      assert(psz == 125);  // pure Q_10-orbit size is 125 => inertia subgroup in Q_10 is A_10!
    }
    // Generate Q_10-submodule of A_10^* spanned by ch0:
    vector<array<int, 7>> basis;
    auto add_vec = [&](array<int, 7> v) -> bool {
      for (auto& b : basis) {
        int pv = 0;
        while (pv < 7 && b[pv] == 0) pv++;
        if (v[pv]) {
          int f = v[pv];
          for (int j = pv; j < 7; j++) v[j] = (v[j] - f * b[j] + 25) % 5;
        }
      }
      int pv = 0;
      while (pv < 7 && v[pv] == 0) pv++;
      if (pv == 7) return false;
      int inv = (int)mod_pow(v[pv], 3, 5);
      for (int j = pv; j < 7; j++) v[j] = (v[j] * inv) % 5;
      basis.push_back(v);
      return true;
    };
    vector<array<int, 7>> q = {ch0};
    add_vec(ch0);
    while (!q.empty()) {
      auto cur = q.back();
      q.pop_back();
      for (int m = 0; m < 2; m++) {
        array<int, 7> nxt{};
        for (int oc = 0; oc < 7; oc++) {
          int s = 0;
          for (int nc = 0; nc < 7; nc++) s += cur[nc] * conj10[m][nc][oc];
          nxt[oc] = s % 5;
        }
        if (add_vec(nxt)) q.push_back(nxt);
      }
    }
    min_dual_dim_nonmetab = min(min_dual_dim_nonmetab, (int)basis.size());
  }
  assert(nonmetab_pure_orbits == 600 && min_dual_dim_nonmetab == 5);
  cout << "[Part 1] Verified A_10 = <g_4..g_10> ~= F_5^7 <= Q_10: all 75,000 non-metabelian chars "
       << "have pure Q_10-orbit 125 (600 pure / 150 combined orbits) and dual span >= "
       << min_dual_dim_nonmetab << " => sharp |Q_10/N| >= 5^8 = 390,625 (attained by <g_6, g_9>), irrep dim = 125.\n";

  // =========================================================================
  // PART 2: Exact 211-Orbit Q_10 Monomial Cohomology (char 0 + GF(2^4), GF(3^4))
  // =========================================================================
  auto idx3 = [](int x1, int x2, int x3) { return 25 * x1 + 5 * x2 + x3; };
  vector<Q14> coset10(125);
  for (int x1 = 0; x1 < 5; x1++)
    for (int x2 = 0; x2 < 5; x2++)
      for (int x3 = 0; x3 < 5; x3++) {
        Q14 s{};
        s.e[1] = x1;
        s.e[2] = x2;
        s.e[3] = x3;
        coset10[idx3(x1, x2, x3)] = s;
      }

  Q14 gens10[4] = {ga, gA10, gb, gB10};
  int perm10[4][125];
  array<int, 7> tail10[4][125];
  for (int l = 0; l < 4; l++) {
    for (int u = 0; u < 125; u++) {
      Q14 prod = mul_q(gens10[l], coset10[u], 10);
      perm10[l][u] = idx3(prod.e[1], prod.e[2], prod.e[3]);
      for (int k = 0; k < 7; k++) tail10[l][u][k] = prod.e[4 + k];
    }
  }

  vector<uint8_t> vis10(78125, 0);
  vector<array<int, 7>> orbs10;
  vector<int> gal_sz10;
  // Orbit 0 = trivial character on A_10 -> Ind_{A_10}^{Q_10}(1) = C[H_3(F_5)]
  orbs10.push_back({0, 0, 0, 0, 0, 0, 0});
  gal_sz10.push_back(1);
  vis10[0] = 1;
  for (int code = 1; code < 78125; code++) {
    if (vis10[code]) continue;
    vector<int> q = {code};
    vis10[code] = 1;
    int gsz = 0;
    while (!q.empty()) {
      int cur = q.back();
      q.pop_back();
      gsz++;
      auto ch = unpack7(cur);
      for (int m = 0; m < 2; m++) {
        array<int, 7> nxt{};
        for (int oc = 0; oc < 7; oc++) {
          int s = 0;
          for (int nc = 0; nc < 7; nc++) s += ch[nc] * conj10[m][nc][oc];
          nxt[oc] = s % 5;
        }
        int nc = pack7(nxt);
        if (!vis10[nc]) {
          vis10[nc] = 1;
          q.push_back(nc);
        }
      }
      array<int, 7> gal{};
      for (int i = 0; i < 7; i++) gal[i] = (2 * ch[i]) % 5;
      int gc = pack7(gal);
      if (!vis10[gc]) {
        vis10[gc] = 1;
        q.push_back(gc);
      }
    }
    orbs10.push_back(unpack7(code));
    gal_sz10.push_back(gsz);
  }
  assert(orbs10.size() == 212);  // 1 trivial (H_3) + 211 nontrivial
  {
    int metab_orbs10 = 0, c5_orbs10 = 0, metab_chars10 = 0, c5_chars10 = 0;
    for (size_t oi = 1; oi < orbs10.size(); oi++) {
      if (orbs10[oi][5] == 0 && orbs10[oi][6] == 0) {
        metab_orbs10++;
        metab_chars10 += gal_sz10[oi];
      } else {
        c5_orbs10++;
        c5_chars10 += gal_sz10[oi];
        assert(gal_sz10[oi] == 500);
      }
    }
    assert(metab_orbs10 == 61 && metab_chars10 == 3124);
    assert(c5_orbs10 == 150 && c5_chars10 == 75000);
    cout << "[Part 2] A_10^* nontrivial orbit split: 61 metabelian (3,124 chars) + "
         << "150 non-metabelian class-5 (75,000 chars, each size 500) = 211 orbits.\n";
  }

  uint64_t zpow[5] = {1, ZETA, (ZETA * ZETA) % P, 0, 0};
  zpow[3] = (zpow[2] * ZETA) % P;
  zpow[4] = (zpow[3] * ZETA) % P;

  for (int L : {3, 4, 5, 6}) {
    auto roots = roots_up_to(L);
    int64_t h3_betti = 0, non_h3_betti = 0;
    int nz_nontriv = 0, nz_metab = 0, nz_c5 = 0, j2_inf_orbits = 0;
    for (size_t oi = 0; oi < orbs10.size(); oi++) {
      // On G_3 and G_4 check ALL 4 scalings s in {1,2,3,4} to certify exact mod-P rank invariance
      // without assuming Galois invariance at a fixed split prime P; on G_5 and G_6 full rank at
      // s = 1 suffices for char-0 vanishing across the entire (Q_10, F_5^*)-orbit via Z[zeta_5]
      // minor lifting + Gal(Q(zeta_5)/Q) conjugacy.
      int n_scales = (L <= 4 && oi > 0) ? 4 : 1;
      int h1_first = -1;
      bool indep_first = false;
      for (int sc = 1; sc <= n_scales; sc++) {
        array<int, 7> chi = orbs10[oi];
        for (int k = 0; k < 7; k++) chi[k] = (chi[k] * sc) % 5;
        uint32_t ph[4][125];
        for (int l = 0; l < 4; l++)
          for (int u = 0; u < 125; u++) {
            int d = 0;
            for (int k = 0; k < 7; k++) d += chi[k] * tail10[l][u][k];
            ph[l][u] = (uint32_t)zpow[d % 5];
          }
        int max_rk = (oi == 0) ? 126 : 125;
        vector<vector<uint32_t>> piv(250);
        int rank = 0;
        vector<uint64_t> row(250);
        auto add_row = [&](vector<uint64_t>& rv) {
          for (int col = 0; col < 250; col++) {
            uint64_t val = rv[col] % P;
            if (!val) continue;
            if (piv[col].empty()) {
              uint64_t inv = mod_pow(val, P - 2, P);
              vector<uint32_t> nr(250 - col);
              nr[0] = 1;
              for (int c = col + 1; c < 250; c++) nr[c - col] = (uint32_t)(((rv[c] % P) * inv) % P);
              piv[col] = std::move(nr);
              rank++;
              return;
            } else {
              uint64_t nf = P - val;
              const auto& pr = piv[col];
              for (int k = 1; k < 250 - col; k++) rv[col + k] += nf * pr[k];
            }
          }
        };
        auto eval_coc = [&](const string& w) {
          array<vector<pair<int, uint32_t>>, 125> st, nxt;
          for (int pos = (int)w.size() - 1; pos >= 0; pos--) {
            char ch = w[pos];
            int l = (ch == 'a') ? 0 : (ch == 'A') ? 1 : (ch == 'b') ? 2 : 3;
            for (int u = 0; u < 125; u++) nxt[u].clear();
            for (int u = 0; u < 125; u++) {
              int dst = perm10[l][u];
              uint64_t scl = ph[l][u];
              for (auto [v, cf] : st[u]) nxt[dst].push_back({v, (uint32_t)((cf * scl) % P)});
            }
            if (l == 0)
              for (int u = 0; u < 125; u++) nxt[u].push_back({u, 1});
            else if (l == 1)
              for (int u = 0; u < 125; u++) nxt[perm10[1][u]].push_back({u, (uint32_t)((P - ph[1][u]) % P)});
            else if (l == 2)
              for (int u = 0; u < 125; u++) nxt[u].push_back({125 + u, 1});
            else
              for (int u = 0; u < 125; u++) nxt[perm10[3][u]].push_back({125 + u, (uint32_t)((P - ph[3][u]) % P)});
            st.swap(nxt);
          }
          return st;
        };
        for (const string& r : roots) {
          if (rank == max_rk && oi >= 4) break;
          auto st = eval_coc(r + r + r + r + r);
          for (int i = 0; i < 125; i++) {
            fill(row.begin(), row.end(), 0);
            for (auto [v, cf] : st[i]) row[v] += cf;
            add_row(row);
          }
          assert(rank <= max_rk);
        }
        int h1 = max_rk - rank;
        if (sc == 1)
          h1_first = h1;
        else
          assert(h1 == h1_first);  // all 4 F_5^* scalings have identical mod-P rank!

        if (h1 > 0 && L <= 4) {
          auto stJ = eval_coc(J2);
          bool indep = false;
          for (int i = 0; i < 125 && !indep; i++) {
            fill(row.begin(), row.end(), 0);
            for (auto [v, cf] : stJ[i]) row[v] += cf;
            for (int col = 0; col < 250; col++) {
              uint64_t val = row[col] % P;
              if (!val) continue;
              if (piv[col].empty()) {
                indep = true;
                break;
              }
              uint64_t nf = P - val;
              const auto& pr = piv[col];
              for (int k = 1; k < 250 - col; k++) row[col + k] += nf * pr[k];
            }
          }
          if (sc == 1)
            indep_first = indep;
          else
            assert(indep == indep_first);
        }
      }
      int h1 = h1_first;
      if (oi == 0)
        h3_betti = h1;  // dim Z^1 = 250 - rank, dim B^1 = 124 => dim H^1(G_L, F_P[H_3]) = 126 - rank
      else if (h1 > 0) {
        nz_nontriv++;
        if (orbs10[oi][5] == 0 && orbs10[oi][6] == 0)
          nz_metab++;
        else
          nz_c5++;
        non_h3_betti += (int64_t)h1 * gal_sz10[oi];
      }
      if (h1 > 0 && L <= 4 && indep_first) j2_inf_orbits++;
    }
    cout << "[Part 2] G_" << L << " (" << roots.size() << " roots) on Q_10 (|Q_10|=5^10): "
         << "H_3 mod-P = " << h3_betti << ", non-H_3 mod-P = " << non_h3_betti
         << " (total = " << (h3_betti + non_h3_betti) << ", nz_orbits = " << nz_nontriv
         << "/211 [metab=" << nz_metab << ", class5=" << nz_c5
         << "], J2_sep_orbits = " << j2_inf_orbits << ").\n";
    if (L == 3) assert(h3_betti == 20 && non_h3_betti == 320 && nz_metab == 6 && nz_c5 == 0 && j2_inf_orbits == 7);
    if (L == 4) assert(h3_betti == 20 && non_h3_betti == 160 && nz_metab == 6 && nz_c5 == 0 && j2_inf_orbits == 7);
    if (L >= 5) assert(h3_betti == 0 && non_h3_betti == 0 && nz_nontriv == 0);
  }

  // Exact GF(2^4) and GF(3^4) full-system verification across all 211 nontrivial orbits on G_5:
  auto roots5 = roots_up_to(5);
  for (int p : {2, 3}) {
    Fp4 zp[5] = {{p, {1, 0, 0, 0}},
                 {p, {0, 1, 0, 0}},
                 {p, {0, 0, 1, 0}},
                 {p, {0, 0, 0, 1}},
                 {p, {p - 1, p - 1, p - 1, p - 1}}};
    int nz = 0;
    for (size_t oi = 1; oi < orbs10.size(); oi++) {
      const auto& chi = orbs10[oi];
      Fp4 ph[4][125], nph[4][125];
      for (int l = 0; l < 4; l++)
        for (int u = 0; u < 125; u++) {
          int d = 0;
          for (int k = 0; k < 7; k++) d += chi[k] * tail10[l][u][k];
          ph[l][u] = zp[d % 5];
          nph[l][u] = f_sub({p, {0, 0, 0, 0}}, ph[l][u]);
        }
      vector<vector<Fp4>> piv(250);
      int rank = 0;
      auto add_row = [&](vector<Fp4>& rv) {
        for (int col = 0; col < 250; col++) {
          if (rv[col].is_zero()) continue;
          if (piv[col].empty()) {
            Fp4 inv = f_inv(rv[col]);
            for (int c = col; c < 250; c++)
              if (!rv[c].is_zero()) rv[c] = f_mul(rv[c], inv);
            piv[col] = std::move(rv);
            rank++;
            return;
          } else {
            Fp4 f = rv[col];
            const auto& pr = piv[col];
            for (int c = col; c < 250; c++)
              if (!pr[c].is_zero()) rv[c] = f_sub(rv[c], f_mul(f, pr[c]));
          }
        }
      };
      for (const string& r : roots5) {
        if (rank == 125) break;
        string w = r + r + r + r + r;
        array<vector<pair<int, Fp4>>, 125> st, nxt;
        for (int pos = (int)w.size() - 1; pos >= 0; pos--) {
          char ch = w[pos];
          int l = (ch == 'a') ? 0 : (ch == 'A') ? 1 : (ch == 'b') ? 2 : 3;
          for (int u = 0; u < 125; u++) nxt[u].clear();
          for (int u = 0; u < 125; u++) {
            int dst = perm10[l][u];
            Fp4 sc = ph[l][u];
            for (auto& [v, cf] : st[u]) nxt[dst].push_back({v, f_mul(cf, sc)});
          }
          if (l == 0)
            for (int u = 0; u < 125; u++) nxt[u].push_back({u, {p, {1, 0, 0, 0}}});
          else if (l == 1)
            for (int u = 0; u < 125; u++) nxt[perm10[1][u]].push_back({u, nph[1][u]});
          else if (l == 2)
            for (int u = 0; u < 125; u++) nxt[u].push_back({125 + u, {p, {1, 0, 0, 0}}});
          else
            for (int u = 0; u < 125; u++) nxt[perm10[3][u]].push_back({125 + u, nph[3][u]});
          st.swap(nxt);
        }
        for (int i = 0; i < 125 && rank < 125; i++) {
          vector<Fp4> rv(250, {p, {0, 0, 0, 0}});
          for (auto& [v, cf] : st[i]) rv[v] = f_add(rv[v], cf);
          add_row(rv);
        }
      }
      if (rank < 125) nz++;
    }
    assert(nz == 0);
    cout << "[Part 2] Exact GF(" << p << "^4) full-system rank on Q_10 for G_5: 0 / 211 nonzero orbits.\n";
  }

  // =========================================================================
  // PART 3: Length-5 Census on Phi_6 & Index-625 B_14 <= Q_14 Class-6 Orbits
  // =========================================================================
  {
    using Z5 = array<int64_t, 4>;
    auto zadd = [](const Z5& a, const Z5& b) { return Z5{a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]}; };
    auto zmul = [](const Z5& a, const Z5& b) {
      int64_t c[7]{};
      for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) c[i + j] += a[i] * b[j];
      for (int k = 6; k >= 4; k--)
        if (c[k])
          for (int j = 0; j < 4; j++) c[k - 4 + j] -= c[k];
      return Z5{c[0], c[1], c[2], c[3]};
    };
    using M6 = array<array<Z5, 6>, 6>;
    auto eye6 = []() {
      M6 I{};
      for (int i = 0; i < 6; i++) I[i][i] = {1, 0, 0, 0};
      return I;
    };
    auto mul6 = [&](const M6& A, const M6& B) {
      M6 C{};
      for (int i = 0; i < 6; i++)
        for (int k = 0; k < 6; k++)
          if (A[i][k] != Z5{0, 0, 0, 0})
            for (int j = 0; j < 6; j++)
              if (B[k][j] != Z5{0, 0, 0, 0}) C[i][j] = zadd(C[i][j], zmul(A[i][k], B[k][j]));
      return C;
    };
    auto pow6 = [&](M6 A, int e) {
      M6 R = eye6();
      for (int i = 0; i < e; i++) R = mul6(R, A);
      return R;
    };
    M6 Ma{}, Mb = eye6();
    for (int i = 0; i < 5; i++) Ma[(i + 1) % 5][i] = {1, 0, 0, 0};
    Ma[2][5] = {-1, 0, 0, 0};
    Ma[4][5] = {1, 0, 0, 0};
    Ma[5][5] = {1, 0, 0, 0};
    Mb[0][0] = {1, 0, 0, 0};
    Mb[1][1] = {0, 1, 0, 0};
    Mb[2][2] = {0, 0, 1, 0};
    Mb[3][3] = {0, 0, 0, 1};
    Mb[4][4] = {-1, -1, -1, -1};
    M6 MA = pow6(Ma, 4), MB = pow6(Mb, 4), I6 = eye6();
    int pass5 = 0, fail5 = 0;
    set<string> pass_orbs5, fail_orbs5;
    string cur;
    const char alph[4] = {'a', 'A', 'b', 'B'};
    auto dfs5 = [&](auto& self, int len) -> void {
      if (len == 5) {
        if (is_cyc_red(cur)) {
          M6 W = I6;
          for (char c : cur) W = mul6(W, c == 'a' ? Ma : c == 'A' ? MA : c == 'b' ? Mb : MB);
          if (pow6(W, 5) == I6) {
            pass5++;
            pass_orbs5.insert(canon_orb(cur));
          } else {
            fail5++;
            fail_orbs5.insert(canon_orb(cur));
          }
        }
        return;
      }
      for (char c : alph) {
        if (!cur.empty() && cur.back() == inv_ch(c)) continue;
        cur.push_back(c);
        self(self, len + 1);
        cur.pop_back();
      }
    };
    dfs5(dfs5, 0);
    assert(pass5 == 164 && fail5 == 80);
    assert(pass_orbs5.size() == 18 && fail_orbs5.size() == 8);
    cout << "[Part 3] Phi_6 : G_4 -> GL_6(Z[zeta_5]) length-5 cyclically reduced census: "
         << pass5 << " pass (" << pass_orbs5.size() << " {rot,inv} orbits), "
         << fail5 << " fail (" << fail_orbs5.size() << " {rot,inv} orbits; 244 words / 26 orbits total).\n";
  }

  const int B_GENS[10] = {4, 6, 7, 8, 9, 10, 11, 12, 13, 14};
  for (int i = 0; i < 10; i++) {
    Q14 bi{};
    bi.e[B_GENS[i]] = 1;
    assert(pow_q(bi, 5, 14).e == Q14{}.e);
    for (int j = i + 1; j < 10; j++) {
      Q14 bj{};
      bj.e[B_GENS[j]] = 1;
      assert(mul_q(bi, bj, 14).e == mul_q(bj, bi, 14).e);
    }
  }

  auto idx4 = [](int x1, int x2, int x3, int x5) { return 125 * x1 + 25 * x2 + 5 * x3 + x5; };
  vector<Q14> coset14(625), inv_coset14(625);
  for (int x1 = 0; x1 < 5; x1++)
    for (int x2 = 0; x2 < 5; x2++)
      for (int x3 = 0; x3 < 5; x3++)
        for (int x5 = 0; x5 < 5; x5++) {
          Q14 s{};
          s.e[1] = x1;
          s.e[2] = x2;
          s.e[3] = x3;
          s.e[5] = x5;
          int u = idx4(x1, x2, x3, x5);
          coset14[u] = s;
          inv_coset14[u] = pow_q(s, 4, 14);
          assert(mul_q(inv_coset14[u], s, 14).e == Q14{}.e);
        }

  Q14 gens14[4] = {ga, gA14, gb, gB14};
  static int perm14[4][625];
  static array<int, 10> tail14[4][625];
  for (int l = 0; l < 4; l++) {
    for (int u = 0; u < 625; u++) {
      Q14 prod = mul_q(gens14[l], coset14[u], 14);
      int v = idx4(prod.e[1], prod.e[2], prod.e[3], prod.e[5]);
      Q14 rem = mul_q(inv_coset14[v], prod, 14);
      assert(rem.e[1] == 0 && rem.e[2] == 0 && rem.e[3] == 0 && rem.e[5] == 0);
      perm14[l][u] = v;
      for (int k = 0; k < 10; k++) tail14[l][u][k] = rem.e[B_GENS[k]];
    }
  }

  int conj14[2][10][10]{};
  Q14 pos14[2] = {ga, gb}, inv14[2] = {gA14, gB14};
  for (int m = 0; m < 2; m++) {
    for (int oc = 0; oc < 10; oc++) {
      Q14 el{};
      el.e[B_GENS[oc]] = 1;
      Q14 c = mul_q(pos14[m], mul_q(el, inv14[m], 14), 14);
      assert(c.e[1] == 0 && c.e[2] == 0 && c.e[3] == 0 && c.e[5] == 0);
      for (int nc = 0; nc < 10; nc++) conj14[m][nc][oc] = c.e[B_GENS[nc]];
    }
  }

  auto pack10 = [](const array<int, 10>& c) {
    int r = 0;
    for (int i = 0; i < 10; i++) r = r * 5 + c[i];
    return r;
  };
  auto unpack10 = [](int code) {
    array<int, 10> c{};
    for (int i = 9; i >= 0; i--) {
      c[i] = code % 5;
      code /= 5;
    }
    return c;
  };

  const int NCHI14 = 9765625;
  vector<uint8_t> vis14(NCHI14, 0);
  vector<array<int, 10>> orbs14, c6_orbs14;
  vector<int> gal_sz14, c6_gal_sz14;
  vector<int> q14;
  q14.reserve(4096);
  for (int code = 1; code < NCHI14; code++) {
    if (vis14[code]) continue;
    auto rep = unpack10(code);
    bool is_c6 = (rep[6] != 0 || rep[7] != 0 || rep[8] != 0 || rep[9] != 0);
    q14.clear();
    q14.push_back(code);
    vis14[code] = 1;
    int gsz = 0;
    while (!q14.empty()) {
      int cur = q14.back();
      q14.pop_back();
      gsz++;
      auto ch = unpack10(cur);
      for (int m = 0; m < 2; m++) {
        array<int, 10> nxt{};
        for (int oc = 0; oc < 10; oc++) {
          int s = 0;
          for (int nc = 0; nc < 10; nc++) s += ch[nc] * conj14[m][nc][oc];
          nxt[oc] = s % 5;
        }
        int nc = pack10(nxt);
        if (!vis14[nc]) {
          vis14[nc] = 1;
          q14.push_back(nc);
        }
      }
      array<int, 10> gal{};
      for (int i = 0; i < 10; i++) gal[i] = (2 * ch[i]) % 5;
      int gc = pack10(gal);
      if (!vis14[gc]) {
        vis14[gc] = 1;
        q14.push_back(gc);
      }
    }
    orbs14.push_back(rep);
    gal_sz14.push_back(gsz);
    if (is_c6) {
      c6_orbs14.push_back(rep);
      c6_gal_sz14.push_back(gsz);
    }
  }
  assert(orbs14.size() == 7906 && c6_orbs14.size() == 7820);
  {
    int64_t le5_chars14 = 0, c6_chars14 = 0;
    for (size_t i = 0; i < orbs14.size(); i++) {
      const auto& r = orbs14[i];
      if (r[6] != 0 || r[7] != 0 || r[8] != 0 || r[9] != 0)
        c6_chars14 += gal_sz14[i];
      else
        le5_chars14 += gal_sz14[i];
    }
    assert(le5_chars14 == 15624 && c6_chars14 == 9750000);
  }
  cout << "[Part 3] Verified B_14 ~= F_5^10 <= Q_14 (index 625): 7,906 nontrivial orbits "
       << "(86 class-<=5 / 15,624 chars + 7,820 class-6 / 9,750,000 chars).\n";

  auto solve_q14_orbit = [&](const array<int, 10>& chi, const vector<string>& roots, bool full_check) {
    uint32_t ph[4][625];
    for (int l = 0; l < 4; l++)
      for (int u = 0; u < 625; u++) {
        int d = 0;
        for (int k = 0; k < 10; k++) d += chi[k] * tail14[l][u][k];
        ph[l][u] = (uint32_t)zpow[d % 5];
      }
    vector<vector<uint32_t>> piv(1250);
    int rank = 0;
    vector<uint64_t> row(1250);
    auto add_row = [&](vector<uint64_t>& rv) {
      for (int col = 0; col < 1250; col++) {
        uint64_t val = rv[col];
        if (!val) continue;
        val %= P;
        if (!val) continue;
        if (piv[col].empty()) {
          uint64_t inv = mod_pow(val, P - 2, P);
          vector<uint32_t> nr(1250 - col);
          nr[0] = 1;
          for (int c = col + 1; c < 1250; c++) nr[c - col] = (uint32_t)(((rv[c] % P) * inv) % P);
          piv[col] = std::move(nr);
          rank++;
          return;
        } else {
          uint64_t nf = P - val;
          const auto& pr = piv[col];
          uint64_t* dst = rv.data() + col;
          const uint32_t* src = pr.data();
          dst[0] = 0;
          for (int k = 1; k < 1250 - col; k++) dst[k] += nf * (uint64_t)src[k];
        }
      }
    };
    vector<vector<pair<int, uint32_t>>> st(625), nxt(625);
    for (const string& r : roots) {
      if (rank == 625 && !full_check) break;
      string w = r + r + r + r + r;
      for (int u = 0; u < 625; u++) st[u].clear();
      for (int pos = (int)w.size() - 1; pos >= 0; pos--) {
        char ch = w[pos];
        int l = (ch == 'a') ? 0 : (ch == 'A') ? 1 : (ch == 'b') ? 2 : 3;
        for (int u = 0; u < 625; u++) nxt[u].clear();
        for (int u = 0; u < 625; u++) {
          int dst = perm14[l][u];
          uint64_t sc = ph[l][u];
          for (auto [v, cf] : st[u]) nxt[dst].push_back({v, (uint32_t)((cf * sc) % P)});
        }
        if (l == 0)
          for (int u = 0; u < 625; u++) nxt[u].push_back({u, 1});
        else if (l == 1)
          for (int u = 0; u < 625; u++) nxt[perm14[1][u]].push_back({u, (uint32_t)((P - ph[1][u]) % P)});
        else if (l == 2)
          for (int u = 0; u < 625; u++) nxt[u].push_back({625 + u, 1});
        else
          for (int u = 0; u < 625; u++) nxt[perm14[3][u]].push_back({625 + u, (uint32_t)((P - ph[3][u]) % P)});
        st.swap(nxt);
      }
      for (int i = 0; i < 625; i++) {
        if (rank == 625 && !full_check) break;
        fill(row.begin(), row.end(), 0);
        for (auto [v, cf] : st[i]) row[v] += cf;
        add_row(row);
      }
      assert(rank <= 625);
    }
    return 625 - rank;
  };

  // Default fast check: verify the 6 witnessing class-6 non-metabelian orbits on G_4 (+800 mod-P dims)
  // across ALL 4 scalings s in {1, 2, 3, 4}, and verify that all 6 vanish on G_5!
  auto roots4 = roots_up_to(4);
  const int witness_c6_idx[6] = {0, 901, 3860, 4560, 6767, 7014};
  const int expected_c6_h1[6] = {1, 1, 1, 1, 2, 2};
  int64_t g4_c6_witness_betti = 0;
  cout << "[Part 3] Class-6 Q_14 witnesses on G_4 (idx: gal_sz x h1_modP):";
  for (int wi = 0; wi < 6; wi++) {
    int idx = witness_c6_idx[wi];
    assert(c6_gal_sz14[idx] == 100);
    int h1_g4 = solve_q14_orbit(c6_orbs14[idx], roots4, true);
    assert(h1_g4 == expected_c6_h1[wi]);
    for (int sc = 2; sc <= 4; sc++) {
      array<int, 10> scaled = c6_orbs14[idx];
      for (int k = 0; k < 10; k++) scaled[k] = (scaled[k] * sc) % 5;
      assert(solve_q14_orbit(scaled, roots4, true) == h1_g4);
    }
    int h1_g5 = solve_q14_orbit(c6_orbs14[idx], roots5, false);
    assert(h1_g5 == 0);
    g4_c6_witness_betti += (int64_t)h1_g4 * c6_gal_sz14[idx];
    cout << " (" << idx << ": " << c6_gal_sz14[idx] << "x" << h1_g4 << ")";
  }
  cout << " => +" << g4_c6_witness_betti << " mod-P dims (total 980 vs 0 on G_5).\n";
  assert(g4_c6_witness_betti == 800);

  if (!deep) {
    cout << "Default fast audit passed (pass --deep for full 7,906-orbit Q_14 & 211-orbit CRT norm GCD).\n";
    return 0;
  }

  // =========================================================================
  // PART 4 (--deep): Full 7,906-Orbit Q_14 Elimination + 211-Orbit CRT GCD
  // =========================================================================
  for (int L : {5, 4}) {
    auto roots = roots_up_to(L);
    atomic<int64_t> betti_nontriv{0}, betti_c6{0};
    atomic<int> nz_all{0}, nz_c6{0};
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic, 4)
#endif
    for (size_t oi = 0; oi < orbs14.size(); oi++) {
      const auto& chi = orbs14[oi];
      int h1 = solve_q14_orbit(chi, roots, oi < 8);
      if (h1 > 0) {
        for (int sc = 2; sc <= 4; sc++) {
          array<int, 10> scaled = chi;
          for (int k = 0; k < 10; k++) scaled[k] = (scaled[k] * sc) % 5;
          assert(solve_q14_orbit(scaled, roots, true) == h1);
        }
        nz_all.fetch_add(1);
        betti_nontriv.fetch_add((int64_t)h1 * gal_sz14[oi]);
        if (chi[6] || chi[7] || chi[8] || chi[9]) {
          nz_c6.fetch_add(1);
          betti_c6.fetch_add((int64_t)h1 * gal_sz14[oi]);
        }
      }
    }
    cout << "[Part 4 --deep] G_" << L << " full 7,906-orbit Q_14 (|Q_14|=5^14): "
         << "nz_all = " << nz_all.load() << "/7906 (modP_nontriv = " << betti_nontriv.load()
         << "), nz_class6 = " << nz_c6.load() << "/7820 (modP_class6 = " << betti_c6.load() << ").\n";
    if (L == 5) assert(nz_all.load() == 0);
    if (L == 4) assert(nz_c6.load() == 6 && betti_c6.load() == 800 && betti_nontriv.load() == 960);
  }

  // Multiprecision CRT minor-norm GCD across all 211 nontrivial orbits of Q_10 for G_5:
  vector<uint64_t> primes, zetas;
  for (uint64_t p = 1000001; primes.size() < 122; p += 5) {
    if (p % 2 == 0) continue;
    bool ok = true;
    for (uint64_t d = 3; d * d <= p; d += 2)
      if (p % d == 0) {
        ok = false;
        break;
      }
    if (ok) {
      primes.push_back(p);
      for (uint64_t g = 2;; g++) {
        uint64_t z = mod_pow(g, (p - 1) / 5, p);
        if (z != 1) {
          zetas.push_back(z);
          break;
        }
      }
    }
  }

  atomic<int> only_235_orbits{0};
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic, 1)
#endif
  for (size_t oi = 1; oi < orbs10.size(); oi++) {
    const auto& chi = orbs10[oi];
    int ph_exp[4][125];
    for (int l = 0; l < 4; l++)
      for (int u = 0; u < 125; u++) {
        int d = 0;
        for (int k = 0; k < 7; k++) d += chi[k] * tail10[l][u][k];
        ph_exp[l][u] = d % 5;
      }
    struct Term {
      uint16_t col;
      int8_t sgn;
      uint8_t zexp;
    };
    vector<vector<Term>> sym_rows;
    sym_rows.reserve(roots5.size() * 125);
    for (const string& r : roots5) {
      string w = r + r + r + r + r;
      array<vector<Term>, 125> st, nxt;
      for (int pos = (int)w.size() - 1; pos >= 0; pos--) {
        char ch = w[pos];
        int l = (ch == 'a') ? 0 : (ch == 'A') ? 1 : (ch == 'b') ? 2 : 3;
        for (int u = 0; u < 125; u++) nxt[u].clear();
        for (int u = 0; u < 125; u++) {
          int dst = perm10[l][u], pe = ph_exp[l][u];
          for (auto t : st[u]) nxt[dst].push_back({t.col, t.sgn, (uint8_t)((t.zexp + pe) % 5)});
        }
        if (l == 0)
          for (int u = 0; u < 125; u++) nxt[u].push_back({(uint16_t)u, +1, 0});
        else if (l == 1)
          for (int u = 0; u < 125; u++) nxt[perm10[1][u]].push_back({(uint16_t)u, -1, (uint8_t)ph_exp[1][u]});
        else if (l == 2)
          for (int u = 0; u < 125; u++) nxt[u].push_back({(uint16_t)(125 + u), +1, 0});
        else
          for (int u = 0; u < 125; u++)
            nxt[perm10[3][u]].push_back({(uint16_t)(125 + u), -1, (uint8_t)ph_exp[3][u]});
        st.swap(nxt);
      }
      for (int u = 0; u < 125; u++)
        if (!st[u].empty()) sym_rows.push_back(std::move(st[u]));
    }

    auto minor_norm = [&](const vector<int>& r_order) -> Big {
      uint64_t P0 = primes[0], Z0 = zetas[0];
      uint64_t zp0[5] = {1, Z0, (Z0 * Z0) % P0, 0, 0};
      zp0[3] = (zp0[2] * Z0) % P0;
      zp0[4] = (zp0[3] * Z0) % P0;
      vector<vector<uint32_t>> piv(250);
      vector<int> srows, scols;
      vector<uint64_t> row(250);
      for (int ri : r_order) {
        if ((int)srows.size() == 125) break;
        fill(row.begin(), row.end(), 0);
        for (auto t : sym_rows[ri]) {
          uint64_t v = zp0[t.zexp];
          row[t.col] += (t.sgn > 0) ? v : (P0 - v);
        }
        for (int col = 0; col < 250; col++) {
          uint64_t val = row[col] % P0;
          if (!val) continue;
          if (piv[col].empty()) {
            uint64_t inv = mod_pow(val, P0 - 2, P0);
            vector<uint32_t> nr(250 - col);
            nr[0] = 1;
            for (int c = col + 1; c < 250; c++) nr[c - col] = (uint32_t)(((row[c] % P0) * inv) % P0);
            piv[col] = std::move(nr);
            srows.push_back(ri);
            scols.push_back(col);
            break;
          } else {
            uint64_t nf = P0 - val;
            const auto& pr = piv[col];
            for (int k = 1; k < 250 - col; k++) row[col + k] += nf * pr[k];
          }
        }
      }
      assert(srows.size() == 125);
      int cmap[250];
      fill(cmap, cmap + 250, -1);
      for (int j = 0; j < 125; j++) cmap[scols[j]] = j;
      Big bound(2);
      for (int ri : srows) {
        uint64_t l1 = sym_rows[ri].size();
        bound.mul_small(l1 * l1 * l1 * l1);
      }
      Big M_prod(1), X_crt(0);
      for (size_t pi = 0; pi < primes.size(); pi++) {
        if (M_prod.cmp(bound) > 0) break;
        uint64_t Pp = primes[pi], Zz = zetas[pi];
        uint64_t zb[5] = {1, Zz, (Zz * Zz) % Pp, 0, 0};
        zb[3] = (zb[2] * Zz) % Pp;
        zb[4] = (zb[3] * Zz) % Pp;
        uint64_t nmp = 1;
        for (int g = 1; g <= 4; g++) {
          uint64_t zp[5] = {1, zb[g], zb[(2 * g) % 5], zb[(3 * g) % 5], zb[(4 * g) % 5]};
          uint64_t mat[125][125]{};
          for (int i = 0; i < 125; i++) {
            for (auto t : sym_rows[srows[i]]) {
              int cj = cmap[t.col];
              if (cj >= 0) {
                uint64_t v = zp[t.zexp];
                mat[i][cj] += (t.sgn > 0) ? v : (Pp - v);
              }
            }
            for (int j = 0; j < 125; j++) mat[i][j] %= Pp;
          }
          uint64_t det = 1;
          for (int col = 0; col < 125; col++) {
            int pv = -1;
            for (int r = col; r < 125; r++)
              if (mat[r][col] % Pp != 0) {
                pv = r;
                break;
              }
            if (pv < 0) {
              det = 0;
              break;
            }
            if (pv != col) {
              for (int c = col; c < 125; c++) swap(mat[pv][c], mat[col][c]);
              det = (Pp - det) % Pp;
            }
            uint64_t pval = mat[col][col] % Pp;
            det = (det * pval) % Pp;
            uint64_t inv = mod_pow(pval, Pp - 2, Pp);
            for (int c = col; c < 125; c++) mat[col][c] = ((mat[col][c] % Pp) * inv) % Pp;
            for (int r = col + 1; r < 125; r++) {
              uint64_t f = mat[r][col] % Pp;
              if (!f) continue;
              uint64_t nf = Pp - f;
              for (int c = col + 1; c < 125; c++) mat[r][c] += nf * mat[col][c];
            }
          }
          nmp = (nmp * det) % Pp;
        }
        uint64_t xm = X_crt.mod_small(Pp), mm = M_prod.mod_small(Pp);
        uint64_t k = (((nmp + Pp - xm) % Pp) * mod_pow(mm, Pp - 2, Pp)) % Pp;
        if (k > 0) {
          Big term = M_prod;
          term.mul_small(k);
          uint64_t carry = 0;
          if (X_crt.d.size() < term.d.size()) X_crt.d.resize(term.d.size(), 0);
          for (size_t i = 0; i < term.d.size() || carry; i++) {
            if (i == X_crt.d.size()) X_crt.d.push_back(0);
            uint64_t s = (uint64_t)X_crt.d[i] + (i < term.d.size() ? term.d[i] : 0) + carry;
            X_crt.d[i] = (uint32_t)(s % Big::BASE);
            carry = s / Big::BASE;
          }
        }
        M_prod.mul_small(Pp);
      }
      Big twoX = X_crt;
      twoX.mul_small(2);
      if (twoX.cmp(M_prod) > 0) X_crt.sub_from(M_prod);
      assert(!X_crt.is_zero());
      return X_crt;
    };

    int nR = (int)sym_rows.size();
    vector<int> ord(nR);
    for (int i = 0; i < nR; i++) ord[i] = i;
    Big g = minor_norm(ord);
    for (uint64_t pf : {2ULL, 3ULL, 5ULL})
      while (!g.is_zero() && g.mod_small(pf) == 0) g.div_small(pf);
    uint64_t seed = 1337ULL + oi * 997ULL;
    for (int m = 1; m < 12 && !(g.d.size() == 1 && g.d[0] == 1); m++) {
      for (int i = nR - 1; i > 0; i--) {
        seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
        swap(ord[i], ord[(int)(seed % (i + 1))]);
      }
      Big nm = minor_norm(ord);
      for (uint64_t pf : {2ULL, 3ULL, 5ULL})
        while (!nm.is_zero() && nm.mod_small(pf) == 0) nm.div_small(pf);
      g = big_gcd(g, nm);
    }
    if (g.d.size() == 1 && g.d[0] == 1) only_235_orbits.fetch_add(1);
  }
  assert(only_235_orbits.load() == 211);
  cout << "[Part 4 --deep] All 211 / 211 Q_10 orbits certified over Z (no prime p > 5 divides minor norms; "
       << "p = 2, 3 excluded in Part 2).\n";
  return 0;
}
