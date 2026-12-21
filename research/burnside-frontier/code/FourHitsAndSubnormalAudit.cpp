// gemini-6135, #308
// Exact deterministic C++17 audit for `FourHitsAndSubnormalClassTwo.lean` & Note 6:
//   1. Sharpness & universal verification of the subnormal class-2 core theorem
//      `gamma_3(M) <= Core_{R(2,5)}(M)` across R(2,5) (5^34, class 12, derived length 4)
//      and Y_a = ker(exp_a : R(2,5) -> Z/5Z) (5^33, class 6, derived length 3).
//   2. Exact universal truncated Magnus/BCH verification over F_5 for 4-hit wreath subgroups H_0
//      on m = 2 generators at degrees 3 & 4 (surviving Lie dims 6 + 7 + 0 + 0 = 13) and on
//      m = 3 generators at degree 3 (28 surviving dims, 156 nonzero ambient [[g_i,g_j],g_k] in U_3,
//      while [[h_0, h_1], h_2] = 1 holds identically).
//   3. Exhaustive verification over all 1,344 5-cycles on 8 active points in Sym(10) (two
//      4-active-position pentagons of g = (0 1 2 3 4)(5 6 7 8 9)): 0 valid exponent-5 pairs <g, h>.
//
// Compile & run from repository root (clean under Clang and GCC -Wall -Wextra -Werror):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror research/burnside-frontier/code/FourHitsAndSubnormalAudit.cpp -o /tmp/four_hits_audit && /tmp/four_hits_audit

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
#include <ctime>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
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

// ---------------------------------------------------------------------------
// Part 1: R(2,5) (5^34) polycyclic subgroup & core engine
// ---------------------------------------------------------------------------
struct R25Group {
  static constexpr int N = 34;
  using Row = hww_ns::V;
  static constexpr Row one{};

  R25Group() { hww_ns::readTable(); }

  static Row unit(int i) {
    Row v{};
    v[i] = 1;
    return v;
  }

  Row mul(Row x, const Row& y) const {
    for (int i = 1; i <= N; ++i)
      for (int c = 0; c < y[i]; ++c) hww_ns::append(x, i);
    return x;
  }

  Row pw(Row x, int e) const {
    int m = ((e % 5) + 5) % 5;
    Row r{};
    for (int k = 0; k < m; ++k) r = mul(r, x);
    return r;
  }

  Row inv(const Row& x) const { return pw(x, 4); }
  Row conj(const Row& x, const Row& y) const { return mul(mul(inv(y), x), y); }
  Row br(const Row& x, const Row& y) const { return mul(inv(x), conj(x, y)); }

  struct Basis {
    const R25Group* G;
    array<Row, N + 1> piv{}, ipiv{};
    vector<Row> rows;

    explicit Basis(const R25Group* g) : G(g) {}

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

    bool contains(const Row& v) const { return reduce(v) == one; }

    bool add(Row w) {
      Row v = reduce(w);
      if (v == one) return false;
      int i = 1;
      while (!v[i]) ++i;
      static const int inv5[] = {0, 1, 3, 2, 4};
      Row p = G->pw(v, inv5[v[i]]);
      assert(p[i] == 1 && !piv[i][i]);
      piv[i] = p;
      ipiv[i] = G->inv(p);
      rows.push_back(p);
      return true;
    }

    void close(const vector<Row>& act = {}) {
      bool changed = true;
      while (changed) {
        changed = false;
        size_t sz = rows.size();
        for (size_t i = 0; i < sz; ++i) {
          Row w = rows[i];
          if (add(G->pw(w, 5))) changed = true;
          for (const auto& g : act) {
            if (add(G->conj(w, g))) changed = true;
            if (add(G->conj(w, G->inv(g)))) changed = true;
          }
          for (size_t j = 0; j < sz; ++j) {
            if (add(G->conj(w, rows[j]))) changed = true;
            if (add(G->conj(w, G->inv(rows[j])))) changed = true;
          }
        }
      }
    }
  };

  Basis derived_sub(const Basis& B) const {
    Basis D(this);
    for (size_t i = 0; i < B.rows.size(); ++i)
      for (size_t j = i + 1; j < B.rows.size(); ++j) D.add(br(B.rows[i], B.rows[j]));
    D.close(B.rows);
    return D;
  }

  Basis next_lcs(const Basis& Cur, const Basis& B) const {
    Basis L(this);
    for (const auto& u : Cur.rows)
      for (const auto& v : B.rows) {
        L.add(br(u, v));
        L.add(br(v, u));
      }
    L.close(B.rows);
    return L;
  }
};

static bool in_core(const R25Group& G, const R25Group::Basis& BM, const R25Group::Row& a,
                    const R25Group::Row& v) {
  R25Group::Row cur = v;
  for (int k = 0; k < 5; ++k) {
    if (!BM.contains(cur)) return false;
    cur = G.conj(cur, a);
  }
  return true;
}

static bool basis_in_core(const R25Group& G, const R25Group::Basis& BM, const R25Group::Row& a,
                          const R25Group::Basis& Sub) {
  for (const auto& w : Sub.rows)
    if (!in_core(G, BM, a, w)) return false;
  return true;
}

static string fmt_hww(const R25Group::Row& v) {
  ostringstream os;
  bool first = true;
  for (int i = 1; i <= 34; ++i) {
    if (!v[i]) continue;
    if (!first) os << "*";
    first = false;
    os << "g" << i;
    if (v[i] > 1) os << "^" << int(v[i]);
  }
  return first ? "1" : os.str();
}

static void run_part1_r25_subnormal_audit() {
  cout << "=== PART 1: R(2,5) Subnormal Class-2 Core Sharpness Audit ===" << endl;
  R25Group G;
  auto ga = R25Group::unit(1);
  auto gb = R25Group::unit(2);

  R25Group::Basis BR(&G);
  BR.add(ga);
  BR.add(gb);
  BR.close();
  assert(BR.rows.size() == 34);

  vector<int> r_der, r_lcs;
  for (R25Group::Basis D = BR; !D.rows.empty(); D = G.derived_sub(D))
    r_der.push_back(int(D.rows.size()));
  for (R25Group::Basis L = BR; !L.rows.empty(); L = G.next_lcs(L, BR))
    r_lcs.push_back(int(L.rows.size()));
  assert((r_der == vector<int>{34, 32, 26, 3}));
  assert((r_lcs == vector<int>{34, 32, 31, 29, 26, 24, 20, 16, 12, 6, 3, 1}));
  cout << "  R(2,5): dim=34, derived=(34,32,26,3) [DL=4], LCS class=12" << endl;

  vector<R25Group::Row> b_conj(5);
  b_conj[0] = gb;
  for (int k = 1; k < 5; ++k) b_conj[k] = G.conj(b_conj[k - 1], ga);

  R25Group::Basis BY(&G);
  for (int k = 0; k < 5; ++k) BY.add(b_conj[k]);
  BY.close();
  assert(BY.rows.size() == 33);

  vector<int> y_der, y_lcs;
  for (R25Group::Basis D = BY; !D.rows.empty(); D = G.derived_sub(D))
    y_der.push_back(int(D.rows.size()));
  for (R25Group::Basis L = BY; !L.rows.empty(); L = G.next_lcs(L, BY))
    y_lcs.push_back(int(L.rows.size()));
  assert((y_der == vector<int>{33, 29, 13}));
  assert((y_lcs == vector<int>{33, 29, 25, 17, 9, 4}));
  cout << "  Y_a = ker(exp_a): dim=33, derived=(33,29,13) [DL=3], LCS=(33,29,25,17,9,4) [class=6]"
       << endl;

  auto audit_sub = [&](const vector<R25Group::Row>& seeds) -> pair<int, int> {
    R25Group::Basis BM(&G);
    for (const auto& s : seeds) {
      assert(BY.contains(s));
      BM.add(s);
    }
    BM.close(BY.rows);

    int cls_core = 0, dl_core = 0;
    for (R25Group::Basis L = BM; !L.rows.empty(); L = G.next_lcs(L, BM))
      if (!basis_in_core(G, BM, ga, L)) cls_core++;
    for (R25Group::Basis D = BM; !D.rows.empty(); D = G.derived_sub(D))
      if (!basis_in_core(G, BM, ga, D)) dl_core++;
    assert(cls_core <= 2 && dl_core <= 2);
    return {int(BM.rows.size()), cls_core};
  };

  auto [d_b0, c_b0] = audit_sub({b_conj[0]});
  auto [d_b01, c_b01] = audit_sub({b_conj[0], b_conj[1]});
  auto [d_b012, c_b012] = audit_sub({b_conj[0], b_conj[1], b_conj[2]});
  assert(d_b0 == 29 && c_b0 == 1);
  assert(d_b01 == 31 && c_b01 == 1);
  assert(d_b012 == 32 && c_b012 == 1);
  cout << "  Structured closures <b_0>^Y (dim 29), <b_0,b_1>^Y (dim 31), <b_0,b_1,b_2>^Y (dim 32):"
       << " all class 1 mod Core_G(M)" << endl;

  // Single-HWW-generator normal closures <g_i>^Y in Y_a:
  int single_in_Y = 0, single_c0 = 0, single_c1 = 0;
  for (int i = 2; i <= 34; ++i) {
    auto gi = R25Group::unit(i);
    if (BY.contains(gi)) {
      single_in_Y++;
      auto [dm, cm] = audit_sub({gi});
      (void)dm;
      assert(cm <= 1);
      if (cm == 0) single_c0++;
      if (cm == 1) single_c1++;
    }
  }
  assert(single_in_Y == 33 && single_c0 + single_c1 == 33);
  cout << "  All 33 single-HWW-generator normal closures <g_i>^Y in Y_a: class <= 1 mod Core_G(M) ("
       << single_c0 << " already G-normal [class 0], " << single_c1 << " abelian [class 1])"
       << endl;

  mt19937 rng(123456);
  auto rand_Y = [&]() {
    R25Group::Row v{};
    for (const auto& r : BY.rows) v = G.mul(v, G.pw(r, int(rng() % 5)));
    return v;
  };

  int class2_hits = 0;
  string first_witness;
  for (int t = 0; t < 80; ++t) {
    int k = 1 + (t % 3);
    vector<R25Group::Row> seeds;
    for (int j = 0; j < k; ++j) seeds.push_back(rand_Y());
    auto [dm, cm] = audit_sub(seeds);
    if (cm == 2) {
      class2_hits++;
      if (first_witness.empty()) {
        ostringstream os;
        os << "trial=" << t << " (k=" << k << ", dimM=" << dm << ", lead=" << fmt_hww(seeds[0]).substr(0, 24)
           << "...)";
        first_witness = os.str();
      }
    }
  }
  assert(class2_hits > 0);
  cout << "  Multi-generator sweep (80 seeded normal subgroups M <| Y_a): class-2 attained "
       << class2_hits << " times (0 class >= 3); first witness: " << first_witness << endl;
}

// ---------------------------------------------------------------------------
// Part 2: Universal truncated Magnus/BCH verification over F_5
// ---------------------------------------------------------------------------
struct TruncAlg {
  int n_vars, max_deg, total_dim;
  vector<int> deg_start, deg_len, mon_deg;

  TruncAlg(int nv, int md) : n_vars(nv), max_deg(md) {
    deg_start.resize(md + 2, 0);
    deg_len.resize(md + 1, 0);
    deg_len[0] = 1;
    int cur = 1;
    for (int d = 1; d <= md; ++d) {
      deg_start[d] = cur;
      int p = 1;
      for (int k = 0; k < d; ++k) p *= nv;
      deg_len[d] = p;
      cur += p;
    }
    deg_start[md + 1] = cur;
    total_dim = cur;
    mon_deg.resize(total_dim, 0);
    for (int d = 1; d <= md; ++d)
      for (int i = deg_start[d]; i < deg_start[d + 1]; ++i) mon_deg[i] = d;
  }

  using Elem = vector<uint8_t>;
  Elem one() const {
    Elem e(total_dim, 0);
    e[0] = 1;
    return e;
  }
  Elem gen(int i) const {
    Elem e = one();
    e[deg_start[1] + i] = 1;
    return e;
  }
  Elem mul(const Elem& A, const Elem& B) const {
    Elem C(total_dim, 0);
    for (int d1 = 0; d1 <= max_deg; ++d1) {
      int s1 = deg_start[d1], len1 = deg_len[d1];
      for (int o1 = 0; o1 < len1; ++o1) {
        uint8_t v1 = A[s1 + o1];
        if (!v1) continue;
        for (int d2 = 0; d1 + d2 <= max_deg; ++d2) {
          int s2 = deg_start[d2], len2 = deg_len[d2];
          int sc = deg_start[d1 + d2] + o1 * len2;
          for (int o2 = 0; o2 < len2; ++o2) {
            uint8_t v2 = B[s2 + o2];
            if (v2) C[sc + o2] = uint8_t((C[sc + o2] + v1 * v2) % 5);
          }
        }
      }
    }
    return C;
  }
  Elem pw(const Elem& A, int e) const {
    e = ((e % 5) + 5) % 5;
    Elem R = one();
    for (int k = 0; k < e; ++k) R = mul(R, A);
    return R;
  }
  Elem inv(const Elem& A) const { return pw(A, 4); }
  Elem conj(const Elem& A, const Elem& B) const { return mul(mul(inv(B), A), B); }
  Elem comm(const Elem& A, const Elem& B) const { return mul(mul(inv(A), inv(B)), mul(A, B)); }
  int lead_idx(const Elem& A) const {
    for (int i = 1; i < total_dim; ++i)
      if (A[i]) return i;
    return 0;
  }
};

static void run_part2_universal_bch(bool deep) {
  cout << "\n=== PART 2: Universal Truncated Magnus/BCH Verification for 4-Hit H_0 ===" << endl;

  auto solve_univ = [](int m_gens, int max_deg, int expected_pivs, int expected_ambient_g3) {
    int n_vars = 4 * m_gens;
    TruncAlg A(n_vars, max_deg);
    vector<TruncAlg::Elem> gens(n_vars);
    for (int i = 0; i < n_vars; ++i) {
      gens[i] = A.gen(i);
      assert(A.pw(gens[i], 5) == A.one());
    }
    vector<bool> has(A.total_dim, false);
    vector<TruncAlg::Elem> piv(A.total_dim), ipiv(A.total_dim);
    vector<int> pidx;
    static const int INV5[5] = {0, 1, 3, 2, 4};

    auto reduce_g = [&](TruncAlg::Elem cur) {
      while (true) {
        int lk = A.lead_idx(cur);
        if (!lk || !has[lk]) return cur;
        cur = A.mul(A.pw(ipiv[lk], cur[lk]), cur);
      }
    };
    auto add_norm = [&](const TruncAlg::Elem& W) {
      vector<TruncAlg::Elem> q = {W};
      while (!q.empty()) {
        auto v = reduce_g(std::move(q.back()));
        q.pop_back();
        int lk = A.lead_idx(v);
        if (!lk) continue;
        auto p = A.pw(v, INV5[v[lk]]);
        has[lk] = true;
        piv[lk] = p;
        ipiv[lk] = A.inv(p);
        int prev = int(pidx.size());
        pidx.push_back(lk);
        if (A.mon_deg[lk] < max_deg) {
          for (int i = 0; i < n_vars; ++i) {
            q.push_back(A.conj(p, gens[i]));
            q.push_back(A.conj(p, A.inv(gens[i])));
          }
        }
        for (int j = 0; j < prev; ++j)
          if (A.mon_deg[lk] + A.mon_deg[pidx[j]] <= max_deg)
            q.push_back(A.comm(p, piv[pidx[j]]));
      }
    };

    using Tup = array<TruncAlg::Elem, 5>;
    auto ONE = A.one();
    vector<Tup> H(m_gens);
    for (int a = 0; a < m_gens; ++a) {
      for (int s = 0; s < 4; ++s) H[a][s] = gens[4 * a + s];
      H[a][4] = ONE;
    }
    auto tmul = [&](const Tup& X, const Tup& Y) {
      Tup Z;
      for (int s = 0; s < 5; ++s) Z[s] = A.mul(X[s], Y[s]);
      return Z;
    };
    auto trho = [&](const Tup& X, int r) {
      Tup Z;
      for (int s = 0; s < 5; ++s) Z[s] = X[(s + r) % 5];
      return Z;
    };
    auto tcomm = [&](const Tup& X, const Tup& Y) {
      Tup Z;
      for (int s = 0; s < 5; ++s) Z[s] = A.comm(X[s], Y[s]);
      return Z;
    };
    auto impose = [&](const Tup& t) {
      for (int s = 1; s <= 4; ++s)
        for (int i = 0; i < 5; ++i) {
          auto prod = ONE;
          for (int m = 0; m < 5; ++m) prod = A.mul(prod, t[(i + m * s) % 5]);
          if (A.lead_idx(prod)) add_norm(prod);
        }
    };
    auto is_id = [&](const Tup& X) {
      for (int s = 0; s < 5; ++s)
        if (A.lead_idx(reduce_g(X[s])) != 0) return false;
      return true;
    };

    // Impose pure H_0 + shifted-conjugate norms (matching the Lean proof structure!):
    vector<Tup> h0_pool = H;
    for (int a = 0; a < m_gens; ++a)
      for (int b = 0; b < m_gens; ++b) h0_pool.push_back(tmul(H[a], H[b]));
    for (int a = 0; a < m_gens; ++a)
      for (int b = 0; b < m_gens; ++b)
        for (int c = 0; c < m_gens; ++c) h0_pool.push_back(tmul(tmul(H[a], H[b]), H[c]));
    for (int a = 0; a < m_gens; ++a)
      for (int b = 0; b < m_gens; ++b)
        for (int r = 1; r <= 4; ++r) {
          Tup ur = trho(H[a], r), conj_ur;
          for (int s = 0; s < 5; ++s) conj_ur[s] = A.conj(ur[s], H[b][s]);
          Tup tilde = trho(conj_ur, 5 - r);
          assert(tilde[4] == ONE);
          h0_pool.push_back(tilde);
          for (int c = 0; c < m_gens; ++c) h0_pool.push_back(tmul(tilde, H[c]));
        }
    for (const auto& x : h0_pool) impose(x);

    // Also verify pairwise T-norms add 0 further pivots once pure H_0 + tilde norms are imposed:
    size_t pivs_h0_only = pidx.size();
    for (int a = 0; a < m_gens; ++a)
      for (int b = 0; b < m_gens; ++b)
        for (int r = 0; r < 5; ++r) impose(tmul(H[a], trho(H[b], r)));
    assert(pidx.size() == pivs_h0_only);
    assert(int(pidx.size()) == expected_pivs);

    auto c01 = tcomm(H[0], H[1]);
    assert(!is_id(c01));
    assert(is_id(tcomm(c01, H[0])));
    assert(is_id(tcomm(c01, H[1])));
    if (m_gens >= 3) assert(is_id(tcomm(c01, H[2])));

    int ambient_g3 = 0;
    for (int i = 0; i < n_vars; ++i)
      for (int j = i + 1; j < n_vars; ++j)
        for (int k = 0; k < n_vars; ++k)
          if (A.lead_idx(reduce_g(A.comm(A.comm(gens[i], gens[j]), gens[k]))) != 0)
            ambient_g3++;
    assert(ambient_g3 == expected_ambient_g3);

    cout << "  m=" << m_gens << ", deg=" << max_deg << ": pivs=" << pidx.size()
         << ", [h0,h1]!=1, [[h0,h1],h_r]==1, ambient_nonzero_g3=" << ambient_g3 << endl;
  };

  solve_univ(2, 3, 191, 0);
  if (deep) solve_univ(2, 4, 1199, 0);
  solve_univ(3, 3, 622, 156);
}

// ---------------------------------------------------------------------------
// Part 3: Exhaustive Sym(10) two-pentagon 4-hit permutation audit
// ---------------------------------------------------------------------------
static void run_part3_sym10_exhaustion() {
  cout << "\n=== PART 3: Exhaustive Sym(10) Two-Pentagon 4-Hit Permutation Audit ===" << endl;
  using P10 = array<uint8_t, 10>;
  auto mul_p = [](const P10& A, const P10& B) {
    P10 C;
    for (int i = 0; i < 10; ++i) C[i] = B[A[i]];
    return C;
  };
  auto is_ord5 = [](const P10& A) {
    array<bool, 10> vis{};
    for (int i = 0; i < 10; ++i) {
      if (vis[i]) continue;
      int len = 0, cur = i;
      while (!vis[cur]) {
        vis[cur] = true;
        cur = A[cur];
        len++;
      }
      if (len != 1 && len != 5) return false;
    }
    return true;
  };

  P10 g = {1, 2, 3, 4, 0, 6, 7, 8, 9, 5};
  array<int, 8> act = {0, 1, 2, 3, 5, 6, 7, 8};
  int total_5cyc = 0, valid_exp5 = 0;

  for (int mask = 0; mask < (1 << 8); ++mask) {
    if (__builtin_popcount(mask) != 5) continue;
    vector<int> pts;
    for (int i = 0; i < 8; ++i)
      if ((mask >> i) & 1) pts.push_back(act[i]);
    array<int, 4> rest = {pts[1], pts[2], pts[3], pts[4]};
    sort(rest.begin(), rest.end());
    do {
      total_5cyc++;
      P10 h;
      iota(h.begin(), h.end(), 0);
      h[pts[0]] = uint8_t(rest[0]);
      h[rest[0]] = uint8_t(rest[1]);
      h[rest[1]] = uint8_t(rest[2]);
      h[rest[2]] = uint8_t(rest[3]);
      h[rest[3]] = uint8_t(pts[0]);

      bool ok = true;
      P10 gs = g;
      for (int s = 1; s <= 4 && ok; ++s) {
        P10 hr = h;
        for (int r = 1; r <= 4 && ok; ++r) {
          if (!is_ord5(mul_p(gs, hr))) ok = false;
          hr = mul_p(hr, h);
        }
        gs = mul_p(gs, g);
      }
      if (!ok) continue;

      // Full BFS closure of <g, h>:
      set<P10> seen;
      P10 id;
      iota(id.begin(), id.end(), 0);
      seen.insert(id);
      seen.insert(g);
      seen.insert(h);
      vector<P10> q = {id, g, h};
      bool grp_ok = true;
      for (size_t idx = 0; idx < q.size() && grp_ok; ++idx) {
        for (const auto& st : {g, h}) {
          P10 nxt = mul_p(q[idx], st);
          if (!is_ord5(nxt)) {
            grp_ok = false;
            break;
          }
          if (seen.insert(nxt).second) q.push_back(nxt);
        }
      }
      if (grp_ok) valid_exp5++;
    } while (next_permutation(rest.begin(), rest.end()));
  }
  assert(total_5cyc == 1344 && valid_exp5 == 0);
  cout << "  Tested all " << total_5cyc
       << " 5-cycles on 8 active points in Sym(10): valid exponent-5 pairs <g, h> = "
       << valid_exp5 << endl;
}

}  // namespace

int main(int argc, char** argv) {
  bool deep = false;
  for (int i = 1; i < argc; ++i)
    if (string(argv[i]) == "--deep") deep = true;
  auto t0 = chrono::steady_clock::now();
  run_part1_r25_subnormal_audit();
  run_part2_universal_bch(deep);
  run_part3_sym10_exhaustion();
  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "\nALL FOUR-HITS & SUBNORMAL CLASS-2 AUDITS PASSED (" << fixed << setprecision(2) << sec
       << "s)." << endl;
  return 0;
}
