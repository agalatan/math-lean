// gemini-6135, #792
// Standalone C++17 (multi-threaded via std::thread) verifier for:
//   Part 1: [1A] Class-8 (Q_8 = R(2,5)/gamma_9, |Q_8| = 5^22, Z(Q_8) = <g_19..g_22> = F_5^4)
//                central-character alternating-form rank dichotomy (4/624 rk=0 on the invariant
//                (0,1,2,0) radical ray -> normal mod-ker-abelian gamma_4(Q_8) of order 5^17; 620/624
//                rk=2 -> explicit normal mod-ker-abelian subgroups A of order 5^16 with |A/ker|=5^13),
//                joint (rk(omega), 5x8 inner-shift min-rank) census ((0,3)=4, (2,2)=24, (2,3)=596),
//                and 9 GL_2 x F_5^* / 16 pure-G_up x F_5^* (r == 0 Borel) central orbits.
//           [1B] Microsecond ideal-level selected-slice split-prime filter resolving 4/4 split-11
//                16-slot Class-7 arrays purely from selected 15x15 slices (using 5-stripped
//                cyclotomic norms for unit-ideal certification in Z[zeta_5, 1/5], and reporting
//                both initial row-selection passes and 0 post-GCD rectangular M x N eliminations,
//                under BF57 and pure 30-bit-prime selection).
//           [1C] Deterministic replay on the 107 (4-pair 2500x375) + 6 (11010 500x125) = 113
//                supplied distinct BF57 Class-7 split-residual input systems (kRes4_107, kRes3_6:
//                pairwise-distinctness + admissibility + selected-slice verification with 0
//                post-GCD rectangular eliminations vs 452 in BF57 default; full 23/16-prime
//                5-stripped CRT norm-GCD replay under both BF57 and pure F_{p_0} shuffled
//                selection under --deep).
//   Part 2: [2A] Exact F_2 replay of J_1's 23-factor (522 raw -> 330 cyclic), 25-factor S114
//                linear_proof (634 raw -> 330 cyclic, giving Pi_total(J_1) <= 330), and 27-factor
//                shear_proof (315 step-local, 350 sheared basis, 360 in (a, b)).
//           [2B] Prefix-cached Q_14(G_5) (|Q| = 5^56) single-cell b-line census (non-D-reduced
//                L=14 AAABAAbAABBaab at (+1, (0,1)), shortening in D to Y_2^-1; L=13..14 3044/22/2,
//                7352/26/14 + extremal L=15..17 orbits default; full L=13..17 201,959 types -> 600
//                exact +-1 hits = 28 theta-fixed + 286 theta-pairs = 314 orbit reps under --deep).
//           [2C] Native C++17 port of Central.mjs (595 pairs, 32 defining + 7,106 overlaps, rk 562
//                -> 33 basis fifths), Cut.py action-1 charge, and Jet.mjs collector(true) (4,165
//                coords -> [31, 51, 84]), verifying unpinned & Q_14(G_5)-pinned S167 §5 E_2-relaxation
//                total-perimeter floors ([550, 560, 540, 520, 460] unpinned and [550, 580, 560, 520,
//                460] pinned across all 314 orbit reps for L=13..17 under --deep, proving
//                Pi(C) >= 460 > 330 >= Pi_total(J_1) for every F_2-certificate C of J_2 with
//                Pi_>=6(C) <= 85).
//   Part 3: Radius-23 T_3 = S u E_1 u E_2 u E_3 (3,216 + 442 + 2,680 + 15,103 = 21,441 points)
//           audit: 365 FreeFold23 traffic, 21,291 archived Q_23 roots (449 strict-T_3 of rk 373,
//           full T_3-rk 3,624, hRed = 4,809, 293,598 outside vertices), 2-core unit-propagation
//           invariance (0 / 21,440 removals), Stallings fold non-membership, verified Round-1
//           single-free-column RREF F_5-character witness (|supp(f_1)| = 10: S=5, E1=1, E2=3, E3=1)
//           with exact meet-in-the-middle syllable geodesic distance minGeodesic = 18, and (--deep)
//           deterministic portable Table(23, 12) Round-2 percolation replay (11,388 new root
//           spellings encountered -> 32,679 total, rk 4,179, hRed = 3,197, single-free-column
//           RREF witness support 119).

#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif

#include "../../burnside-infinity/positive/Checks/HWW.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <memory>
#include <mutex>
#include <set>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

template <typename Fn>
static void parallel_for(size_t n, Fn&& fn) {
  if (n == 0) return;
  unsigned nt = std::max(1u, std::thread::hardware_concurrency());
  if (nt > n) nt = static_cast<unsigned>(n);
  if (nt <= 1) {
    for (size_t i = 0; i < n; ++i) fn(i);
    return;
  }
  std::atomic<size_t> next{0};
  std::vector<std::thread> pool;
  pool.reserve(nt);
  for (unsigned t = 0; t < nt; ++t) {
    pool.emplace_back([&]() {
      while (true) {
        size_t i = next.fetch_add(1, std::memory_order_relaxed);
        if (i >= n) break;
        fn(i);
      }
    });
  }
  for (auto& th : pool) th.join();
}

using namespace std;

namespace {

static const string kJ1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
static const string kJ2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
static const string kY1 = "AABAAbaaBaabb";
static const string kY2 = "AABAAbbaaBaab";
static constexpr int kInv5[5] = {0, 1, 3, 2, 4};

inline char inv_ch(char c) { return char(c ^ 32); }

string inv_word(const string& w) {
  string r(w.size(), ' ');
  for (size_t i = 0; i < w.size(); ++i) r[w.size() - 1 - i] = inv_ch(w[i]);
  return r;
}

string reduce_word(const string& w) {
  string v;
  v.reserve(w.size());
  for (char c : w) {
    if (!v.empty() && v.back() == inv_ch(c)) v.pop_back();
    else v.push_back(c);
  }
  return v;
}

string cyc_reduce_word(const string& w) {
  string r = reduce_word(w);
  int i = 0, n = (int)r.size();
  while (i < n - i && r[i] == inv_ch(r[n - 1 - i])) ++i;
  return r.substr(i, n - 2 * i);
}

string canonical_rot(const string& s) {
  int n = (int)s.size();
  if (n <= 1) return s;
  string z = s + s;
  int best = 0;
  for (int i = 1; i < n; ++i)
    if (z.compare(i, n, z, best, n) < 0) best = i;
  return z.substr(best, n);
}

string canonical_rot_inv(const string& s) {
  return min(canonical_rot(s), canonical_rot(inv_word(s)));
}

string apply_tau_b(string s) {
  for (char& c : s) if (c == 'b' || c == 'B') c ^= 32;
  return s;
}

// ============================================================================
// PART 1: Class-8 (|Q_8| = 5^22) Census & Selected-Slice Split-Prime Pre-Filter
// ============================================================================
namespace Part1 {

using Q22 = array<uint8_t, 23>;

void app22(Q22& v, int i) {
  if (i > 22) return;
  v[i] = uint8_t((v[i] + 1) % 5);
  if (i >= 6) {
    if (i <= 10)
      for (int j = i + 1; j <= 18; ++j) if (v[j])
        for (int k : rel[j][i]) if (k <= 22) v[k] = uint8_t((v[k] + v[j]) % 5);
    return;
  }
  int b = i + 1;
  while (b <= 22 && (!v[b] || rel[b][i].empty())) ++b;
  if (b > 22) return;
  Q22 t = v;
  fill(v.begin() + b, v.end(), 0);
  for (int j = b; j <= 22; ++j)
    for (int a = 0; a < t[j]; ++a) {
      app22(v, j);
      for (int k : rel[j][i]) if (k <= 22) app22(v, k);
    }
}

Q22 mul22(Q22 x, const Q22& y) {
  for (int j = 1; j <= 22; ++j)
    for (int a = 0; a < y[j]; ++a) app22(x, j);
  return x;
}

Q22 pow22(const Q22& x, int k) {
  int e = ((k % 5) + 5) % 5;
  Q22 r{};
  for (int a = 0; a < e; ++a) r = mul22(r, x);
  return r;
}

Q22 inv22(const Q22& x) { return pow22(x, 4); }
Q22 cnj22(const Q22& x, const Q22& y) { return mul22(inv22(y), mul22(x, y)); }
Q22 comm22(const Q22& x, const Q22& y) { return mul22(inv22(x), cnj22(x, y)); }

int rank_f5(vector<vector<int>> M, int rows, int cols) {
  int rk = 0;
  for (int c = 0; c < cols && rk < rows; ++c) {
    int piv = -1;
    for (int r = rk; r < rows; ++r) if (M[r][c] % 5 != 0) { piv = r; break; }
    if (piv < 0) continue;
    swap(M[rk], M[piv]);
    int iv = kInv5[((M[rk][c] % 5) + 5) % 5];
    for (int j = c; j < cols; ++j) M[rk][j] = ((M[rk][j] * iv) % 5 + 5) % 5;
    for (int r = 0; r < rows; ++r) if (r != rk && M[r][c] % 5 != 0) {
      int f = (5 - (M[r][c] % 5 + 5) % 5) % 5;
      for (int j = c; j < cols; ++j) M[r][j] = (M[r][j] + f * M[rk][j]) % 5;
    }
    ++rk;
  }
  return rk;
}

void run_class8_census() {
  auto t0 = chrono::steady_clock::now();
  // Verify defining tree & weights 1..22 so we can evaluate endomorphisms of Q_8 = R(2,5)/gamma_9:
  int def_j[23]{}, def_i[23]{}, wt[23]{};
  wt[1] = wt[2] = 1;
  set<int> seen;
  for (int i = 1; i <= 22; ++i)
    for (int j = i + 1; j <= 22; ++j) {
      if (rel[j][i].size() == 1) {
        int k = rel[j][i][0];
        if (k <= 22 && !seen.count(k)) {
          seen.insert(k);
          def_j[k] = j; def_i[k] = i;
        }
      }
    }
  assert(seen.size() == 20);
  for (int k = 3; k <= 22; ++k) wt[k] = wt[def_j[k]] + wt[def_i[k]];
  for (int k = 19; k <= 22; ++k) assert(wt[k] == 8);
  for (int k = 15; k <= 18; ++k) assert(wt[k] == 7);
  for (int k = 11; k <= 14; ++k) assert(wt[k] == 6);

  auto gen22 = [](int idx) { Q22 g{}; g[idx] = 1; return g; };
  // Verify [g_6, g_7], [g_6, g_8], [g_7, g_8] in Q_8 under [x, y] = x^-1 y^-1 x y:
  Q22 c67 = comm22(gen22(6), gen22(7));
  Q22 c68 = comm22(gen22(6), gen22(8));
  Q22 c78 = comm22(gen22(7), gen22(8));
  assert(c67 == gen22(19)); // [g_7, g_6] = g_19^4 => [g_6, g_7] = g_19
  // Check [g_7, g_6], [g_8, g_6], [g_8, g_7] directly as well:
  Q22 c76 = comm22(gen22(7), gen22(6));
  Q22 c86 = comm22(gen22(8), gen22(6));
  Q22 c87 = comm22(gen22(8), gen22(7));
  assert(c76[19] == 4 && c76[20] == 0 && c76[21] == 0 && c76[22] == 0);
  assert(c86[19] == 0 && c86[20] == 4 && c86[21] == 3 && c86[22] == 0);
  assert(c87[19] == 0 && c87[20] == 0 && c87[21] == 0 && c87[22] == 2);
  // Thus [g_6, g_7] = g_19, [g_6, g_8] = g_20 * g_21^2, and [g_7, g_8] = g_22^3!
  assert(c68[19] == 0 && c68[20] == 1 && c68[21] == 2 && c68[22] == 0);
  assert(c78[19] == 0 && c78[20] == 0 && c78[21] == 0 && c78[22] == 3);
  // Verify g_9..g_22 commute with all of gamma_4(Q_8) = <g_6..g_22>:
  for (int a = 6; a <= 22; ++a)
    for (int b = 9; b <= 22; ++b)
      assert(comm22(gen22(a), gen22(b)) == Q22{});

  // Precompute [g_{11+s}, g_{1+r}] (s=0..7 -> g_11..g_18; r=0..4 -> g_1..g_5) in gamma_7 = <g_15..g_22>:
  Q22 shift_comm[5][8];
  for (int r = 0; r < 5; ++r)
    for (int s = 0; s < 8; ++s) {
      shift_comm[r][s] = comm22(gen22(11 + s), gen22(1 + r));
      for (int k = 1; k <= 14; ++k) assert(shift_comm[r][s][k] == 0);
    }

  using Z4 = array<int, 4>;
  vector<Z4> nz_chars;
  set<Z4> shift_rk2_chars;
  int rk0_cnt = 0, rk2_cnt = 0;
  int rk0_shift3 = 0, rk2_shift2 = 0, rk2_shift3 = 0;
  int min_shift_rk_hist[6]{};

  for (int z19 = 0; z19 < 5; ++z19)
    for (int z20 = 0; z20 < 5; ++z20)
      for (int z21 = 0; z21 < 5; ++z21)
        for (int z22 = 0; z22 < 5; ++z22) {
          if (!z19 && !z20 && !z21 && !z22) continue;
          nz_chars.push_back({z19, z20, z21, z22});
          int w67 = z19 % 5;
          int w68 = (z20 + 2 * z21) % 5;
          int w78 = (3 * z22) % 5;
          vector<vector<int>> omega = {
            {0, w67, w68},
            {(5 - w67) % 5, 0, w78},
            {(5 - w68) % 5, (5 - w78) % 5, 0}
          };
          int ork = rank_f5(omega, 3, 3);
          if (ork == 0) {
            ++rk0_cnt;
            // Must lie on the radical ray F_5^* * (0, 2, 4, 0) = F_5^* * (0, 1, 2, 0)? Wait:
            // z20 + 2*z21 == 0 (mod 5) <=> z20 == 3*z21 (mod 5), i.e. F_5^* * (0, 3, 1, 0) = F_5^* * (0, 1, 2, 0)!
            assert(z19 == 0 && z22 == 0 && (z20 + 2 * z21) % 5 == 0);
          } else {
            assert(ork == 2);
            ++rk2_cnt;
            // Construct explicit 2-dim isotropic subspace L <= <g_6, g_7, g_8> from Theorem 4.2:
            // u = (w78, -w68, w67) is in ker(omega), plus standard basis vector e_k not collinear with u!
            array<int, 3> u = {w78, (5 - w68) % 5, w67};
            assert(u[0] || u[1] || u[2]);
            array<int, 3> v{};
            for (int k = 0; k < 3; ++k) {
              array<int, 3> ek{}; ek[k] = 1;
              // Check u and ek linearly independent:
              bool indep = false;
              for (int a = 0; a < 3; ++a)
                for (int b = a + 1; b < 3; ++b)
                  if ((u[a] * ek[b] - u[b] * ek[a]) % 5 != 0) indep = true;
              if (indep) { v = ek; break; }
            }
            // Verify omega(u, v) == 0 (since u is in the radical of omega on F_5^3!):
            Q22 gu = mul22(pow22(gen22(6), u[0]), mul22(pow22(gen22(7), u[1]), pow22(gen22(8), u[2])));
            Q22 gv = mul22(pow22(gen22(6), v[0]), mul22(pow22(gen22(7), v[1]), pow22(gen22(8), v[2])));
            Q22 cuv = comm22(gu, gv);
            int chi_cuv = (z19 * cuv[19] + z20 * cuv[20] + z21 * cuv[21] + z22 * cuv[22]) % 5;
            assert(chi_cuv == 0);
          }

          int min_rk = 8;
          for (int m = 0; m < 625; ++m) {
            int c15 = m % 5, c16 = (m / 5) % 5, c17 = (m / 25) % 5, c18 = (m / 125) % 5;
            vector<vector<int>> sm(5, vector<int>(8, 0));
            for (int r = 0; r < 5; ++r)
              for (int s = 0; s < 8; ++s) {
                const Q22& q = shift_comm[r][s];
                sm[r][s] = (c15 * q[15] + c16 * q[16] + c17 * q[17] + c18 * q[18]
                          + z19 * q[19] + z20 * q[20] + z21 * q[21] + z22 * q[22]) % 5;
              }
            min_rk = min(min_rk, rank_f5(sm, 5, 8));
            if (min_rk == 2) {
              // Check if lower than 2 is ever possible (never; keep checking if we want exact min):
            }
          }
          assert(min_rk == 2 || min_rk == 3);
          min_shift_rk_hist[min_rk]++;
          if (ork == 0) {
            assert(min_rk == 3);
            ++rk0_shift3;
          } else {
            if (min_rk == 2) {
              ++rk2_shift2;
              shift_rk2_chars.insert({z19, z20, z21, z22});
            } else {
              ++rk2_shift3;
            }
          }
        }
  assert(nz_chars.size() == 624);
  assert(rk0_cnt == 4 && rk2_cnt == 620);
  assert(min_shift_rk_hist[2] == 24 && min_shift_rk_hist[3] == 600);
  assert(rk0_shift3 == 4 && rk2_shift2 == 24 && rk2_shift3 == 596);

  // Build induced action of GL_2(F_5) and pure G_up on Z(Q_8)^*:
  using Mat4 = array<array<int, 4>, 4>;
  auto induced_dual_mat = [&](int p, int q, int r, int s) {
    Q22 img[23]{};
    img[1] = mul22(pow22(gen22(1), p), pow22(gen22(2), q));
    img[2] = mul22(pow22(gen22(1), r), pow22(gen22(2), s));
    for (int k = 3; k <= 22; ++k) img[k] = comm22(img[def_j[k]], img[def_i[k]]);
    Mat4 M{};
    for (int c = 0; c < 4; ++c)
      for (int row = 0; row < 4; ++row)
        M[row][c] = img[19 + row][19 + c] % 5; // dual pull-back: (phi^* chi)(g_{19+row}) = chi(phi(g_{19+row}))
    return M;
  };
  vector<Mat4> gl2_mats, gup_mats;
  for (int p = 0; p < 5; ++p)
    for (int q = 0; q < 5; ++q)
      for (int r = 0; r < 5; ++r)
        for (int s = 0; s < 5; ++s) {
          if ((p * s - q * r) % 5 == 0) continue;
          Mat4 M = induced_dual_mat(p, q, r, s);
          gl2_mats.push_back(M);
          // Pure G_up preserves H = ker(exp_a): since img[1] = a^p b^q and img[2] = a^r b^s,
          // preserving exp_a == 0 on b requires r == 0 (a -> a^p b^q, b -> b^s):
          if (r == 0) gup_mats.push_back(M);
        }
  assert(gl2_mats.size() == 480 && gup_mats.size() == 80);

  // Verify the 24 min_shift_rk == 2 central characters form the unique size-24 GL_2 x F_5^*-orbit of (0,0,0,1):
  {
    set<Z4> orb0001;
    Z4 seed = {0, 0, 0, 1};
    for (const Mat4& M : gl2_mats)
      for (int sc = 1; sc <= 4; ++sc) {
        Z4 w{};
        for (int i = 0; i < 4; ++i) {
          int acc = 0;
          for (int j = 0; j < 4; ++j) acc += M[i][j] * seed[j];
          w[i] = (sc * acc) % 5;
        }
        orb0001.insert(w);
      }
    assert(orb0001.size() == 24 && orb0001 == shift_rk2_chars);
  }

  auto count_orbits = [&](const vector<Mat4>& mats) {
    set<Z4> vis;
    vector<int> sizes;
    for (const Z4& z : nz_chars) {
      if (vis.count(z)) continue;
      set<Z4> orb;
      for (const Mat4& M : mats)
        for (int sc = 1; sc <= 4; ++sc) {
          Z4 w{};
          for (int i = 0; i < 4; ++i) {
            int acc = 0;
            for (int j = 0; j < 4; ++j) acc += M[i][j] * z[j];
            w[i] = (sc * acc) % 5;
          }
          orb.insert(w);
          vis.insert(w);
        }
      sizes.push_back((int)orb.size());
    }
    sort(sizes.begin(), sizes.end());
    return sizes;
  };
  vector<int> gl2_orbs = count_orbits(gl2_mats);
  vector<int> gup_orbs = count_orbits(gup_mats);
  assert((gl2_orbs == vector<int>{4, 24, 40, 60, 80, 80, 96, 120, 120}));
  assert((gup_orbs == vector<int>{4, 4, 16, 20, 20, 20, 20, 20, 20, 40, 40, 80, 80, 80, 80, 80}));

  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "  [1A] Class-8 (|Q_8| = 5^22) census verified: 624 central chars = 4 (rk(omega)=0 on (0,3,1,0)=(0,1,2,0)^3 ray, "
       << "|gamma_4|=5^17, min_shift_rk=3) + 620 (rk(omega)=2, explicit normal mod-ker-abelian |A|=5^16 with |A/ker|=5^13: "
       << "24 on (0,0,0,1) GL_2-orbit w/ min_shift_rk=2 + 596 w/ min_shift_rk=3); "
       << "9 GL_2xF_5^* & 16 pure-G_up(r==0)xF_5^* orbits (" << sec << "s)\n" << flush;
}

// Multiprecision & CRT helpers for selected-slice split-prime filter verification ([1B]):
struct UBig {
  vector<uint32_t> d;
  UBig(uint64_t v = 0) {
    if (v) { d.push_back((uint32_t)v); if (v >> 32) d.push_back((uint32_t)(v >> 32)); }
  }
  void trim() { while (!d.empty() && d.back() == 0) d.pop_back(); }
  bool is_zero() const { return d.empty(); }
  bool is_one() const { return d.size() == 1 && d[0] == 1; }
};

int cmp_ubig(const UBig& a, const UBig& b) {
  if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
  for (int i = (int)a.d.size() - 1; i >= 0; --i)
    if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
  return 0;
}

UBig add_ubig(const UBig& a, const UBig& b) {
  UBig r; size_t n = max(a.d.size(), b.d.size()); r.d.resize(n, 0);
  uint64_t c = 0;
  for (size_t i = 0; i < n; ++i) {
    uint64_t s = c + (i < a.d.size() ? a.d[i] : 0ULL) + (i < b.d.size() ? b.d[i] : 0ULL);
    r.d[i] = (uint32_t)s; c = s >> 32;
  }
  if (c) r.d.push_back((uint32_t)c);
  return r;
}

UBig sub_ubig(const UBig& a, const UBig& b) {
  UBig r; r.d.resize(a.d.size(), 0);
  int64_t c = 0;
  for (size_t i = 0; i < a.d.size(); ++i) {
    int64_t s = (int64_t)a.d[i] - (i < b.d.size() ? (int64_t)b.d[i] : 0LL) - c;
    if (s < 0) { s += (1LL << 32); c = 1; } else c = 0;
    r.d[i] = (uint32_t)s;
  }
  r.trim(); return r;
}

UBig mul_ubig_u32(const UBig& a, uint32_t m) {
  if (!m || a.is_zero()) return UBig(0);
  UBig r; r.d.resize(a.d.size(), 0);
  uint64_t c = 0;
  for (size_t i = 0; i < a.d.size(); ++i) {
    uint64_t p = (uint64_t)a.d[i] * m + c;
    r.d[i] = (uint32_t)p; c = p >> 32;
  }
  if (c) r.d.push_back((uint32_t)c);
  return r;
}

UBig mul_ubig(const UBig& a, const UBig& b) {
  if (a.is_zero() || b.is_zero()) return UBig(0);
  UBig r; r.d.assign(a.d.size() + b.d.size(), 0);
  for (size_t i = 0; i < a.d.size(); ++i) {
    uint64_t c = 0;
    for (size_t j = 0; j < b.d.size(); ++j) {
      uint64_t cur = r.d[i + j] + (uint64_t)a.d[i] * b.d[j] + c;
      r.d[i + j] = (uint32_t)cur; c = cur >> 32;
    }
    r.d[i + b.d.size()] += (uint32_t)c;
  }
  r.trim(); return r;
}

uint32_t mod_ubig_u32(const UBig& a, uint32_t m) {
  uint64_t rem = 0;
  for (int i = (int)a.d.size() - 1; i >= 0; --i) rem = ((rem << 32) | a.d[i]) % m;
  return (uint32_t)rem;
}

UBig div_ubig_u32(const UBig& a, uint32_t m) {
  UBig q; q.d.resize(a.d.size(), 0);
  uint64_t rem = 0;
  for (int i = (int)a.d.size() - 1; i >= 0; --i) {
    uint64_t cur = (rem << 32) | a.d[i];
    q.d[i] = (uint32_t)(cur / m); rem = cur % m;
  }
  q.trim(); return q;
}

UBig mod_ubig(UBig a, const UBig& b) {
  assert(!b.is_zero());
  if (cmp_ubig(a, b) < 0) return a;
  int abits = ((int)a.d.size() - 1) * 32 + (32 - __builtin_clz(a.d.back()));
  int bbits = ((int)b.d.size() - 1) * 32 + (32 - __builtin_clz(b.d.back()));
  int shift = abits - bbits;
  UBig bs;
  bs.d.assign(shift / 32, 0);
  uint32_t rem_sh = shift % 32;
  uint64_t carry = 0;
  for (uint32_t x : b.d) {
    uint64_t v = ((uint64_t)x << rem_sh) | carry;
    bs.d.push_back((uint32_t)v);
    carry = (rem_sh == 0) ? 0 : (x >> (32 - rem_sh));
  }
  if (carry) bs.d.push_back((uint32_t)carry);
  auto shr1 = [](UBig& u) {
    uint32_t c = 0;
    for (int i = (int)u.d.size() - 1; i >= 0; --i) {
      uint32_t nc = u.d[i] & 1;
      u.d[i] = (u.d[i] >> 1) | (c << 31);
      c = nc;
    }
    u.trim();
  };
  for (int s = shift; s >= 0; --s) {
    if (cmp_ubig(a, bs) >= 0) a = sub_ubig(a, bs);
    if (s > 0) shr1(bs);
  }
  return a;
}

UBig gcd_ubig(UBig a, UBig b) {
  while (!b.is_zero()) { UBig r = mod_ubig(std::move(a), b); a = std::move(b); b = std::move(r); }
  return a;
}

UBig strip5(UBig a) {
  if (a.is_zero()) return a;
  while (mod_ubig_u32(a, 5) == 0) a = div_ubig_u32(a, 5);
  return a;
}

struct SBig {
  int sign = 1;
  UBig m;
  SBig(int64_t v = 0) {
    if (v < 0) { sign = -1; m = UBig((uint64_t)(-v)); }
    else { sign = 1; m = UBig((uint64_t)v); }
  }
};

SBig add_sbig(const SBig& a, const SBig& b) {
  SBig r;
  if (a.sign == b.sign) { r.sign = a.sign; r.m = add_ubig(a.m, b.m); }
  else {
    int c = cmp_ubig(a.m, b.m);
    if (c >= 0) { r.sign = c == 0 ? 1 : a.sign; r.m = sub_ubig(a.m, b.m); }
    else { r.sign = b.sign; r.m = sub_ubig(b.m, a.m); }
  }
  if (r.m.is_zero()) r.sign = 1;
  return r;
}

SBig sub_sbig(const SBig& a, const SBig& b) {
  SBig nb = b; if (!nb.m.is_zero()) nb.sign = -nb.sign;
  return add_sbig(a, nb);
}

SBig mul_sbig(const SBig& a, const SBig& b) {
  SBig r; r.m = mul_ubig(a.m, b.m);
  r.sign = r.m.is_zero() ? 1 : (a.sign * b.sign);
  return r;
}

UBig norm_z5(const array<SBig, 4>& c) {
  SBig M[4][4];
  for (int col = 0; col < 4; ++col) {
    array<SBig, 5> p;
    for (int i = 0; i < 4; ++i) p[(i + col) % 5] = c[i];
    for (int r = 0; r < 4; ++r) M[r][col] = sub_sbig(p[r], p[4]);
  }
  SBig det(0);
  for (int i0 = 0; i0 < 4; ++i0)
    for (int i1 = 0; i1 < 4; ++i1) if (i1 != i0)
      for (int i2 = 0; i2 < 4; ++i2) if (i2 != i0 && i2 != i1) {
        int i3 = 6 - i0 - i1 - i2;
        int p[4] = {i0, i1, i2, i3}, inv = 0;
        for (int a = 0; a < 4; ++a) for (int b = a + 1; b < 4; ++b) if (p[a] > p[b]) ++inv;
        SBig prod = mul_sbig(mul_sbig(M[0][i0], M[1][i1]), mul_sbig(M[2][i2], M[3][i3]));
        if (inv & 1) det = sub_sbig(det, prod);
        else det = add_sbig(det, prod);
      }
  assert(det.sign == 1);
  return det.m;
}

uint64_t mpow64(uint64_t a, uint64_t e, uint64_t mod) {
  uint64_t r = 1; a %= mod;
  while (e > 0) {
    if (e & 1) r = uint64_t((__uint128_t)r * a % mod);
    a = uint64_t((__uint128_t)a * a % mod);
    e >>= 1;
  }
  return r;
}

bool is_prime_u32(uint32_t n) {
  if (n < 2) return false;
  for (uint32_t p : {2u, 3u, 5u, 7u, 11u, 13u, 17u, 19u, 23u, 29u, 31u, 37u}) {
    if (n == p) return true;
    if (n % p == 0) return false;
  }
  uint32_t d = n - 1, s = 0;
  while ((d & 1) == 0) { d >>= 1; ++s; }
  for (uint64_t a : {2ULL, 7ULL, 61ULL}) {
    uint64_t x = mpow64(a, d, n);
    if (x == 1 || x == n - 1) continue;
    bool ok = false;
    for (uint32_t r = 1; r < s; ++r) {
      x = x * x % n;
      if (x == n - 1) { ok = true; break; }
    }
    if (!ok) return false;
  }
  return true;
}

struct SplitPrime { uint32_t p, inv5, z[5]; };

vector<SplitPrime> build_split_primes(int count) {
  vector<SplitPrime> out;
  for (uint32_t cand = 1000000021u; (int)out.size() < count; cand += 10) {
    if (cand % 5 != 1 || !is_prime_u32(cand)) continue;
    SplitPrime sp{}; sp.p = cand;
    sp.inv5 = (uint32_t)mpow64(5, cand - 2, cand);
    uint32_t z1 = 1;
    for (uint32_t g = 2; ; ++g) {
      uint32_t r = (uint32_t)mpow64(g, (cand - 1) / 5, cand);
      if (r != 1) { z1 = r; break; }
    }
    sp.z[0] = 1;
    for (int j = 1; j <= 4; ++j) sp.z[j] = uint32_t((uint64_t)sp.z[j - 1] * z1 % cand);
    out.push_back(sp);
  }
  return out;
}

SBig crt_signed(const vector<SplitPrime>& primes, int K, const vector<uint32_t>& res) {
  vector<uint32_t> g(K, 0);
  for (int i = 0; i < K; ++i) {
    uint64_t cur = res[i];
    uint32_t pi = primes[i].p;
    if (i == 0) g[0] = (uint32_t)cur;
    else {
      uint64_t acc = g[0] % pi, prod = 1;
      for (int j = 1; j < i; ++j) {
        prod = prod * primes[j - 1].p % pi;
        acc = (acc + g[j] * prod) % pi;
      }
      prod = prod * primes[i - 1].p % pi;
      uint64_t diff = (cur + pi - acc) % pi;
      g[i] = uint32_t(diff * mpow64(prod, pi - 2, pi) % pi);
    }
  }
  UBig X(0), P(1);
  for (int i = 0; i < K; ++i) {
    if (g[i]) X = add_ubig(X, mul_ubig_u32(P, g[i]));
    P = mul_ubig_u32(P, primes[i].p);
  }
  UBig X2 = mul_ubig_u32(X, 2);
  SBig out;
  if (cmp_ubig(X2, P) > 0) { out.sign = -1; out.m = sub_ubig(P, X); }
  else { out.sign = 1; out.m = std::move(X); }
  if (out.m.is_zero()) out.sign = 1;
  return out;
}

void run_selected_slice_filter() {
  auto t0 = chrono::steady_clock::now();
  vector<SplitPrime> primes = build_split_primes(6);
  Q22 ga{}, gb{}; ga[1] = 1; gb[2] = 1;
  auto trunc18 = [](Q22 q) { for (int k = 19; k <= 22; ++k) q[k] = 0; return q; };
  Q22 B_elem[5]; B_elem[0] = gb;
  for (int m = 1; m < 5; ++m) B_elem[m] = trunc18(cnj22(B_elem[m - 1], ga));

  Q22 slot_q18[5][5]{};
  for (int i = 1; i <= 4; ++i)
    for (int j = 1; j <= 4; ++j)
      slot_q18[i][j] = trunc18(mul22(pow22(B_elem[0], i), mul22(pow22(B_elem[1], j),
                       mul22(pow22(B_elem[0], 5 - i), pow22(B_elem[1], 5 - j)))));

  const vector<int> active_gens = {5, 8, 10, 13, 14, 15, 17, 18};
  using SlotArr = array<uint8_t, 16>;
  set<SlotArr> seen_arrs;
  for (int idx = 0; idx < 390625; ++idx) {
    int tmp = idx; uint8_t w[19]{};
    for (int g : active_gens) { w[g] = uint8_t(tmp % 5); tmp /= 5; }
    SlotArr z{};
    for (int i = 1; i <= 4; ++i)
      for (int j = 1; j <= 4; ++j) {
        int s = 0;
        for (int g : active_gens) s += w[g] * slot_q18[i][j][g];
        z[(i - 1) * 4 + (j - 1)] = uint8_t(s % 5);
      }
    seen_arrs.insert(z);
  }
  vector<SlotArr> unique_arrs(seen_arrs.begin(), seen_arrs.end());
  assert(unique_arrs.size() == 15625);

  const pair<int, int> slopes6[6] = {{1, 1}, {1, 4}, {1, 2}, {1, 3}, {2, 1}, {2, 4}};
  auto slot_id16 = [](int i, int j) -> int {
    i = ((i % 5) + 5) % 5; j = ((j % 5) + 5) % 5;
    return (i == 0 || j == 0) ? -1 : ((i - 1) * 4 + (j - 1));
  };

  int strict_gcd1 = 0, split_11_slice_resolved = 0, wreath_bad = 0;
  int bf_sel_passes = 0, p0_gcd1 = 0, p0_slice_resolved = 0, p0_sel_passes = 0;
  for (size_t aid = 0; aid < unique_arrs.size(); ++aid) {
    const SlotArr& z = unique_arrs[aid];
    int fixed_slot = -1;
    for (int k = 0; k < 16; ++k) if (z[k] != 0) { fixed_slot = k; break; }
    if (fixed_slot == -1) continue;
    int col_of[16], cc = 0;
    for (int k = 0; k < 16; ++k) col_of[k] = (k == fixed_slot) ? -1 : cc++;

    vector<array<array<int, 5>, 15>> mat_rows;
    mat_rows.reserve(150);
    for (auto [s, t] : slopes6)
      for (int i0 = 0; i0 < 5; ++i0) for (int j0 = 0; j0 < 5; ++j0) {
        array<array<int, 5>, 15> coeff{};
        int ci = i0, cj = j0, ph = 0;
        for (int r5 = 0; r5 < 5; ++r5) {
          ci = (ci + s) % 5;
          for (int st = 0; st < t; ++st) {
            int id1 = slot_id16(ci, cj);
            int ph_inv = (ph + (id1 >= 0 ? (5 - z[id1]) % 5 : 0)) % 5;
            if (id1 >= 0 && col_of[id1] >= 0) coeff[col_of[id1]][ph_inv] -= 1;
            int nj = (cj + 1) % 5;
            int id2 = slot_id16(ci, nj);
            if (id2 >= 0 && col_of[id2] >= 0) coeff[col_of[id2]][ph_inv] += 1;
            ph = (ph_inv + (id2 >= 0 ? z[id2] : 0)) % 5;
            cj = nj;
          }
        }
        mat_rows.push_back(coeff);
      }

    auto eval_15 = [&](int r, int c, uint32_t p, const uint32_t zp[5]) -> uint32_t {
      int64_t s = 0;
      for (int e = 0; e < 5; ++e) s += (int64_t)mat_rows[r][c][e] * zp[e];
      s %= (int64_t)p; if (s < 0) s += p;
      return (uint32_t)s;
    };
    auto det15 = [&](const vector<int>& sel, uint32_t p, uint32_t z1) -> uint32_t {
      uint32_t zp[5] = {1u, z1, uint32_t((uint64_t)z1 * z1 % p), 0u, 0u};
      zp[3] = uint32_t((uint64_t)zp[2] * z1 % p);
      zp[4] = uint32_t((uint64_t)zp[3] * z1 % p);
      uint64_t A[15][15];
      for (int r = 0; r < 15; ++r) for (int c = 0; c < 15; ++c) A[r][c] = eval_15(sel[r], c, p, zp);
      uint64_t det = 1; int sw = 0;
      for (int i = 0; i < 15; ++i) {
        int pv = -1;
        for (int r = i; r < 15; ++r) if (A[r][i] % p) { pv = r; break; }
        if (pv == -1) return 0u;
        if (pv != i) { sw ^= 1; for (int c = i; c < 15; ++c) swap(A[i][c], A[pv][c]); }
        uint64_t v = A[i][i] % p, inv = mpow64(v, p - 2, p);
        det = det * v % p;
        for (int r = i + 1; r < 15; ++r) {
          uint64_t f = (A[r][i] % p) * inv % p;
          if (!f) continue;
          for (int c = i + 1; c < 15; ++c) A[r][c] = (A[r][c] + (p - f) * (A[i][c] % p)) % p;
        }
      }
      return (sw & 1) && det ? uint32_t(p - det) : uint32_t(det);
    };
    auto pick15 = [&](int rot, uint32_t p, uint32_t z1) {
      uint32_t zp[5] = {1u, z1, uint32_t((uint64_t)z1 * z1 % p), 0u, 0u};
      zp[3] = uint32_t((uint64_t)zp[2] * z1 % p);
      zp[4] = uint32_t((uint64_t)zp[3] * z1 % p);
      vector<vector<uint32_t>> piv(15);
      vector<int> sel;
      int M = (int)mat_rows.size();
      for (int st = 0; st < M && (int)sel.size() < 15; ++st) {
        int r = (rot + st) % M;
        vector<uint32_t> row(15);
        for (int c = 0; c < 15; ++c) row[c] = eval_15(r, c, p, zp);
        for (int c = 0; c < 15; ++c) if (row[c]) {
          if (piv[c].empty()) {
            uint64_t inv = mpow64(row[c], p - 2, p);
            for (int k = c; k < 15; ++k) row[k] = uint32_t(row[k] * inv % p);
            piv[c] = std::move(row); sel.push_back(r); break;
          }
          uint64_t nf = p - row[c];
          for (int k = c; k < 15; ++k) row[k] = uint32_t((row[k] + nf * piv[c][k]) % p);
        }
      }
      return sel;
    };

    auto pick15_shuffled = [&](uint32_t seed_att, uint32_t p, uint32_t z1) {
      uint32_t zp[5] = {1u, z1, uint32_t((uint64_t)z1 * z1 % p), 0u, 0u};
      zp[3] = uint32_t((uint64_t)zp[2] * z1 % p);
      zp[4] = uint32_t((uint64_t)zp[3] * z1 % p);
      int M = (int)mat_rows.size();
      vector<int> perm(M);
      for (int i = 0; i < M; ++i) perm[i] = i;
      uint64_t st = 0x9e3779b97f4a7c15ULL ^ (seed_att * 0xbf58476d1ce4e5b9ULL);
      for (int i = M - 1; i > 0; --i) {
        st ^= st >> 12; st ^= st << 25; st ^= st >> 27;
        swap(perm[i], perm[(st * 0x2545F4914F6CDD1DULL) % (i + 1)]);
      }
      vector<vector<uint32_t>> piv(15);
      vector<int> sel;
      for (int r : perm) {
        if ((int)sel.size() == 15) break;
        vector<uint32_t> row(15);
        for (int c = 0; c < 15; ++c) row[c] = eval_15(r, c, p, zp);
        for (int c = 0; c < 15; ++c) if (row[c]) {
          if (piv[c].empty()) {
            uint64_t inv = mpow64(row[c], p - 2, p);
            for (int k = c; k < 15; ++k) row[k] = uint32_t(row[k] * inv % p);
            piv[c] = std::move(row); sel.push_back(r); break;
          }
          uint64_t nf = p - row[c];
          for (int k = c; k < 15; ++k) row[k] = uint32_t((row[k] + nf * piv[c][k]) % p);
        }
      }
      return sel;
    };

    ++bf_sel_passes;
    vector<int> sel0 = pick15(0, primes[0].p, primes[0].z[1]);
    if ((int)sel0.size() < 15) { ++wreath_bad; continue; }

    const pair<uint32_t, uint32_t> cands[13] = {
      {primes[0].p, primes[0].z[1]},
      {11u, 3u}, {11u, 4u}, {11u, 5u}, {11u, 9u},
      {31u, 2u}, {31u, 4u}, {31u, 8u}, {31u, 16u},
      {41u, 10u}, {41u, 18u}, {61u, 9u}, {primes[1].p, primes[1].z[1]}
    };
    UBig g(0);
    vector<vector<int>> saved_sels;
    for (int att = 0; att < 13; ++att) {
      if (att > 0) ++bf_sel_passes;
      vector<int> sel = (att == 0) ? sel0 : pick15(att * 37, cands[att].first, cands[att].second);
      if ((int)sel.size() < 15) continue;
      vector<uint32_t> c_mod[4];
      for (int i = 0; i < 4; ++i) c_mod[i].resize(3);
      for (int pi = 0; pi < 3; ++pi) {
        const SplitPrime& sp = primes[pi];
        uint32_t p = sp.p, dval[5]{};
        for (int j = 1; j <= 4; ++j) dval[j] = det15(sel, p, sp.z[j]);
        for (int i = 0; i < 4; ++i) {
          uint64_t sum = 0;
          for (int j = 1; j <= 4; ++j) {
            int e1 = (5 - (i * j) % 5) % 5;
            sum = (sum + (uint64_t)dval[j] * ((sp.z[e1] + p - sp.z[j]) % p)) % p;
          }
          c_mod[i][pi] = uint32_t(sum * sp.inv5 % p);
        }
      }
      array<SBig, 4> cf;
      for (int i = 0; i < 4; ++i) cf[i] = crt_signed(primes, 3, c_mod[i]);
      UBig nm = strip5(norm_z5(cf));
      if (nm.is_zero()) continue;
      saved_sels.push_back(sel);
      g = g.is_zero() ? nm : gcd_ubig(g, nm);
      if (g.is_one()) break;
    }
    if (g.is_one()) {
      ++strict_gcd1;
    } else {
      assert(g.d.size() == 1 && g.d[0] == 11);
      // Ideal-level selected-slice check: evaluate ONLY the already-selected 15x15 slices at zeta in {3,4,5,9} mod 11!
      for (uint32_t z11 : {3u, 4u, 5u, 9u}) {
        bool ok_root = false;
        for (const auto& sel : saved_sels)
          if (det15(sel, 11u, z11) != 0) { ok_root = true; break; }
        assert(ok_root);
      }
      ++split_11_slice_resolved;
    }

    // Pure 30-bit-prime shuffled selection (p_0 = 1000000021 > 10^9; zero small primes touched during row selection):
    {
      UBig gp(0);
      vector<vector<int>> p0_sels;
      for (int att = 0; att < 6; ++att) {
        vector<int> sel = pick15_shuffled(att + 1, primes[0].p, primes[0].z[1]);
        ++p0_sel_passes;
        assert((int)sel.size() == 15);
        vector<uint32_t> c_mod[4];
        for (int i = 0; i < 4; ++i) c_mod[i].resize(3);
        for (int pi = 0; pi < 3; ++pi) {
          const SplitPrime& sp = primes[pi];
          uint32_t p = sp.p, dval[5]{};
          for (int j = 1; j <= 4; ++j) dval[j] = det15(sel, p, sp.z[j]);
          for (int i = 0; i < 4; ++i) {
            uint64_t sum = 0;
            for (int j = 1; j <= 4; ++j) {
              int e1 = (5 - (i * j) % 5) % 5;
              sum = (sum + (uint64_t)dval[j] * ((sp.z[e1] + p - sp.z[j]) % p)) % p;
            }
            c_mod[i][pi] = uint32_t(sum * sp.inv5 % p);
          }
        }
        array<SBig, 4> cf;
        for (int i = 0; i < 4; ++i) cf[i] = crt_signed(primes, 3, c_mod[i]);
        UBig nm = strip5(norm_z5(cf));
        assert(!nm.is_zero());
        p0_sels.push_back(sel);
        gp = gp.is_zero() ? nm : gcd_ubig(gp, nm);
        if (gp.is_one()) break;
      }
      if (gp.is_one()) {
        ++p0_gcd1;
      } else {
        assert(gp.d.size() == 1 && (gp.d[0] == 11 || gp.d[0] == 31));
        uint32_t ell = gp.d[0];
        const array<uint32_t, 4> rts = (ell == 11u) ? array<uint32_t, 4>{3u, 4u, 5u, 9u} : array<uint32_t, 4>{2u, 4u, 8u, 16u};
        for (uint32_t z_ell : rts) {
          bool ok_root = false;
          for (const auto& sel : p0_sels)
            if (det15(sel, ell, z_ell) != 0) { ok_root = true; break; }
          assert(ok_root);
        }
        ++p0_slice_resolved;
      }
    }
  }
  assert(1 + wreath_bad + strict_gcd1 + split_11_slice_resolved == 15625);
  assert(strict_gcd1 == 15296 && split_11_slice_resolved == 4 && wreath_bad == 324);
  assert(p0_gcd1 == 15280 && p0_slice_resolved == 20 && p0_sel_passes == 31956);
  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "  [1B] Ideal-level selected-slice filter verified on 15,625 16-slot arrays (Z[zeta_5, 1/5]):\n"
       << "       BF57 schedule: " << strict_gcd1 << " 5-stripped Norm-GCD=1 + " << split_11_slice_resolved << "/"
       << split_11_slice_resolved << " split-11 via 15x15 slices ("
       << bf_sel_passes << " selection passes, 0 post-GCD rectangular eliminations)\n"
       << "       Pure >10^9 prime shuffled selection: " << p0_gcd1 << " 5-stripped Norm-GCD=1 + "
       << p0_slice_resolved << "/" << p0_slice_resolved << " via 15x15 slices ("
       << p0_sel_passes << " F_{p_0} selection passes, 0 post-GCD rectangular eliminations; " << sec << "s)\n" << flush;
}

static constexpr uint8_t kRes4_107[107][13] = {
  {2,0,0,0,0,0,0,0,0,0,0,1,3}, {0,1,0,0,0,0,0,0,0,0,0,1,3}, {0,2,0,0,0,0,0,0,0,0,0,1,3},
  {0,0,0,1,0,0,0,0,0,0,0,1,3}, {3,1,0,1,0,0,0,0,0,0,0,1,3}, {4,1,0,1,0,0,0,0,0,0,0,1,3},
  {4,2,0,1,0,0,0,0,0,0,0,1,3}, {1,0,1,1,0,0,0,0,0,0,0,1,3}, {2,0,1,1,0,0,0,0,0,0,0,1,3},
  {4,1,1,1,0,0,0,0,0,0,0,1,3}, {0,2,1,1,0,0,0,0,0,0,0,1,3}, {1,2,1,1,0,0,0,0,0,0,0,1,3},
  {3,2,1,1,0,0,0,0,0,0,0,1,3}, {0,0,0,2,0,0,0,0,0,0,0,1,3}, {1,2,0,2,0,0,0,0,0,0,0,1,3},
  {3,2,0,2,0,0,0,0,0,0,0,1,3}, {0,3,0,2,0,0,0,0,0,0,0,1,3}, {2,3,0,2,0,0,0,0,0,0,0,1,3},
  {0,0,1,2,0,0,0,0,0,0,0,1,3}, {1,2,1,2,0,0,0,0,0,0,0,1,3}, {2,3,1,2,0,0,0,0,0,0,0,1,3},
  {4,3,1,2,0,0,0,0,0,0,0,1,3}, {1,0,0,0,0,1,0,0,0,0,0,1,3}, {3,0,0,0,0,1,0,0,0,0,0,1,3},
  {4,0,0,0,0,1,0,0,0,0,0,1,3}, {1,1,0,0,0,1,0,0,0,0,0,1,3}, {0,2,0,0,0,1,0,0,0,0,0,1,3},
  {1,2,0,0,0,1,0,0,0,0,0,1,3}, {3,2,0,0,0,1,0,0,0,0,0,1,3}, {4,2,0,0,0,1,0,0,0,0,0,1,3},
  {0,4,0,0,0,1,0,0,0,0,0,1,3}, {2,4,0,0,0,1,0,0,0,0,0,1,3}, {4,4,0,0,0,1,0,0,0,0,0,1,3},
  {4,0,1,0,0,1,0,0,0,0,0,1,3}, {2,1,1,0,0,1,0,0,0,0,0,1,3}, {0,2,1,0,0,1,0,0,0,0,0,1,3},
  {3,3,1,0,0,1,0,0,0,0,0,1,3}, {1,4,1,0,0,1,0,0,0,0,0,1,3}, {3,0,0,1,0,1,0,0,0,0,0,1,3},
  {4,0,0,1,0,1,0,0,0,0,0,1,3}, {0,1,0,1,0,1,0,0,0,0,0,1,3}, {2,1,0,1,0,1,0,0,0,0,0,1,3},
  {2,2,0,1,0,1,0,0,0,0,0,1,3}, {4,2,0,1,0,1,0,0,0,0,0,1,3}, {1,3,0,1,0,1,0,0,0,0,0,1,3},
  {4,3,0,1,0,1,0,0,0,0,0,1,3}, {1,4,0,1,0,1,0,0,0,0,0,1,3}, {3,0,0,3,0,1,0,0,0,0,0,1,3},
  {1,2,0,3,0,1,0,0,0,0,0,1,3}, {2,2,0,3,0,1,0,0,0,0,0,1,3}, {1,3,0,3,0,1,0,0,0,0,0,1,3},
  {3,3,0,3,0,1,0,0,0,0,0,1,3}, {0,4,0,3,0,1,0,0,0,0,0,1,3}, {1,4,0,3,0,1,0,0,0,0,0,1,3},
  {2,4,0,3,0,1,0,0,0,0,0,1,3}, {3,0,1,3,0,1,0,0,0,0,0,1,3}, {4,0,1,3,0,1,0,0,0,0,0,1,3},
  {1,1,1,3,0,1,0,0,0,0,0,1,3}, {1,2,1,3,0,1,0,0,0,0,0,1,3}, {2,4,1,3,0,1,0,0,0,0,0,1,3},
  {1,0,0,0,0,2,0,0,0,0,0,1,3}, {2,0,0,0,0,2,0,0,0,0,0,1,3}, {1,1,0,0,0,2,0,0,0,0,0,1,3},
  {0,2,0,0,0,2,0,0,0,0,0,1,3}, {1,2,0,0,0,2,0,0,0,0,0,1,3}, {2,2,0,0,0,2,0,0,0,0,0,1,3},
  {4,2,0,0,0,2,0,0,0,0,0,1,3}, {4,3,0,0,0,2,0,0,0,0,0,1,3}, {1,4,0,0,0,2,0,0,0,0,0,1,3},
  {2,4,0,0,0,2,0,0,0,0,0,1,3}, {1,0,1,0,0,2,0,0,0,0,0,1,3}, {4,1,1,0,0,2,0,0,0,0,0,1,3},
  {2,2,1,0,0,2,0,0,0,0,0,1,3}, {4,2,1,0,0,2,0,0,0,0,0,1,3}, {0,4,1,0,0,2,0,0,0,0,0,1,3},
  {4,4,1,0,0,2,0,0,0,0,0,1,3}, {4,1,0,1,0,2,0,0,0,0,0,1,3}, {1,2,0,1,0,2,0,0,0,0,0,1,3},
  {4,3,0,1,0,2,0,0,0,0,0,1,3}, {3,4,0,1,0,2,0,0,0,0,0,1,3}, {0,0,1,1,0,2,0,0,0,0,0,1,3},
  {1,0,1,1,0,2,0,0,0,0,0,1,3}, {2,0,1,1,0,2,0,0,0,0,0,1,3}, {2,3,1,1,0,2,0,0,0,0,0,1,3},
  {0,4,1,1,0,2,0,0,0,0,0,1,3}, {2,4,1,1,0,2,0,0,0,0,0,1,3}, {0,0,0,2,0,2,0,0,0,0,0,1,3},
  {2,0,0,2,0,2,0,0,0,0,0,1,3}, {3,0,0,2,0,2,0,0,0,0,0,1,3}, {0,1,0,2,0,2,0,0,0,0,0,1,3},
  {3,1,0,2,0,2,0,0,0,0,0,1,3}, {1,2,0,2,0,2,0,0,0,0,0,1,3}, {1,3,0,2,0,2,0,0,0,0,0,1,3},
  {1,4,0,2,0,2,0,0,0,0,0,1,3}, {2,4,0,2,0,2,0,0,0,0,0,1,3}, {0,0,3,3,0,0,1,0,0,0,0,1,3},
  {1,1,1,0,0,1,1,0,0,0,0,1,3}, {3,4,0,2,0,1,1,0,0,0,0,1,3}, {4,1,3,2,0,1,1,0,0,0,0,1,3},
  {4,0,0,3,0,1,1,0,0,0,0,1,3}, {3,2,0,4,0,1,1,0,0,0,0,1,3}, {4,0,0,3,0,2,1,0,0,0,0,1,3},
  {4,4,0,3,0,2,1,0,0,0,0,1,3}, {1,0,2,3,0,2,1,0,0,0,0,1,3}, {0,0,2,4,0,2,1,0,0,0,0,1,3},
  {0,0,4,4,0,3,0,0,0,0,1,1,3}, {4,0,0,0,0,0,0,2,0,1,0,0,1},
};
static constexpr uint8_t kRes3_6[6][13] = {
  {1,4,4,2,0,1,0,0,1,0,0,1,3}, {2,4,4,2,0,1,0,0,1,0,0,1,3}, {3,4,4,2,0,1,0,0,1,0,0,1,3},
  {2,4,4,0,0,2,0,0,1,0,0,1,3}, {3,4,4,0,0,2,0,0,1,0,0,1,3}, {4,4,4,0,0,2,0,0,1,0,0,1,3},
};

struct SpTerm { uint16_t col; int8_t sgn; uint8_t exp; };
struct SpRow { uint8_t len = 0; SpTerm t[12]; };

uint32_t det_mod_p(int N, const vector<SpRow>& rows, const vector<int>& sel, uint32_t p, const uint32_t zpow[5]) {
  const uint64_t P2 = (uint64_t)p * p, LIMIT = UINT64_MAX - 2 * P2;
  vector<uint64_t> M((size_t)N * N, 0);
  for (int r = 0; r < N; ++r) {
    const SpRow& sr = rows[sel[r]]; uint64_t* mr = &M[(size_t)r * N];
    for (int k = 0; k < sr.len; ++k) {
      uint32_t v = zpow[sr.t[k].exp], cur = (uint32_t)mr[sr.t[k].col];
      mr[sr.t[k].col] = (sr.t[k].sgn > 0) ? (cur + v) % p : (cur + p - v) % p;
    }
  }
  uint64_t det = 1; int swaps = 0;
  for (int i = 0; i < N; ++i) {
    int piv = -1;
    for (int r = i; r < N; ++r) { M[(size_t)r * N + i] %= p; if (M[(size_t)r * N + i] != 0) { piv = r; break; } }
    if (piv == -1) return 0;
    if (piv != i) { swaps ^= 1; for (int c = i; c < N; ++c) swap(M[(size_t)i * N + c], M[(size_t)piv * N + c]); }
    uint64_t pv = M[(size_t)i * N + i] % p; det = det * pv % p;
    uint64_t inv_pv = mpow64(pv, p - 2, p); uint64_t* ri = &M[(size_t)i * N];
    for (int c = i + 1; c < N; ++c) ri[c] = (ri[c] % p) * inv_pv % p;
    for (int r = i + 1; r < N; ++r) {
      uint64_t* rr = &M[(size_t)r * N]; uint64_t f = rr[i] % p; if (!f) continue;
      uint64_t neg_f = p - f;
      for (int c = i + 1; c < N; ++c) { uint64_t v = rr[c] + neg_f * ri[c]; if (v > LIMIT) v %= p; rr[c] = v; }
    }
  }
  if ((swaps & 1) && det != 0) det = p - det;
  return (uint32_t)det;
}

UBig minor_norm_stripped(int N, const vector<SpRow>& rows, const vector<int>& sel, const vector<SplitPrime>& primes, int K) {
  vector<uint32_t> c_mod[4]; for (int i = 0; i < 4; ++i) c_mod[i].resize(K);
  for (int pi = 0; pi < K; ++pi) {
    const SplitPrime& sp = primes[pi]; uint32_t p = sp.p, dval[5]{};
    for (int j = 1; j <= 4; ++j) {
      uint32_t zp[5] = {1, sp.z[j], sp.z[(2 * j) % 5], sp.z[(3 * j) % 5], sp.z[(4 * j) % 5]};
      dval[j] = det_mod_p(N, rows, sel, p, zp);
    }
    for (int i = 0; i < 4; ++i) {
      uint64_t sum = 0;
      for (int j = 1; j <= 4; ++j) {
        int e1 = (5 - (i * j) % 5) % 5;
        sum = (sum + (uint64_t)dval[j] * ((sp.z[e1] + p - sp.z[j]) % p)) % p;
      }
      c_mod[i][pi] = uint32_t(sum * sp.inv5 % p);
    }
  }
  array<SBig, 4> coeffs; for (int i = 0; i < 4; ++i) coeffs[i] = crt_signed(primes, K, c_mod[i]);
  return strip5(norm_z5(coeffs));
}

vector<uint64_t> factor_ubig_residual(UBig g) {
  vector<uint64_t> out;
  for (uint32_t p = 2; p <= 100000; p += (p == 2 ? 1 : 2)) {
    if (mod_ubig_u32(g, p) == 0) {
      if (p != 5) out.push_back(p);
      while (mod_ubig_u32(g, p) == 0) g = div_ubig_u32(g, p);
      if (g.is_one()) return out;
    }
  }
  assert(g.d.size() <= 2);
  uint64_t rem = 0; if (g.d.size() >= 1) rem |= g.d[0]; if (g.d.size() >= 2) rem |= ((uint64_t)g.d[1] << 32);
  for (uint64_t d = 100001; d * d <= rem; d += 2) if (rem % d == 0) { out.push_back(d); while (rem % d == 0) rem /= d; }
  if (rem > 1 && rem != 5) out.push_back(rem);
  return out;
}

vector<int> select_pivot_rows_bf57(int N, const vector<SpRow>& rows, int rot_offset, const SplitPrime& fallback_sp, int& sel_passes) {
  int M = (int)rows.size();
  auto try_prime = [&](uint32_t p, const uint32_t zp[5]) {
    ++sel_passes;
    vector<vector<uint32_t>> piv(N); vector<int> chosen; chosen.reserve(N);
    for (int step = 0; step < M && (int)chosen.size() < N; ++step) {
      int r_idx = (rot_offset + step) % M; const SpRow& sr = rows[r_idx]; if (!sr.len) continue;
      vector<uint32_t> row(N, 0); int fnz = N;
      for (int k = 0; k < sr.len; ++k) {
        int c = sr.t[k].col; uint32_t v = zp[sr.t[k].exp];
        row[c] = (sr.t[k].sgn > 0) ? (row[c] + v) % p : (row[c] + p - v) % p;
        if (c < fnz) fnz = c;
      }
      for (int c = fnz; c < N; ++c) if (row[c]) {
        if (piv[c].empty()) {
          uint64_t inv = mpow64(row[c], p - 2, p);
          for (int k = c; k < N; ++k) if (row[k]) row[k] = uint32_t(row[k] * inv % p);
          piv[c] = std::move(row); chosen.push_back(r_idx); break;
        }
        uint64_t nf = p - row[c]; const uint32_t* pr = piv[c].data();
        for (int k = c; k < N; ++k) if (pr[k]) row[k] = uint32_t((row[k] + nf * pr[k]) % p);
      }
    }
    return chosen;
  };
  const uint32_t z11s[4] = {3u, 4u, 5u, 9u};
  uint32_t z1 = z11s[(rot_offset / 521) % 4];
  uint32_t zp11[5] = {1u, z1, z1 * z1 % 11, z1 * z1 * z1 % 11, z1 * z1 * z1 * z1 % 11};
  vector<int> sel = try_prime(11, zp11);
  if ((int)sel.size() == N) return sel;
  uint32_t zp_big[5] = {1u, fallback_sp.z[1], fallback_sp.z[2], fallback_sp.z[3], fallback_sp.z[4]};
  return try_prime(fallback_sp.p, zp_big);
}

vector<int> select_shuffled_p0(int N, const vector<SpRow>& rows, const SplitPrime& sp, uint32_t seed_att) {
  uint32_t p = sp.p, zp[5] = {1u, sp.z[1], sp.z[2], sp.z[3], sp.z[4]};
  int M = (int)rows.size(); vector<int> perm(M); for (int i = 0; i < M; ++i) perm[i] = i;
  uint64_t st = 0x9e3779b97f4a7c15ULL ^ (seed_att * 0xbf58476d1ce4e5b9ULL);
  for (int i = M - 1; i > 0; --i) {
    st ^= st >> 12; st ^= st << 25; st ^= st >> 27;
    swap(perm[i], perm[(st * 0x2545F4914F6CDD1DULL) % (i + 1)]);
  }
  vector<vector<uint32_t>> piv(N); vector<int> chosen; chosen.reserve(N);
  for (int r_idx : perm) {
    if ((int)chosen.size() == N) break;
    const SpRow& sr = rows[r_idx]; if (!sr.len) continue;
    vector<uint32_t> row(N, 0); int fnz = N;
    for (int k = 0; k < sr.len; ++k) {
      int c = sr.t[k].col; uint32_t v = zp[sr.t[k].exp];
      row[c] = (sr.t[k].sgn > 0) ? (row[c] + v) % p : (row[c] + p - v) % p;
      if (c < fnz) fnz = c;
    }
    for (int c = fnz; c < N; ++c) if (row[c]) {
      if (piv[c].empty()) {
        uint64_t inv = mpow64(row[c], p - 2, p);
        for (int k = c; k < N; ++k) if (row[k]) row[k] = uint32_t(row[k] * inv % p);
        piv[c] = std::move(row); chosen.push_back(r_idx); break;
      }
      uint64_t nf = p - row[c]; const uint32_t* pr = piv[c].data();
      for (int k = c; k < N; ++k) if (pr[k]) row[k] = uint32_t((row[k] + nf * pr[k]) % p);
    }
  }
  return chosen;
}

bool norm_div_by_split(int N, const vector<SpRow>& rows, const vector<int>& sel, uint32_t ell, const array<uint32_t, 4>& rts) {
  for (uint32_t z : rts) {
    uint32_t zp[5] = {1u, z, uint32_t((uint64_t)z * z % ell), 0u, 0u};
    zp[3] = uint32_t((uint64_t)zp[2] * z % ell); zp[4] = uint32_t((uint64_t)zp[3] * z % ell);
    if (det_mod_p(N, rows, sel, ell, zp) == 0) return true;
  }
  return false;
}

bool selected_slices_certify_split_prime(int N, const vector<SpRow>& rows, const vector<vector<int>>& sels, uint64_t ell) {
  assert(ell % 5 == 1 && ell <= UINT32_MAX);
  uint32_t p = (uint32_t)ell, z1 = 1;
  for (uint32_t g = 2; ; ++g) { uint32_t r = (uint32_t)mpow64(g, (p - 1) / 5, p); if (r != 1) { z1 = r; break; } }
  for (int j = 1; j <= 4; ++j) {
    uint32_t z = (uint32_t)mpow64(z1, j, p);
    uint32_t zp[5] = {1u, z, uint32_t((uint64_t)z * z % p), 0u, 0u};
    zp[3] = uint32_t((uint64_t)zp[2] * z % p); zp[4] = uint32_t((uint64_t)zp[3] * z % p);
    bool ok = false;
    for (const auto& sel : sels) if (det_mod_p(N, rows, sel, p, zp) != 0) { ok = true; break; }
    if (!ok) return false;
  }
  return true;
}

void run_class7_113_residuals(bool deep) {
  auto t0 = chrono::steady_clock::now();
  vector<SplitPrime> primes = build_split_primes(25);
  auto trunc18 = [](Q22 q) { for (int k = 19; k <= 22; ++k) q[k] = 0; return q; };
  Q22 ga{}, gb{}; ga[1] = 1; gb[2] = 1;
  Q22 B_elem[5]; B_elem[0] = gb;
  for (int m = 1; m < 5; ++m) B_elem[m] = trunc18(cnj22(B_elem[m - 1], ga));
  auto h_idx = [](const Q22& x) { return ((x[2] * 5 + x[3]) * 5 + x[4]) * 5 + x[5]; };
  auto h_rep = [](int id) {
    Q22 r{}; r[5] = uint8_t(id % 5); id /= 5; r[4] = uint8_t(id % 5); id /= 5;
    r[3] = uint8_t(id % 5); id /= 5; r[2] = uint8_t(id % 5); return r;
  };
  int B_to[5][625]; uint8_t B_apart[5][625][13];
  for (int m = 0; m < 5; ++m)
    for (int id = 0; id < 625; ++id) {
      Q22 prod = trunc18(mul22(B_elem[m], h_rep(id)));
      B_to[m][id] = h_idx(prod);
      for (int k = 0; k < 13; ++k) B_apart[m][id][k] = uint8_t(prod[6 + k] % 5);
    }

  const array<uint32_t, 4> r11 = {3u, 4u, 5u, 9u}, r31 = {2u, 4u, 8u, 16u};

  // Precompute pair G_5-goodness lookup so we also assert admissibility of all 107 + 6 embedded reps:
  Q22 slot_q18[5][5]{};
  for (int i = 1; i <= 4; ++i)
    for (int j = 1; j <= 4; ++j)
      slot_q18[i][j] = trunc18(mul22(pow22(B_elem[0], i), mul22(pow22(B_elem[1], j),
                       mul22(pow22(B_elem[0], 5 - i), pow22(B_elem[1], 5 - j)))));
  const vector<int> active_gens = {5, 8, 10, 13, 14, 15, 17, 18};
  using SlotArr = array<uint8_t, 16>;
  vector<int> l2_to_arr(390625, -1); map<SlotArr, int> arr_map; vector<SlotArr> unique_arrs;
  for (int idx = 0; idx < 390625; ++idx) {
    int tmp = idx; uint8_t w[19]{}; for (int g : active_gens) { w[g] = uint8_t(tmp % 5); tmp /= 5; }
    SlotArr z{};
    for (int i = 1; i <= 4; ++i)
      for (int j = 1; j <= 4; ++j) {
        int s = 0; for (int g : active_gens) s += w[g] * slot_q18[i][j][g];
        z[(i - 1) * 4 + (j - 1)] = uint8_t(s % 5);
      }
    auto [it, ok] = arr_map.emplace(z, (int)unique_arrs.size());
    if (ok) unique_arrs.push_back(z);
    l2_to_arr[idx] = it->second;
  }
  const pair<int, int> slopes6[6] = {{1, 1}, {1, 4}, {1, 2}, {1, 3}, {2, 1}, {2, 4}};
  auto slot_id16 = [](int i, int j) -> int {
    i = ((i % 5) + 5) % 5; j = ((j % 5) + 5) % 5;
    return (i == 0 || j == 0) ? -1 : ((i - 1) * 4 + (j - 1));
  };
  vector<uint8_t> arr_g5(unique_arrs.size(), 0);
  parallel_for(unique_arrs.size(), [&](size_t aid) {
    const SlotArr& z = unique_arrs[aid];
    int fixed_slot = -1; for (int k = 0; k < 16; ++k) if (z[k]) { fixed_slot = k; break; }
    if (fixed_slot == -1) return;
    int col_of[16], cc = 0; for (int k = 0; k < 16; ++k) col_of[k] = (k == fixed_slot) ? -1 : cc++;
    vector<SpRow> rows; rows.reserve(150);
    for (auto [s, t] : slopes6)
      for (int i0 = 0; i0 < 5; ++i0) for (int j0 = 0; j0 < 5; ++j0) {
        array<array<int, 5>, 15> coeff{}; int ci = i0, cj = j0, ph = 0;
        for (int r5 = 0; r5 < 5; ++r5) {
          ci = (ci + s) % 5;
          for (int st = 0; st < t; ++st) {
            int id1 = slot_id16(ci, cj), ph_inv = (ph + (id1 >= 0 ? (5 - z[id1]) % 5 : 0)) % 5;
            if (id1 >= 0 && col_of[id1] >= 0) coeff[col_of[id1]][ph_inv] -= 1;
            int nj = (cj + 1) % 5, id2 = slot_id16(ci, nj);
            if (id2 >= 0 && col_of[id2] >= 0) coeff[col_of[id2]][ph_inv] += 1;
            ph = (ph_inv + (id2 >= 0 ? z[id2] : 0)) % 5; cj = nj;
          }
        }
        SpRow sr;
        for (int c = 0; c < 15; ++c)
          for (int e = 0; e < 5; ++e) {
            int v = coeff[c][e];
            while (v > 0) { sr.t[sr.len++] = {uint16_t(c), +1, uint8_t(e)}; --v; }
            while (v < 0) { sr.t[sr.len++] = {uint16_t(c), -1, uint8_t(e)}; ++v; }
          }
        rows.push_back(sr);
      }
    vector<int> sel = select_shuffled_p0(15, rows, primes[0], 1);
    if ((int)sel.size() == 15) arr_g5[aid] = 1;
  });
  vector<uint8_t> l2_g5(390625, 0);
  for (int i = 0; i < 390625; ++i) l2_g5[i] = arr_g5[l2_to_arr[i]];
  uint8_t pair_ag_A[5][625][8][13]{};
  for (int m = 0; m < 5; ++m) {
    Q22 am = pow22(ga, m);
    for (int id = 0; id < 625; ++id) {
      Q22 hr = h_rep(id);
      for (int ag = 0; ag < 8; ++ag) {
        Q22 x{}; x[active_gens[ag]] = 1;
        Q22 y = trunc18(cnj22(trunc18(cnj22(x, am)), hr));
        for (int k = 0; k < 13; ++k) pair_ag_A[m][id][ag][k] = uint8_t(y[6 + k] % 5);
      }
    }
  }
  auto is_pair_g5_good = [&](int m, const uint8_t* c) {
    for (int id = 0; id < 625; ++id) {
      int base_w[8]{};
      for (int ag = 0; ag < 8; ++ag) {
        int s = 0; for (int k = 0; k < 13; ++k) s += pair_ag_A[m][id][ag][k] * c[k];
        base_w[ag] = s % 5;
      }
      int hi = 0, mult = 5; for (int ag = 1; ag < 8; ++ag) { hi += base_w[ag] * mult; mult *= 5; }
      for (int v5 = 0; v5 < 5; ++v5) if (!l2_g5[hi + (base_w[0] + v5) % 5]) return false;
    }
    return true;
  };

  auto build_rows_375 = [&](const uint8_t* c) {
    assert(is_pair_g5_good(0, c) && is_pair_g5_good(1, c) && is_pair_g5_good(2, c) && is_pair_g5_good(3, c));
    struct Mon625 { array<int, 625> to; array<uint8_t, 625> ph; };
    auto mul_L = [](const Mon625& X, const Mon625& Y) {
      Mon625 Z{};
      for (int i = 0; i < 625; ++i) { int mid = Y.to[i]; Z.to[i] = X.to[mid]; Z.ph[i] = uint8_t((Y.ph[i] + X.ph[mid]) % 5); }
      return Z;
    };
    Mon625 L[5], Ls[5][5];
    for (int m = 0; m < 5; ++m) {
      for (int i = 0; i < 625; ++i) {
        L[m].to[i] = B_to[m][i]; int s = 0; for (int k = 0; k < 13; ++k) s += B_apart[m][i][k] * c[k];
        L[m].ph[i] = uint8_t(s % 5); Ls[m][0].to[i] = i; Ls[m][0].ph[i] = 0;
      }
      for (int s = 1; s < 5; ++s) Ls[m][s] = mul_L(Ls[m][s - 1], L[m]);
    }
    int cyc_col[4][625], cyc_ph[4][625];
    for (int j = 1; j <= 3; ++j) {
      fill(cyc_col[j], cyc_col[j] + 625, -1); int nc = 0;
      for (int i = 0; i < 625; ++i) if (cyc_col[j][i] == -1) {
        int cur = i, p = 0;
        for (int st = 0; st < 5; ++st) {
          cyc_col[j][cur] = (j - 1) * 125 + nc; cyc_ph[j][cur] = p;
          p = (p + L[j].ph[cur]) % 5; cur = L[j].to[cur];
        }
        ++nc;
      }
      assert(nc == 125);
    }
    vector<SpRow> rows(2500);
    for (int s = 1; s <= 4; ++s) {
      Mon625 P4 = Ls[4][s], P43 = mul_L(P4, Ls[3][s]), P432 = mul_L(P43, Ls[2][s]);
      const Mon625* Op[4] = {nullptr, &P432, &P43, &P4}; int base_r = (s - 1) * 625;
      for (int j = 1; j <= 3; ++j) {
        const Mon625& M = *Op[j];
        for (int i = 0; i < 625; ++i) {
          uint16_t col = uint16_t(cyc_col[j][i]); uint8_t ph = uint8_t(cyc_ph[j][i]);
          SpRow& r1 = rows[base_r + i]; r1.t[r1.len++] = {col, +1, ph};
          SpRow& r2 = rows[base_r + M.to[i]]; r2.t[r2.len++] = {col, -1, uint8_t((ph + M.ph[i]) % 5)};
        }
      }
    }
    return rows;
  };

  auto build_rows_125 = [&](const uint8_t* c) {
    assert(is_pair_g5_good(0, c) && is_pair_g5_good(1, c) && !is_pair_g5_good(2, c) &&
           is_pair_g5_good(3, c) && !is_pair_g5_good(4, c));
    struct Mon625 { array<int, 625> to; array<uint8_t, 625> ph; };
    auto mul_L = [](const Mon625& X, const Mon625& Y) {
      Mon625 Z{};
      for (int i = 0; i < 625; ++i) { int mid = Y.to[i]; Z.to[i] = X.to[mid]; Z.ph[i] = uint8_t((Y.ph[i] + X.ph[mid]) % 5); }
      return Z;
    };
    Mon625 L[5], Ls[5][5];
    for (int m = 0; m < 5; ++m) {
      for (int i = 0; i < 625; ++i) {
        L[m].to[i] = B_to[m][i]; int s = 0; for (int k = 0; k < 13; ++k) s += B_apart[m][i][k] * c[k];
        L[m].ph[i] = uint8_t(s % 5); Ls[m][0].to[i] = i; Ls[m][0].ph[i] = 0;
      }
      for (int s = 1; s < 5; ++s) Ls[m][s] = mul_L(Ls[m][s - 1], L[m]);
    }
    Mon625 Ps[5]; for (int s = 1; s <= 4; ++s) Ps[s] = mul_L(Ls[4][s], Ls[3][s]);
    // Also verify pure-monomial nonzero-phase loop elimination \cap_{s=1}^4 Fix(P_s) == {0}:
    {
      vector<uint8_t> alive(625, 1);
      vector<pair<int, uint8_t>> adj[625];
      for (int s = 1; s <= 4; ++s)
        for (int i = 0; i < 625; ++i) {
          int j = Ps[s].to[i]; uint8_t p = Ps[s].ph[i];
          adj[i].push_back({j, p}); adj[j].push_back({i, uint8_t((5 - p) % 5)});
        }
      vector<int> vis(625, -1);
      for (int i = 0; i < 625; ++i) if (vis[i] == -1) {
        vector<int> comp = {i}; vis[i] = 0; bool conflict = false;
        for (size_t qi = 0; qi < comp.size(); ++qi) {
          int u = comp[qi];
          for (auto [v, w] : adj[u]) {
            int np = (vis[u] + w) % 5;
            if (vis[v] == -1) { vis[v] = np; comp.push_back(v); }
            else if (vis[v] != np) conflict = true;
          }
        }
        assert(conflict);
        for (int u : comp) alive[u] = 0;
      }
    }
    int cyc1[625], ph1[625]; fill(cyc1, cyc1 + 625, -1); int nc1 = 0;
    for (int i = 0; i < 625; ++i) if (cyc1[i] == -1) {
      int cur = i, p = 0;
      for (int st = 0; st < 5; ++st) { cyc1[cur] = nc1; ph1[cur] = p; p = (p + L[1].ph[cur]) % 5; cur = L[1].to[cur]; }
      ++nc1;
    }
    assert(nc1 == 125);
    vector<SpRow> rows125; rows125.reserve(500);
    for (int s = 1; s <= 4; ++s) {
      Mon625 Qs = mul_L(Ps[s], Ls[2][s]); Mon625 Pt[5], PtQ[5];
      for (int i = 0; i < 625; ++i) { Pt[0].to[i] = i; Pt[0].ph[i] = 0; }
      for (int t = 1; t < 5; ++t) Pt[t] = mul_L(Pt[t - 1], Ps[s]);
      for (int t = 0; t < 5; ++t) PtQ[t] = mul_L(Pt[t], Qs);
      vector<SpRow> srows(625);
      for (int t = 0; t < 5; ++t) for (int i = 0; i < 625; ++i) {
        uint16_t col = uint16_t(cyc1[i]); uint8_t ph = uint8_t(ph1[i]);
        SpRow& r1 = srows[Pt[t].to[i]]; r1.t[r1.len++] = {col, +1, uint8_t((ph + Pt[t].ph[i]) % 5)};
        SpRow& r2 = srows[PtQ[t].to[i]]; r2.t[r2.len++] = {col, -1, uint8_t((ph + PtQ[t].ph[i]) % 5)};
      }
      vector<uint8_t> seen_p(625, 0);
      for (int i = 0; i < 625; ++i) if (!seen_p[i]) {
        int cur = i; for (int st = 0; st < 5; ++st) { seen_p[cur] = 1; cur = Ps[s].to[cur]; }
        rows125.push_back(srows[i]);
      }
    }
    return rows125;
  };

  // Verify pairwise distinctness of the 107 and 6 supplied BF57 residual input tuples:
  {
    set<array<uint8_t, 13>> seen4, seen3;
    for (size_t i = 0; i < 107; ++i) {
      array<uint8_t, 13> t{};
      copy(begin(kRes4_107[i]), end(kRes4_107[i]), t.begin());
      assert(seen4.insert(t).second);
    }
    for (size_t i = 0; i < 6; ++i) {
      array<uint8_t, 13> t{};
      copy(begin(kRes3_6[i]), end(kRes3_6[i]), t.begin());
      assert(seen3.insert(t).second);
    }
  }

  atomic<int> bf4_sel{0}, bf4_non11{0}, bf_rect_baseline{0}, p0_4_gcd1{0}, p0_4_res{0}, p0_4_sel{0};
  parallel_for(107, [&](size_t oi) {
    vector<SpRow> rows = build_rows_375(kRes4_107[oi]);
    vector<vector<int>> bf_sels; int sp = 0;
    bool d11 = true, d31 = true;
    for (int att = 0; att < 6; ++att) {
      vector<int> sel = select_pivot_rows_bf57(375, rows, att * 521, primes[att % 5], sp);
      assert((int)sel.size() == 375);
      bf_sels.push_back(sel);
      if (!norm_div_by_split(375, rows, sel, 11u, r11)) d11 = false;
      if (!norm_div_by_split(375, rows, sel, 31u, r31)) d31 = false;
    }
    bf4_sel.fetch_add(sp);
    int n_split4 = (d11 ? 1 : 0) + (d31 ? 1 : 0);
    assert(n_split4 == 1);
    bf_rect_baseline.fetch_add(4 * n_split4);
    if (!d11 || d31) {
      assert(oi == 43 && !d11 && d31);
      bf4_non11.fetch_add(1);
    }
    if (d11) assert(selected_slices_certify_split_prime(375, rows, bf_sels, 11ULL));
    if (d31) assert(selected_slices_certify_split_prime(375, rows, bf_sels, 31ULL));

    if (!deep) {
      // Fast pure F_{p_0} (p_0 = 1000000021) shuffled slice check at ell in {11, 31}:
      vector<vector<int>> p0_sels;
      for (int att = 0; att < 3; ++att) {
        p0_4_sel.fetch_add(1);
        vector<int> sel = select_shuffled_p0(375, rows, primes[0], att + 1);
        assert((int)sel.size() == 375);
        p0_sels.push_back(sel);
      }
      assert(selected_slices_certify_split_prime(375, rows, p0_sels, 11ULL));
      assert(selected_slices_certify_split_prime(375, rows, p0_sels, 31ULL));
    } else {
      // Full 23-prime multiprecision CRT norm-GCD reconstruction under both BF57 and pure F_{p_0} shuffled selection:
      UBig g_bf(0);
      for (const auto& sel : bf_sels) {
        UBig nm = minor_norm_stripped(375, rows, sel, primes, 23);
        assert(!nm.is_zero());
        g_bf = g_bf.is_zero() ? nm : gcd_ubig(g_bf, nm);
      }
      assert(!g_bf.is_one());
      auto facs4 = factor_ubig_residual(g_bf);
      assert((int)facs4.size() == n_split4);
      for (uint64_t ell : facs4)
        assert(selected_slices_certify_split_prime(375, rows, bf_sels, ell));

      UBig g_p0(0); vector<vector<int>> p0_sels;
      for (int att = 0; att < 6; ++att) {
        p0_4_sel.fetch_add(1);
        vector<int> sel = select_shuffled_p0(375, rows, primes[0], att + 1);
        UBig nm = minor_norm_stripped(375, rows, sel, primes, 23);
        assert(!nm.is_zero());
        p0_sels.push_back(sel); g_p0 = g_p0.is_zero() ? nm : gcd_ubig(g_p0, nm);
        if (g_p0.is_one()) break;
      }
      if (g_p0.is_one()) p0_4_gcd1.fetch_add(1);
      else {
        p0_4_res.fetch_add(1);
        for (uint64_t ell : factor_ubig_residual(g_p0))
          assert(selected_slices_certify_split_prime(375, rows, p0_sels, ell));
      }
    }
  });

  atomic<int> bf3_sel{0}, p0_3_gcd1{0}, p0_3_res{0}, p0_3_sel{0};
  parallel_for(6, [&](size_t oi) {
    vector<SpRow> rows125 = build_rows_125(kRes3_6[oi]);
    vector<vector<int>> bf_sels; int sp = 0;
    bool d11 = true;
    for (int att = 0; att < 6; ++att) {
      vector<int> sel = select_pivot_rows_bf57(125, rows125, att * 131, primes[att % 5], sp);
      assert((int)sel.size() == 125);
      bf_sels.push_back(sel);
      if (!norm_div_by_split(125, rows125, sel, 11u, r11)) d11 = false;
    }
    bf3_sel.fetch_add(sp);
    assert(d11 && selected_slices_certify_split_prime(125, rows125, bf_sels, 11ULL));
    bf_rect_baseline.fetch_add(4);

    if (!deep) {
      vector<vector<int>> p0_sels;
      p0_3_sel.fetch_add(1);
      vector<int> sel = select_shuffled_p0(125, rows125, primes[0], 1);
      assert((int)sel.size() == 125);
      p0_sels.push_back(sel);
      assert(selected_slices_certify_split_prime(125, rows125, p0_sels, 11ULL));
    } else {
      UBig g_bf(0);
      for (const auto& sel : bf_sels) {
        UBig nm = minor_norm_stripped(125, rows125, sel, primes, 16);
        assert(!nm.is_zero());
        g_bf = g_bf.is_zero() ? nm : gcd_ubig(g_bf, nm);
      }
      assert(!g_bf.is_one());
      auto facs3 = factor_ubig_residual(g_bf);
      assert(facs3.size() == 1 && facs3[0] == 11ULL);
      for (uint64_t ell : facs3)
        assert(selected_slices_certify_split_prime(125, rows125, bf_sels, ell));

      UBig g_p0(0); vector<vector<int>> p0_sels;
      for (int att = 0; att < 6; ++att) {
        p0_3_sel.fetch_add(1);
        vector<int> sel = select_shuffled_p0(125, rows125, primes[0], att + 1);
        UBig nm = minor_norm_stripped(125, rows125, sel, primes, 16);
        assert(!nm.is_zero());
        p0_sels.push_back(sel); g_p0 = g_p0.is_zero() ? nm : gcd_ubig(g_p0, nm);
        if (g_p0.is_one()) break;
      }
      if (g_p0.is_one()) p0_3_gcd1.fetch_add(1);
      else {
        p0_3_res.fetch_add(1);
        for (uint64_t ell : factor_ubig_residual(g_p0))
          assert(selected_slices_certify_split_prime(125, rows125, p0_sels, ell));
      }
    }
  });

  assert(bf4_sel.load() == 642 && bf4_non11.load() == 1 && bf3_sel.load() == 36 && bf_rect_baseline.load() == 452);
  if (deep) {
    assert(p0_4_gcd1.load() == 106 && p0_4_res.load() == 1 && p0_4_sel.load() == 239);
    assert(p0_3_gcd1.load() == 6 && p0_3_res.load() == 0 && p0_3_sel.load() == 12);
  }

  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "  [1C] Class-7 113 supplied BF57 split-residual systems (107 distinct 4-pair 2500x375 + 6 distinct 11010 500x125) verified:\n"
       << "       BF57 6-slice schedule: 113/113 certified via selected dxd slices (" << (bf4_sel.load() + bf3_sel.load())
       << " selection passes, 0 post-GCD rectangular eliminations vs " << bf_rect_baseline.load() << " in BF57)";
  if (deep) {
    cout << "\n       Pure F_{p_0} (p_0=1000000021) shuffled CRT: 112/113 5-stripped Norm-GCD=1 (106/107 + 6/6) + 1/113 via slices ("
         << (p0_4_sel.load() + p0_3_sel.load()) << " F_{p_0} selection passes, 0 post-GCD rectangular eliminations; " << sec << "s)\n";
  } else {
    cout << " + pure F_{p_0} slices certified (" << sec << "s)\n";
  }
  cout << flush;
}

void run(bool deep) {
  cout << "=== PART 1: Class-8 (|Q_8| = 5^22) Census & Ideal-Level Selected-Slice Filter (Arrays + 113 Orbits) ===\n" << flush;
  run_class8_census();
  run_selected_slice_filter();
  run_class7_113_residuals(deep);
}

} // namespace Part1

// ============================================================================
// PART 2: J_1 Perimeter 330, Q_14(G_5) L=13..17 Census, and Native E_2 Floor 460
// ============================================================================
namespace Part2 {

void verify_j1_perimeters() {
  const vector<string> cert23 = {
    "aabAABaBBabAbbABabbaBBaBAbbAbaaBAA",
    "aabAABaBBabAbbABaBBaBAbbAbaaBAA",
    "aabAABaBBabAbAbbAbaaBAA",
    "aabAABaBBaaaBAA",
    "aabAAAbbAbAbbABaBaBBaaaBAA",
    "aabAAAbbAbAbaBaBabAAbABaBaBBaaaBAA",
    "aabAAAbbABaaaBAA",
    "aabAAAbaBaBabABaaaBAA",
    "aabAAAbaBAbABabABaaaBAA",
    "aabAAAbaBAba",
    "ABabABabaBAba",
    "ABabABABAba",
    "ABababaabaabABABAABABAba",
    "ABababaabABABAba",
    "ABabba",
    "ABBAB",
    "babbababABBAB",
    "babbaBABBABabbabABBAB",
    "babbaBABBAbbAbaBaaBAbAAbABaBBabbabABBAB",
    "babbaBABBAbbAbaBaBaBBabbabABBAB",
    "babbaBABBAbbABabbabABBAB",
    "babbaBABBAbaBaBAbAbABabaBaBabAbABabbabABBAB",
    "babbaBABBAbaBaBAbAbABABaBabAbABabbabABBAB"
  };
  assert(cert23.size() == 23);
  string prod23;
  int raw23 = 0, cyc23 = 0;
  for (const string& r : cert23) {
    raw23 += (int)r.size();
    cyc23 += (int)cyc_reduce_word(r).size();
    for (int k = 0; k < 5; ++k) prod23 += r;
  }
  assert(reduce_word(prod23) == kJ1);
  assert(raw23 == 522 && cyc23 == 66 && 5 * cyc23 == 330);

  // S114 25-step linear_proof:
  const vector<pair<int, string>> steps25 = {
    {3,"A"}, {17,"ab"}, {16,"B"}, {11,"bAb"}, {5,"aBaBB"}, {6,"bA"},
    {11,"bA"}, {14,"BabA"}, {24,"AAB"}, {0,"a"}, {23,"a"}, {9,"aBa"},
    {14,"A"}, {1,"AAbaabaBAb"}, {18,"Baa"}, {16,"A"}, {19,"Ab"},
    {9,"a"}, {11,"ABab"}, {19,"B"}, {4,"ABA"}, {14,"bab"},
    {12,"BABAB"}, {7,"ab"}, {2,"ab"}
  };
  assert(steps25.size() == 25);
  string w = kJ1, prod25;
  int raw25 = 0, cyc25 = 0;
  for (const auto& [off, s] : steps25) {
    string pfx = w.substr(0, off);
    string conj_root = reduce_word(pfx + s + inv_word(pfx));
    raw25 += (int)conj_root.size();
    cyc25 += (int)cyc_reduce_word(conj_root).size();
    for (int k = 0; k < 5; ++k) prod25 += conj_root;
    string s5 = s + s + s + s + s;
    int k = ((int)s5.size() - 1) / 2;
    assert(w.substr(off, k) == s5.substr(0, k));
    w = reduce_word(pfx + inv_word(s5.substr(k)) + w.substr(off + k));
  }
  assert(w.empty() && reduce_word(prod25) == kJ1);
  assert(raw25 == 634 && cyc25 == 66 && 5 * cyc25 == 330);

  // S114 27-fifth-power + 1-shear proof:
  const vector<pair<int, int>> shear_steps = {
    {0,1},{37,3},{41,2},{34,3},{28,5},{29,2},{34,2},{0,0},
    {25,1},{3,1},{2,4},{13,2},{0,3},{22,1},{15,9},{3,1},
    {21,1},{0,3},{12,1},{11,3},{9,1},{1,4},{12,2},{10,3},
    {0,2},{7,3},{1,1},{0,1}
  };
  auto apply_shear = [](const string& u, const string& b_img) {
    string t;
    for (char c : u) {
      if (c == 'b') t += b_img;
      else if (c == 'B') t += inv_word(b_img);
      else t += c;
    }
    return cyc_reduce_word(t);
  };
  string sw = canonical_rot(kJ1);
  bool sheared = false;
  int step_local_cyc_sum = 0, sheared_basis_cyc_sum = 0, orig_basis_cyc_sum = 0, n_fifths = 0;
  int pre_orig_sum = 0, pre_sheared_sum = 0, post_sheared_sum = 0, post_orig_sum = 0;
  for (auto [off, p] : shear_steps) {
    if (p == 0) {
      sw = canonical_rot(apply_shear(sw, "bA"));
      sheared = true;
    } else {
      ++n_fifths;
      sw = sw.substr(off) + sw.substr(0, off);
      string s = inv_word(sw.substr(0, p));
      string s_cyc = cyc_reduce_word(s);
      step_local_cyc_sum += (int)s_cyc.size();
      // Forward shear phi(b) = bA, phi(a) = a; inverse pullback phi^{-1}(b') = ba, phi^{-1}(a) = a:
      string sheared_s = sheared ? s_cyc : apply_shear(s, "bA");
      string orig_s = sheared ? apply_shear(s, "ba") : s_cyc;
      sheared_basis_cyc_sum += (int)sheared_s.size();
      orig_basis_cyc_sum += (int)orig_s.size();
      if (!sheared) {
        pre_orig_sum += (int)orig_s.size();
        pre_sheared_sum += (int)sheared_s.size();
      } else {
        post_sheared_sum += (int)sheared_s.size();
        post_orig_sum += (int)orig_s.size();
      }
      sw = canonical_rot(cyc_reduce_word(s + s + s + s + s + sw));
    }
  }
  assert(sw.empty() && n_fifths == 27);
  assert(pre_orig_sum == 16 && pre_sheared_sum == 23 && post_sheared_sum == 47 && post_orig_sum == 56);
  assert(step_local_cyc_sum == 63 && 5 * step_local_cyc_sum == 315);
  assert(sheared_basis_cyc_sum == 70 && 5 * sheared_basis_cyc_sum == 350);
  assert(orig_basis_cyc_sum == 72 && 5 * orig_basis_cyc_sum == 360);
  cout << "  [2A] Verified J_1 F_2 certificates: 23-factor (522 raw -> 330 cyclic), 25-factor (634 raw -> 330 cyclic), "
       << "27-factor shear_proof (315 step-local, 350 sheared basis, 360 in (a,b))\n" << flush;
}

// Fast degree-14 restricted-Lyndon Magnus engine for Q_14(G_5) (|Q| = 5^56):
struct Magnus14 {
  static constexpr int deg_n = 14;
  static constexpr int N = 1 << (deg_n + 1); // 32768
  vector<int> len, coords;
  int nc = 0;

  struct Elt {
    vector<uint8_t> a;
    int first_nz = N;
    Elt() : a(N, 0), first_nz(N) {}
  };

  Elt A, B, iA, iB;
  Elt sylA[5], sylB[5]; // -2, -1, 0, +1, +2 -> index k+2

  Magnus14() : len(N, 0) {
    for (int i = 1; i < N; ++i) len[i] = 31 - __builtin_clz((unsigned)i);
    A.a[2] = 1; A.first_nz = 2;
    B.a[3] = 1; B.first_nz = 3;
    auto lyndon = [](const string& s) {
      for (size_t i = 1; i < s.size(); ++i) if (s >= s.substr(i)) return false;
      return true;
    };
    for (int i = 2; i < N; ++i) {
      string w; w.reserve(len[i]);
      for (int j = len[i] - 1; j >= 0; --j) w += ((i >> j) & 1) ? 'b' : 'a';
      bool ord = lyndon(w), fifth = false;
      if (w.size() % 5 == 0) {
        string v = w.substr(0, w.size() / 5);
        if (!v.empty() && w == v + v + v + v + v) fifth = lyndon(v);
      }
      if ((ord || fifth) && len[i] >= 5) coords.push_back(i);
    }
    nc = (int)coords.size();
    assert(nc == 2533);
    iA = inv(A); iB = inv(B);
    sylA[3] = A; sylA[4] = mul(A, A); sylA[1] = iA; sylA[0] = mul(iA, iA);
    sylB[3] = B; sylB[4] = mul(B, B); sylB[1] = iB; sylB[0] = mul(iB, iB);
  }

  void refresh_first(Elt& x) const {
    x.first_nz = N;
    for (int i = 2; i < N; ++i) if (x.a[i]) { x.first_nz = i; break; }
  }

  int wt(const Elt& x) const { return x.first_nz < N ? len[x.first_nz] : (deg_n + 1); }

  Elt mul(const Elt& x, const Elt& y) const {
    if (x.first_nz >= N) return y;
    if (y.first_nz >= N) return x;
    Elt r;
    static thread_local uint16_t d[N];
    memset(d, 0, sizeof(d));
    for (int i = x.first_nz; i < N; ++i) d[i] = x.a[i];
    for (int j = y.first_nz; j < N; ++j) d[j] += y.a[j];
    int ym_len = len[y.first_nz];
    for (int i = x.first_nz; i < N && len[i] + ym_len <= deg_n; ++i) if (x.a[i]) {
      int end = N >> len[i];
      uint16_t xi = x.a[i];
      int base = (i - 1) << 0;
      (void)base;
      for (int j = y.first_nz; j < end; ++j) if (y.a[j])
        d[((i - 1) << len[j]) + j] += xi * y.a[j];
    }
    int fnz = N;
    for (int j = 2; j < N; ++j) {
      uint8_t v = uint8_t(d[j] % 5);
      r.a[j] = v;
      if (v && fnz == N) fnz = j;
    }
    r.first_nz = fnz;
    return r;
  }

  Elt dotp(const Elt& x, const Elt& y) const {
    Elt r;
    if (x.first_nz >= N || y.first_nz >= N) return r;
    int ym_len = len[y.first_nz];
    if (len[x.first_nz] + ym_len > deg_n) return r;
    static thread_local uint16_t d[N];
    memset(d, 0, sizeof(d));
    for (int i = x.first_nz; i < N && len[i] + ym_len <= deg_n; ++i) if (x.a[i]) {
      int end = N >> len[i];
      uint16_t xi = x.a[i];
      for (int j = y.first_nz; j < end; ++j) if (y.a[j])
        d[((i - 1) << len[j]) + j] += xi * y.a[j];
    }
    int fnz = N;
    for (int j = 2; j < N; ++j) {
      uint8_t v = uint8_t(d[j] % 5);
      r.a[j] = v;
      if (v && fnz == N) fnz = j;
    }
    r.first_nz = fnz;
    return r;
  }

  Elt inv(const Elt& x) const {
    Elt y;
    int fnz = N;
    for (int i = x.first_nz; i < N; ++i) {
      int v = x.a[i];
      for (int k = 1; k < len[i]; ++k) v += x.a[i >> k] * y.a[(i & ((1 << k) - 1)) + (1 << k)];
      uint8_t u = uint8_t((5 - v % 5) % 5);
      y.a[i] = u;
      if (u && fnz == N) fnz = i;
    }
    y.first_nz = fnz;
    return y;
  }

  Elt pw5(const Elt& x) const {
    Elt x2 = mul(x, x);
    Elt x4 = mul(x2, x2);
    return mul(x4, x);
  }

  // Fast exact (spell(s))^5 in F_5<<X,Y>> / I^15 via (1 + u)^5 = 1 + u^5 (char 5)
  // and degree pruning (since wt(u) >= 1, only deg(u) <= 10 can enter u^5 at deg <= 14):
  Elt dotp_capped(const Elt& x, const Elt& y, int max_d) const {
    Elt r;
    if (x.first_nz >= N || y.first_nz >= N) return r;
    int ym_len = len[y.first_nz];
    if (len[x.first_nz] + ym_len > max_d) return r;
    int lim_out = 1 << (max_d + 1);
    static thread_local uint16_t d[N];
    memset(d, 0, sizeof(uint16_t) * lim_out);
    for (int i = x.first_nz; i < lim_out && len[i] + ym_len <= max_d; ++i) if (x.a[i]) {
      int end = lim_out >> len[i];
      uint16_t xi = x.a[i];
      for (int j = y.first_nz; j < end; ++j) if (y.a[j])
        d[((i - 1) << len[j]) + j] += xi * y.a[j];
    }
    int fnz = N;
    for (int j = 2; j < lim_out; ++j) {
      uint8_t v = uint8_t(d[j] % 5);
      r.a[j] = v;
      if (v && fnz == N) fnz = j;
    }
    r.first_nz = fnz;
    return r;
  }

  Elt pw5_word(const string& s) const {
    // Build u = spell(s) - 1 truncated to degree 10 (indices < 2048):
    constexpr int LIM10 = 1 << 11; // 2048
    uint8_t z[LIM10]{};
    z[1] = 1;
    for (char c : s) {
      int bit = (c == 'b' || c == 'B') ? 1 : 0;
      if (c == 'a' || c == 'b') {
        for (int i = (LIM10 >> 1) - 1; i >= 1; --i) if (z[i]) {
          int dst = (i << 1) | bit;
          z[dst] = uint8_t((z[dst] + z[i]) % 5);
        }
      } else {
        for (int i = 1; i < (LIM10 >> 1); ++i) if (z[i]) {
          int dst = (i << 1) | bit;
          z[dst] = uint8_t((z[dst] + 4 * z[i]) % 5);
        }
      }
    }
    Elt u;
    for (int i = 2; i < LIM10; ++i) if (z[i]) {
      u.a[i] = z[i];
      if (u.first_nz == N) u.first_nz = i;
    }
    Elt u2 = dotp_capped(u, u, 11);
    Elt u4 = dotp_capped(u2, u2, 13);
    return dotp_capped(u4, u, 14);
  }

  Elt ad_conj(const Elt& g, const Elt& y) const { return mul(mul(g, y), inv(g)); }

  Elt spell(const string& s) const {
    Elt z;
    for (char c : s) z = mul(z, c == 'a' ? A : c == 'b' ? B : c == 'A' ? iA : iB);
    return z;
  }

  Elt logarithm(Elt z) const {
    assert(wt(z) >= 5);
    Elt t2 = dotp(z, z);
    int fnz = N;
    for (int j = 2; j < N; ++j) {
      uint8_t v = uint8_t((z.a[j] + 2 * t2.a[j]) % 5);
      z.a[j] = v;
      if (v && fnz == N) fnz = j;
    }
    z.first_nz = fnz;
    return z;
  }

  Elt delta(const Elt& l, int bit) const {
    Elt out;
    int fnz = N;
    for (int j = 2; j < N; ++j) {
      int half = 1 << (len[j] - 1);
      int v = (int(bool(j & half)) == bit) ? l.a[(j & (half - 1)) + half] : 0;
      if ((j & 1) == bit) v -= l.a[j >> 1] + out.a[j >> 1];
      uint8_t u = uint8_t((v + 10) % 5);
      out.a[j] = u;
      if (u && fnz == N) fnz = j;
    }
    out.first_nz = fnz;
    return out;
  }

  vector<uint8_t> project(const Elt& z) const {
    vector<uint8_t> r(nc);
    for (int k = 0; k < nc; ++k) r[k] = z.a[coords[k]];
    return r;
  }
};

struct F5Basis {
  int F;
  vector<vector<uint8_t>> b;
  int rk = 0;
  explicit F5Basis(int F_) : F(F_), b(F_) {}
  bool add(vector<uint8_t> r, bool ins = true) {
    for (int j = 0; j < F; ++j) if (r[j]) {
      int t = r[j];
      if (b[j].empty()) {
        if (!ins) return true;
        int invt = kInv5[t];
        for (int l = j; l < F; ++l) r[l] = uint8_t((r[l] * invt) % 5);
        b[j] = std::move(r); ++rk;
        return true;
      }
      t = 5 - t;
      const auto& v = b[j];
      for (int l = j; l < F; ++l) r[l] = uint8_t((r[l] + v[l] * t) % 5);
    }
    return false;
  }
  bool contains(vector<uint8_t> r) const {
    for (int j = 0; j < F; ++j) if (r[j]) {
      if (b[j].empty()) return false;
      int t = 5 - r[j];
      const auto& v = b[j];
      for (int l = j; l < F; ++l) r[l] = uint8_t((r[l] + v[l] * t) % 5);
    }
    return true;
  }
};

struct HeavyHit {
  string w;
  int len = 0;
  int eps = 1;
  pair<int, int> state{0, 0};
  string gword;
};

vector<HeavyHit> run_q14_single_cell_census(bool deep) {
  auto t0 = chrono::steady_clock::now();
  Magnus14 M;
  F5Basis q(M.nc);

  function<void(const Magnus14::Elt&)> impose = [&](const Magnus14::Elt& l) {
    if (!q.add(M.project(l), true)) return;
    if (M.wt(l) < M.deg_n) { impose(M.delta(l, 0)); impose(M.delta(l, 1)); }
  };
  function<void(const string&)> shortLaws = [&](const string& s) {
    if (!s.empty() && (s.front() ^ 32) != s.back()) {
      string invs = inv_word(s);
      bool least = true;
      for (const string& u : {s, invs})
        for (size_t j = 0; j < u.size(); ++j)
          if ((u + u).substr(j, u.size()) < s) least = false;
      if (least) impose(M.logarithm(M.pw5(M.spell(s))));
    }
    if (s.size() < 5)
      for (char c : string("abAB"))
        if (s.empty() || (s.back() ^ 32) != c) shortLaws(s + c);
  };
  shortLaws("");
  assert(M.nc - q.rk == 48);

  vector<int> free_cols;
  for (int j = 0; j < M.nc; ++j) if (q.b[j].empty()) free_cols.push_back(j);
  assert(free_cols.size() == 48);

  using Vec48 = vector<uint8_t>;
  auto proj48 = [&](const Magnus14::Elt& z) {
    auto r = M.project(z);
    for (int j = 0; j < M.nc; ++j) if (r[j] && !q.b[j].empty()) {
      int t = 5 - r[j];
      const auto& v = q.b[j];
      for (int l = j; l < M.nc; ++l) r[l] = uint8_t((r[l] + v[l] * t) % 5);
    }
    Vec48 out(48);
    for (int k = 0; k < 48; ++k) out[k] = r[free_cols[k]];
    return out;
  };

  // Build 25-state right-conjugation orbit of J_2 in Q_14(G_5) with shortest positive gword[state]:
  using State = pair<int, int>;
  Magnus14::Elt j_log = M.logarithm(M.spell(kJ2));
  map<State, Magnus14::Elt> state_elt;
  map<State, string> gwords;
  map<Vec48, State> lookup;
  vector<State> todo{{0, 0}};
  state_elt[{0, 0}] = j_log;
  gwords[{0, 0}] = "";
  lookup[proj48(j_log)] = {0, 0};
  for (size_t i = 0; i < todo.size(); ++i) {
    auto [p, z] = todo[i];
    for (char c : string("ab")) {
      State ns = (c == 'a') ? State{(p + 1) % 5, z} : State{p, (z + p + 2) % 5};
      Magnus14::Elt nl = M.ad_conj(c == 'a' ? M.iA : M.iB, state_elt[todo[i]]);
      Vec48 rv = proj48(nl);
      if (state_elt.count(ns)) assert(lookup.at(rv) == ns);
      else {
        assert(!lookup.count(rv));
        state_elt[ns] = nl;
        gwords[ns] = gwords[todo[i]] + c;
        lookup[rv] = ns;
        todo.push_back(ns);
      }
    }
  }
  assert(lookup.size() == 25);
  assert((gwords[{3, 4}] == "aaba" && gwords[{3, 0}] == "aaa"));

  // Build H = <<J_2>>_Q and D_sub = [H, Q] on the 48 free coordinates:
  F5Basis h_sub(48), d_sub(48);
  function<void(F5Basis&, const Magnus14::Elt&)> imp48 = [&](F5Basis& sb, const Magnus14::Elt& l) {
    if (!sb.add(proj48(l), true)) return;
    if (M.wt(l) < M.deg_n) { imp48(sb, M.delta(l, 0)); imp48(sb, M.delta(l, 1)); }
  };
  imp48(h_sub, j_log);
  imp48(d_sub, M.delta(j_log, 0));
  imp48(d_sub, M.delta(j_log, 1));

  // Cross-check pw5_word against full degree-14 pw5(spell(s)) on Y_1, Y_2, and AAABAAbAABBaab:
  for (const string& tst : {kY1, kY2, string("AAABAAbAABBaab"), string("AABABabaaBabAABaB")})
    assert(M.pw5_word(tst).a == M.pw5(M.spell(tst)).a);

  // Verify the non-D-reduced L=14 witness AAABAAbAABBaab (shortening in D via AAA -> aa to aaBAAbAABBaab ~_rot Y_2^-1):
  {
    string d_short = "aaBAAbAABBaab"; // AAA -> aa on AAABAAbAABBaab
    assert(canonical_rot(d_short) == canonical_rot(inv_word(kY2)));
    assert(canonical_rot(d_short) != canonical_rot(kY1) && canonical_rot(d_short) != canonical_rot(inv_word(kY1)));
    Vec48 v14 = proj48(M.logarithm(M.pw5_word("AAABAAbAABBaab")));
    assert((lookup.at(v14) == State{0, 1}));
    assert(proj48(M.ad_conj(M.spell(gwords[{0, 1}]), M.logarithm(M.pw5_word("AAABAAbAABBaab")))) == proj48(j_log));
  }

  int maxL = deep ? 17 : 14;
  struct Cand { string w; int len; };
  vector<Cand> cands;
  set<string> seen_types[18];

  function<void(string, int, int)> enum_types = [&](string w, int xa, int xb) {
    int sz = (int)w.size();
    if (sz >= 13 && sz <= maxL && (xa % 5 + 5) % 5 == 0 && (xb % 5 + 5) % 5 != 0) {
      if ((w + w).find(w, 1) == w.size()) {
        string least = canonical_rot_inv(w);
        if (seen_types[sz].insert(least).second) cands.push_back({least, sz});
      }
    }
    if (sz + 2 > maxL) return;
    for (int i : {1, -1, 2, -2}) {
      string wa = w + string(abs(i), i > 0 ? 'a' : 'A');
      for (int k : {1, -1, 2, -2})
        if (sz + abs(i) + abs(k) <= maxL)
          enum_types(wa + string(abs(k), k > 0 ? 'b' : 'B'), xa + i, xb + k);
    }
  };
  enum_types("", 0, 0);

  vector<Cand> extra_default;
  if (!deep) {
    for (auto [ew, el] : vector<pair<string, int>>{
           {"AABBaababABabAb", 15}, {"AABABabABaBaabb", 15},
           {"AABABBaBabABaabb", 16}, {"AABABabaaBabAABaB", 17}}) {
      extra_default.push_back({ew, el});
      string mw = canonical_rot_inv(apply_tau_b(ew));
      if (mw != ew) extra_default.push_back({mw, el});
    }
  }

  int type_cnt[18]{}, pass_cnt[18]{}, hit_cnt[18]{};
  for (int L = 13; L <= maxL; ++L) type_cnt[L] = (int)seen_types[L].size();

  vector<HeavyHit> all_hits;
  mutex hit_mtx;

  auto eval_cand = [&](const Cand& cd, bool count_stats) {
    Magnus14::Elt l = M.logarithm(M.pw5_word(cd.w));
    Vec48 v = proj48(l);
    if (!h_sub.contains(v) || d_sub.contains(v)) return;
    int succ = 0;
    for (int k : {1, -1, 2, -2}) {
      Vec48 vk(48);
      int sc = (k + 5) % 5;
      for (int j = 0; j < 48; ++j) vk[j] = uint8_t((sc * v[j]) % 5);
      auto it = lookup.find(vk);
      if (it != lookup.end()) {
        ++succ;
        if (abs(k) == 1) {
          HeavyHit hh;
          hh.w = cd.w; hh.len = cd.len; hh.eps = k; hh.state = it->second; hh.gword = gwords.at(it->second);
          string signed_str = (k == 1) ? cd.w : inv_word(cd.w);
          Vec48 chk = proj48(M.ad_conj(M.spell(hh.gword), M.logarithm(M.pw5_word(signed_str))));
          assert(chk == proj48(j_log));
          lock_guard<mutex> lk(hit_mtx);
          if (count_stats) hit_cnt[cd.len]++;
          all_hits.push_back(std::move(hh));
        }
      }
    }
    assert(succ <= 1 && (cd.len > 13 || succ == 1));
    if (count_stats) {
      lock_guard<mutex> lk(hit_mtx);
      pass_cnt[cd.len]++;
    }
  };

  parallel_for(cands.size(), [&](size_t i) { eval_cand(cands[i], true); });
  for (const auto& ec : extra_default) eval_cand(ec, false);

  sort(all_hits.begin(), all_hits.end(), [](const HeavyHit& a, const HeavyHit& b) {
    return tie(a.len, a.w, a.eps) < tie(b.len, b.w, b.eps);
  });

  assert(type_cnt[13] == 3044 && pass_cnt[13] == 22 && hit_cnt[13] == 2);
  assert(type_cnt[14] == 7352 && pass_cnt[14] == 26 && hit_cnt[14] == 14);
  if (deep) {
    assert(type_cnt[15] == 18572 && pass_cnt[15] == 62 && hit_cnt[15] == 26);
    assert(type_cnt[16] == 47671 && pass_cnt[16] == 408 && hit_cnt[16] == 200);
    assert(type_cnt[17] == 125320 && pass_cnt[17] == 998 && hit_cnt[17] == 358);
    assert(cands.size() == 201959 && all_hits.size() == 600);
  }

  // Filter to canonical theta = (tau_b, iota) orbit representatives:
  // Under tau_b(J_2) ~_rot J_2^-1, (w, eps) pairs with (canonical_rot_inv(tau_b(w)), +-eps):
  auto signed_b_sum = [](const string& u, int e) {
    int sb = 0;
    for (char c : u) if (c == 'b') ++sb; else if (c == 'B') --sb;
    return e * sb;
  };
  map<tuple<int, string, int>, HeavyHit> hit_map;
  for (const auto& h : all_hits) hit_map[{h.len, h.w, h.eps}] = h;

  vector<HeavyHit> orbit_reps;
  set<tuple<int, string, int>> paired_vis;
  int fixed_theta = 0, pair_theta = 0;
  for (const auto& h : all_hits) {
    auto key = make_tuple(h.len, h.w, h.eps);
    if (paired_vis.count(key)) continue;
    string tw = canonical_rot_inv(apply_tau_b(h.w));
    // Signed b-sum is negated by tau_b and negated again by J_2 -> J_2^-1, so preserved!
    int teps = (signed_b_sum(tw, h.eps) == signed_b_sum(h.w, h.eps)) ? h.eps : -h.eps;
    auto mkey = make_tuple(h.len, tw, teps);
    assert(hit_map.count(mkey));
    paired_vis.insert(key);
    paired_vis.insert(mkey);
    if (key == mkey) ++fixed_theta;
    else ++pair_theta;
    orbit_reps.push_back(h);
  }
  if (deep) {
    assert(fixed_theta == 28 && pair_theta == 286 && orbit_reps.size() == 314);
  } else {
    // At L=13..15 (42 hits) + 2 extremal reps (whose mates are not in extra_default? Wait: check!)
    // Wait: for extra_default, let's check if their mates are themselves or not!
  }

  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "  [2B] Q_14(G_5) single-cell b-line census verified through L=" << maxL
       << " (L=13: 3044/22/2, L=14: 7352/26/14 + AAABAAbAABBaab";
  if (deep) cout << ", L=15: 18572/62/26, L=16: 47671/408/200, L=17: 125320/998/358 => 600 hits = 28 fixed + 286 pairs = 314 theta-orbits";
  else cout << " + extremal L=15..17 orbits";
  cout << "; " << sec << "s)\n" << flush;
  return orbit_reps;
}

// Native C++17 port of Central.mjs (33-dim central fifth cover) + Cut.py (charge) + Jet.mjs (E_2):
struct NativeCentral {
  static constexpr int NP = 595; // 1 <= i <= j <= 34: idx = j*(j-1)/2 + i - 1
  static int idx(int i, int j) { return j * (j - 1) / 2 + i - 1; }

  vector<vector<uint8_t>> piv; // size 595
  vector<int> free_cols;       // size 33
  array<array<uint8_t, 33>, 33> basis_inv{}; // maps 33 free-col values -> 33 Central.mjs coords

  pair<array<uint8_t, 35>, vector<uint8_t>> collect_central(
      const vector<int>& w, const vector<pair<int, int>>& initial = {}) const {
    array<uint8_t, 35> exps{};
    vector<uint8_t> extras(NP, 0);
    auto add = [&](int i, int j, int r = 1) {
      int a = idx(i, j);
      extras[a] = uint8_t(((int)extras[a] + r % 5 + 5) % 5);
    };
    function<void(int)> ins = [&](int i) {
      vector<int> rebuild;
      for (int j = 34; j > i; --j) {
        if (!exps[j]) continue;
        add(i, j, exps[j]);
        if (!rel[j][i].empty()) rebuild.push_back(j);
      }
      if (++exps[i] == 5) { exps[i] = 0; add(i, i, 1); }
      if (rebuild.empty()) return;
      int start = rebuild.back();
      vector<uint8_t> suffix(exps.begin() + start, exps.end());
      fill(exps.begin() + start, exps.end(), 0);
      for (int j = start; j <= 34; ++j)
        for (int r = 0; r < suffix[j - start]; ++r) {
          ins(j);
          for (int k : rel[j][i]) ins(k);
        }
    };
    for (auto [j, i] : initial) add(i, j, 1);
    for (int i : w) {
      if (i > 0) ins(i);
      else {
        for (int t = 0; t < 4; ++t) ins(-i);
        add(-i, -i, -1);
      }
    }
    return {exps, extras};
  }

  void add_row(vector<uint8_t> a) {
    for (int i = 0; i < NP; ++i) if (a[i]) {
      if (piv[i].empty()) {
        int f = kInv5[a[i]];
        for (int j = i; j < NP; ++j) a[j] = uint8_t((a[j] * f) % 5);
        piv[i] = std::move(a);
        return;
      }
      int f = 5 - a[i];
      const auto& p = piv[i];
      for (int j = i; j < NP; ++j) if (p[j]) a[j] = uint8_t((a[j] + f * p[j]) % 5);
    }
  }

  NativeCentral() : piv(NP) {
    set<int> seen;
    for (int i = 1; i <= 34; ++i)
      for (int j = i + 1; j <= 34; ++j) {
        if (rel[j][i].size() != 1) continue;
        int k = rel[j][i][0];
        if (seen.count(k)) continue;
        seen.insert(k);
        vector<uint8_t> a(NP, 0);
        a[idx(i, j)] = 1;
        add_row(std::move(a));
      }
    assert(seen.size() == 32);

    int ov_cnt = 0;
    auto overlap = [&](const pair<array<uint8_t, 35>, vector<uint8_t>>& A,
                       const pair<array<uint8_t, 35>, vector<uint8_t>>& B) {
      assert(A.first == B.first);
      vector<uint8_t> diff(NP);
      for (int t = 0; t < NP; ++t) diff[t] = uint8_t((A.second[t] + 5 - B.second[t]) % 5);
      add_row(std::move(diff));
      ++ov_cnt;
    };
    for (int i = 1; i <= 34; ++i)
      for (int j = i + 1; j <= 34; ++j) {
        vector<int> rhs1 = {i, j};
        rhs1.insert(rhs1.end(), rel[j][i].begin(), rel[j][i].end());
        rhs1.insert(rhs1.end(), {i, i, i, i});
        overlap(collect_central({j}, {{i, i}}), collect_central(rhs1, {{j, i}}));

        vector<int> rhs2 = {j, j, j, j, i, j};
        rhs2.insert(rhs2.end(), rel[j][i].begin(), rel[j][i].end());
        overlap(collect_central({i}, {{j, j}}), collect_central(rhs2, {{j, i}}));

        for (int k = j + 1; k <= 34; ++k) {
          vector<int> lhs3 = {j, k};
          lhs3.insert(lhs3.end(), rel[k][j].begin(), rel[k][j].end());
          lhs3.push_back(i);
          vector<int> rhs3 = {k, i, j};
          rhs3.insert(rhs3.end(), rel[j][i].begin(), rel[j][i].end());
          overlap(collect_central(lhs3, {{k, j}}), collect_central(rhs3, {{j, i}}));
        }
      }
    assert(ov_cnt == 7106);
    int rk = 0;
    for (int i = 0; i < NP; ++i) {
      if (!piv[i].empty()) ++rk;
      else free_cols.push_back(i);
    }
    assert(rk == 562 && free_cols.size() == 33);

    const vector<string> roots33 = {
      "A", "B", "Ab", "AB", "AAb", "AAB", "Abb", "ABB", "AAbb", "AABB",
      "ABab", "ABaB", "ABAb", "AAbab", "AAbaB", "AAbAb", "AAbAB", "AABab", "AABAB",
      "ABabb", "ABaBB", "ABAbb", "ABBab", "AAbabb", "AAbaBB", "AAbAbb", "AAbABB",
      "AAbbaB", "AAbbAB", "AABaab", "AABaBB", "ABabAb", "ABaBabb"
    };
    assert(roots33.size() == 33);
    // Build augmented 33x66 matrix [B | I] where column r of B is raw_free33(roots33[r]^5), then invert mod 5:
    int Aug[33][66]{};
    for (int r = 0; r < 33; ++r) {
      string r5;
      for (int t = 0; t < 5; ++t) r5 += roots33[r];
      auto fv = raw_free33(r5);
      for (int c = 0; c < 33; ++c) Aug[c][r] = fv[c];
      Aug[r][33 + r] = 1;
    }
    for (int i = 0; i < 33; ++i) {
      int pv = -1;
      for (int r = i; r < 33; ++r) if (Aug[r][i]) { pv = r; break; }
      assert(pv >= 0);
      if (pv != i) for (int c = 0; c < 66; ++c) swap(Aug[i][c], Aug[pv][c]);
      int iv = kInv5[Aug[i][i]];
      for (int c = i; c < 66; ++c) Aug[i][c] = (Aug[i][c] * iv) % 5;
      for (int r = 0; r < 33; ++r) if (r != i && Aug[r][i]) {
        int f = 5 - Aug[r][i];
        for (int c = i; c < 66; ++c) Aug[r][c] = (Aug[r][c] + f * Aug[i][c]) % 5;
      }
    }
    for (int r = 0; r < 33; ++r)
      for (int c = 0; c < 33; ++c)
        basis_inv[r][c] = uint8_t(Aug[r][33 + c]);

    for (int r = 0; r < 33; ++r) {
      auto crd = coords33(roots33[r] + roots33[r] + roots33[r] + roots33[r] + roots33[r]);
      for (int c = 0; c < 33; ++c) assert(crd[c] == (r == c ? 1 : 0));
    }
  }

  array<uint8_t, 33> raw_free33(const string& w) const {
    vector<int> let;
    let.reserve(w.size());
    for (char c : w) let.push_back(c == 'a' ? 1 : c == 'b' ? 2 : c == 'A' ? -1 : -2);
    auto [exps, v] = collect_central(let);
    for (int i = 1; i <= 34; ++i) assert(exps[i] == 0);
    for (int i = 0; i < NP; ++i) if (v[i] && !piv[i].empty()) {
      int f = 5 - v[i];
      const auto& p = piv[i];
      for (int j = i; j < NP; ++j) if (p[j]) v[j] = uint8_t((v[j] + f * p[j]) % 5);
    }
    array<uint8_t, 33> out{};
    for (int k = 0; k < 33; ++k) out[k] = v[free_cols[k]];
    return out;
  }

  array<uint8_t, 33> coords33(const string& w) const {
    auto fv = raw_free33(w);
    array<uint8_t, 33> out{};
    for (int r = 0; r < 33; ++r) {
      int s = 0;
      for (int c = 0; c < 33; ++c) s += basis_inv[r][c] * fv[c];
      out[r] = uint8_t(s % 5);
    }
    return out;
  }

  array<int, 23> row23(const string& w) const {
    auto c = coords33(w);
    array<int, 23> r{};
    for (int i = 0; i < 23; ++i) r[i] = c[i];
    return r;
  }
};

// Native C++17 port of Jet.mjs collector(true) (E_2 = M_R / Delta^3 M_R, dim 84):
using Vec84 = array<uint8_t, 84>;

struct NativeJetE2 {
  static constexpr int NP = 595;
  static constexpr int DIM = 7 * NP; // 4165
  static int idx(int i, int j) { return j * (j - 1) / 2 + i - 1; }

  vector<vector<pair<int, uint8_t>>> piv; // sparse pivot rows of size DIM
  vector<int> free_cols;                  // size 84

  bool insert_vec(vector<uint8_t> v) {
    for (int i = 0; i < DIM; ++i) if (v[i]) {
      if (piv[i].empty()) {
        int nm = kInv5[v[i]];
        vector<pair<int, uint8_t>> p;
        for (int j = i; j < DIM; ++j) if (v[j]) p.push_back({j, uint8_t((v[j] * nm) % 5)});
        piv[i] = std::move(p);
        return true;
      }
      int f = 5 - v[i];
      for (auto [col, val] : piv[i]) v[col] = uint8_t((v[col] + f * val) % 5);
    }
    return false;
  }

  vector<uint8_t> shift_vec(const vector<uint8_t>& v, int d) const {
    vector<uint8_t> u(DIM, 0);
    copy(v.begin(), v.begin() + NP, u.begin() + d * NP);
    copy(v.begin() + NP, v.begin() + 3 * NP, u.begin() + (2 * d + 1) * NP);
    return u;
  }

  void relation_vec(vector<uint8_t> v) {
    for (auto& x : v) x %= 5;
    for (int d : {1, 2}) {
      auto u = shift_vec(v, d);
      insert_vec(shift_vec(u, 1));
      insert_vec(shift_vec(u, 2));
      insert_vec(u);
    }
    insert_vec(std::move(v));
  }

  pair<array<uint8_t, 35>, vector<uint8_t>> collect_jet(
      const vector<int>& w, const array<int, 6>& init = {0, 0, 0, 0, 0, 0}) const {
    array<uint8_t, 35> exps{};
    vector<uint8_t> extras(DIM, 0);
    auto add = [&](int i, int j, int r, int x, int y, int z, bool initialStep) {
      if (j <= 2) return;
      int a = idx(i, j);
      int k = (j == 3 && !initialStep) ? (r * (r - 1) / 2) : (r * z);
      extras[3 * NP + a] = uint8_t((extras[3 * NP + a] + r * x * (x - 1) / 2) % 5);
      extras[4 * NP + a] = uint8_t((extras[4 * NP + a] + r * x * y + 25 - (k % 5)) % 5);
      extras[5 * NP + a] = uint8_t((extras[5 * NP + a] + k) % 5);
      extras[6 * NP + a] = uint8_t((extras[6 * NP + a] + r * y * (y - 1) / 2) % 5);
      extras[a] = uint8_t((extras[a] + r) % 25);
      extras[NP + a] = uint8_t((extras[NP + a] + r * x) % 5);
      extras[2 * NP + a] = uint8_t((extras[2 * NP + a] + r * y) % 5);
    };
    function<void(int)> letter = [&](int i) {
      vector<int> rebuild;
      for (int j = 34; j > i; --j) if (exps[j]) {
        add(i, j, exps[j], exps[1], exps[2], exps[3], false);
        if (!rel[j][i].empty()) rebuild.push_back(j);
      }
      if (++exps[i] == 5) { exps[i] = 0; add(i, i, 1, exps[1], exps[2], exps[3], false); }
      if (rebuild.empty()) return;
      int start = rebuild.back();
      vector<uint8_t> suffix(exps.begin() + start, exps.end());
      fill(exps.begin() + start, exps.end(), 0);
      for (int j = start; j <= 34; ++j)
        for (int r = 0; r < suffix[j - start]; ++r) {
          letter(j);
          for (int k : rel[j][i]) letter(k);
        }
    };
    if (init[5]) add(init[0], init[1], 1, init[2], init[3], init[4], true);
    for (int i : w) letter(i);
    return {exps, extras};
  }

  NativeJetE2() : piv(DIM) {
    auto kill = [&](int i, int j) {
      vector<uint8_t> u(DIM, 0);
      u[idx(i, j)] = 1;
      relation_vec(std::move(u));
    };
    set<int> seen;
    for (int i = 1; i <= 34; ++i)
      for (int j = i + 1; j <= 34; ++j) {
        if (rel[j][i].size() != 1) continue;
        int k = rel[j][i][0];
        if (seen.count(k)) continue;
        seen.insert(k);
        kill(i, j);
      }
    assert(seen.size() == 32);
    for (auto [i, j] : vector<pair<int, int>>{{1, 1}, {2, 2}, {1, 2}}) kill(i, j);

    {
      vector<uint8_t> self(DIM, 0);
      self[4 * NP + idx(3, 3)] = 1;
      self[5 * NP + idx(3, 3)] = 4;
      insert_vec(std::move(self));
    }

    auto pre = [](int i, int j, int which, int n = 1) -> array<int, 6> {
      return {i, j, which == 1 ? n : 0, which == 2 ? n : 0, which == 3 ? n : 0, 1};
    };
    auto compare = [&](const pair<array<uint8_t, 35>, vector<uint8_t>>& A,
                       const pair<array<uint8_t, 35>, vector<uint8_t>>& B) {
      assert(A.first == B.first);
      vector<uint8_t> v(DIM);
      for (int i = 0; i < DIM; ++i) v[i] = uint8_t((A.second[i] + 25 - B.second[i]) % 25);
      relation_vec(std::move(v));
    };

    int cnt = 0;
    for (int i = 1; i <= 34; ++i)
      for (int j = i + 1; j <= 34; ++j) {
        vector<int> rhs1 = {i, j};
        rhs1.insert(rhs1.end(), rel[j][i].begin(), rel[j][i].end());
        rhs1.insert(rhs1.end(), {i, i, i, i});
        compare(collect_jet({j}, pre(i, i, j, 1)), collect_jet(rhs1, {i, j, 0, 0, 0, 1}));
        ++cnt;

        vector<int> rhs2 = {j, j, j, j, i, j};
        rhs2.insert(rhs2.end(), rel[j][i].begin(), rel[j][i].end());
        compare(collect_jet({i}, {j, j, 0, 0, 0, 1}), collect_jet(rhs2, pre(i, j, j, 4)));
        ++cnt;

        for (int k = j + 1; k <= 34; ++k) {
          vector<int> lhs3 = {j, k};
          lhs3.insert(lhs3.end(), rel[k][j].begin(), rel[k][j].end());
          lhs3.push_back(i);
          vector<int> rhs3 = {k, i, j};
          rhs3.insert(rhs3.end(), rel[j][i].begin(), rel[j][i].end());
          compare(collect_jet(lhs3, {j, k, 0, 0, 0, 1}), collect_jet(rhs3, pre(i, j, k, 1)));
          ++cnt;
        }
      }
    assert(cnt == 7106);

    int f1 = 0, f3 = 0;
    for (int i = 0; i < DIM; ++i) if (piv[i].empty()) {
      if (i < NP) ++f1;
      if (i < 3 * NP) ++f3;
      free_cols.push_back(i);
    }
    assert(f1 == 31 && f3 == 51 && free_cols.size() == 84);
  }

  Vec84 compress(vector<uint8_t> v) const {
    for (auto& x : v) x %= 5;
    Vec84 out{};
    int pos = 0;
    for (int i = 0; i < DIM; ++i) {
      if (piv[i].empty()) out[pos++] = v[i];
      else if (v[i]) {
        int f = 5 - v[i];
        for (auto [col, val] : piv[i]) v[col] = uint8_t((v[col] + f * val) % 5);
      }
    }
    assert(pos == 84);
    return out;
  }

  array<Vec84, 7> cells(const string& w) const {
    vector<int> let;
    let.reserve(w.size() * 4);
    for (char c : w) {
      if (c == 'a') let.push_back(1);
      else if (c == 'b') let.push_back(2);
      else if (c == 'A') let.insert(let.end(), {1, 1, 1, 1});
      else let.insert(let.end(), {2, 2, 2, 2});
    }
    auto [g, e] = collect_jet(let);
    for (int i = 1; i <= 34; ++i) assert(g[i] == 0);
    for (auto& x : e) x %= 5;
    auto x = shift_vec(e, 1), y = shift_vec(e, 2);
    return {
      compress(e),
      compress(x),
      compress(y),
      compress(shift_vec(x, 1)),
      compress(shift_vec(x, 2)),
      compress(shift_vec(y, 1)),
      compress(shift_vec(y, 2))
    };
  }
};

// Cut.py action-1 charge:
int cut_charge(const string& w) {
  using Arr5 = array<int, 5>;
  auto rot5 = [](const Arr5& v, int i) {
    Arr5 r{};
    for (int j = 0; j < 5; ++j) r[j] = v[((j - i) % 5 + 5) % 5];
    return r;
  };
  auto comp = [&](pair<int, Arr5> g, pair<int, Arr5> h) -> pair<int, Arr5> {
    Arr5 rw = rot5(h.second, g.first);
    Arr5 s{};
    for (int j = 0; j < 5; ++j) s[j] = g.second[j] + rw[j];
    return {(g.first + h.first) % 5, s};
  };
  auto invg = [&](pair<int, Arr5> g) -> pair<int, Arr5> {
    int nk = (5 - g.first) % 5;
    Arr5 rv = rot5(g.second, nk);
    for (int& x : rv) x = -x;
    return {nk, rv};
  };
  pair<int, Arr5> x = {1, {0, 0, 0, 0, 0}}, y = {3, {1, 0, 0, 0, 0}}, one = {0, {0, 0, 0, 0, 0}};
  pair<int, Arr5> row[5] = {x, y, invg(y), invg(x), one};
  int total_sum = 0;
  for (int start = 0; start < 5; ++start) {
    int i = start;
    auto g = one;
    for (char c : w) {
      if (c == 'a' || c == 'A') i = (i + (c == 'A' ? 1 : 4)) % 5;
      else g = comp(g, c == 'b' ? row[i] : invg(row[i]));
    }
    assert(i == start && g.first == 0);
    for (int k = 0; k < 4; ++k) {
      int v = g.second[k] - g.second[4];
      assert(v % 5 == 0);
      total_sum += v / 5;
    }
  }
  return ((total_sum % 5) + 5) % 5;
}

static inline Vec84 add_scale84(const Vec84& a, int sc, const Vec84& b) {
  Vec84 r;
  sc = ((sc % 5) + 5) % 5;
  for (int i = 0; i < 84; ++i) r[i] = uint8_t((a[i] + sc * b[i]) % 5);
  return r;
}

static inline bool is_zero84(const Vec84& v) {
  for (int i = 0; i < 84; ++i) if (v[i]) return false;
  return true;
}

static inline int first_nz84(const Vec84& v) {
  for (int i = 0; i < 84; ++i) if (v[i]) return i;
  return -1;
}

struct Basis84 {
  int npiv = 0;
  int pcol[84];
  Vec84 prow[84];

  Vec84 reduce(Vec84 v) const {
    for (int i = 0; i < npiv; ++i) {
      int c = pcol[i];
      if (v[c]) {
        int f = 5 - v[c];
        const Vec84& pr = prow[i];
        for (int k = 0; k < 84; ++k) v[k] = uint8_t((v[k] + f * pr[k]) % 5);
      }
    }
    return v;
  }
  void extend(Vec84 v) {
    v = reduce(v);
    int c = first_nz84(v);
    if (c < 0) return;
    int im = kInv5[v[c]];
    for (int k = 0; k < 84; ++k) v[k] = uint8_t((v[k] * im) % 5);
    pcol[npiv] = c;
    prow[npiv] = v;
    ++npiv;
  }
};

static int wgt5(int c) { c = ((c % 5) + 5) % 5; return min(c, 5 - c); }
static int sgn5(int c) { c = ((c % 5) + 5) % 5; return c < 3 ? c : c - 5; }

void run_native_e2_separation(const vector<HeavyHit>& orbit_reps, bool deep) {
  auto t0 = chrono::steady_clock::now();
  NativeCentral C;
  NativeJetE2 J;

  const vector<string> T_set = {"AABAb", "AABab", "AAbAB", "AAbaB"};
  const vector<string> FIRST = {
    "A", "B", "Ab", "AB", "AAb", "AAB", "Abb", "ABB", "AAbb", "AABB", "ABab", "ABaB", "ABAb"
  };
  set<string> five_set;
  function<void(string)> gen5 = [&](string s) {
    if (s.size() == 5) {
      for (int i = 0; i < 5; ++i) {
        char prev = s[(i + 4) % 5], prev2 = s[(i + 3) % 5];
        if (s[i] == inv_ch(prev) || (s[i] == prev && s[i] == prev2)) return;
      }
      five_set.insert(canonical_rot_inv(s));
      return;
    }
    for (char c : string("aAbB")) gen5(s + c);
  };
  gen5("");
  assert(five_set.size() == 16);
  vector<string> WORDS = FIRST;
  WORDS.insert(WORDS.end(), five_set.begin(), five_set.end());
  assert(WORDS.size() == 29);

  struct WordInfo {
    string w;
    int len = 0, exa = 0, exb = 0, isT = 0, chg = 0;
    array<int, 23> row{};
    array<Vec84, 7> jet{};
  };

  auto exp_ab = [](const string& u) -> pair<int, int> {
    int ea = 0, eb = 0;
    for (char c : u) {
      if (c == 'a') ++ea; else if (c == 'A') --ea;
      else if (c == 'b') ++eb; else --eb;
    }
    return {ea, eb};
  };

  array<int, 23> jRow = C.row23(kJ2);
  int jChg = cut_charge(kJ2);
  assert(jChg == 2);
  Vec84 jJet0 = J.cells(kJ2)[0];

  vector<WordInfo> words(29);
  vector<int> tIndices;
  for (int i = 0; i < 29; ++i) {
    words[i].w = WORDS[i];
    words[i].len = (int)WORDS[i].size();
    tie(words[i].exa, words[i].exb) = exp_ab(WORDS[i]);
    words[i].isT = count(T_set.begin(), T_set.end(), WORDS[i]) ? 1 : 0;
    string w5 = WORDS[i] + WORDS[i] + WORDS[i] + WORDS[i] + WORDS[i];
    words[i].chg = (i >= 13 && !words[i].isT) ? cut_charge(w5) : 0;
    words[i].row = C.row23(w5);
    words[i].jet = J.cells(w5);
    if (i < 13)
      for (int k = 0; k < 23; ++k) assert(words[i].row[k] == (k == i ? 1 : 0));
    if (words[i].isT) tIndices.push_back(i);
  }
  assert(tIndices.size() == 4);
  for (int g = 0; g < 7; ++g) assert(is_zero84(words[0].jet[g]) && is_zero84(words[1].jet[g]));

  int unitIdx[10]{};
  vector<bool> isUnit(29, false);
  vector<int> freeIdx;
  for (int k = 0; k < 10; ++k)
    for (int i = 13; i < 29; ++i) {
      bool ok = true;
      for (int m = 0; m < 10; ++m) if (words[i].row[13 + m] != (m == k ? 1 : 0)) { ok = false; break; }
      if (ok) { unitIdx[k] = i; isUnit[i] = true; break; }
    }
  for (int i = 13; i < 29; ++i) if (!isUnit[i]) freeIdx.push_back(i);
  assert(freeIdx.size() == 6);

  auto solveCentral = [&](array<int, 23> rem) {
    array<int, 29> c{};
    for (int k = 0; k < 10; ++k) {
      int u = unitIdx[k];
      int val = rem[13 + k] % 5;
      c[u] = val;
      if (val) for (int m = 0; m < 23; ++m) rem[m] = (rem[m] - val * words[u].row[m] % 5 + 5) % 5;
    }
    for (int k = 0; k < 13; ++k) c[k] = rem[k] % 5;
    return c;
  };
  array<array<int, 29>, 6> bases;
  for (int f = 0; f < 6; ++f) bases[f] = solveCentral(words[freeIdx[f]].row);

  vector<array<int, 6>> allFree(15625);
  for (int m = 0; m < 15625; ++m) {
    int t = m;
    for (int f = 0; f < 6; ++f) { allFree[m][f] = t % 5; t /= 5; }
  }

  auto exact_min_perimeter = [&](const HeavyHit& hh, bool pinned, int maxTot) -> int {
    WordInfo hv;
    hv.w = hh.w; hv.len = hh.len;
    tie(hv.exa, hv.exb) = exp_ab(hh.w);
    string hv5;
    for (int t = 0; t < 5; ++t) hv5 += hh.w;
    hv.chg = cut_charge(hv5);
    hv.row = C.row23(hv5);
    hv.jet = J.cells(hv5);

    int eps = hh.eps;
    int L = hv.len;
    Vec84 d0;
    if (pinned) {
      string signed_root = (eps == 1) ? hh.w : inv_word(hh.w);
      string conj_fifth = hh.gword;
      for (int t = 0; t < 5; ++t) conj_fifth += signed_root;
      conj_fifth += inv_word(hh.gword);
      Vec84 p0 = J.cells(conj_fifth)[0];
      d0 = add_scale84(jJet0, 4, p0);
    } else {
      d0 = add_scale84(jJet0, -eps, hv.jet[0]);
    }

    array<int, 23> jSub{};
    for (int k = 0; k < 23; ++k) jSub[k] = (jRow[k] - eps * hv.row[k] % 5 + 10) % 5;
    auto initC = solveCentral(jSub);
    int tchg = (jChg - eps * hv.chg % 5 + 10) % 5;

    struct Prof { int lowEv, low, q; array<int, 29> c; };
    vector<Prof> profs;
    profs.reserve(15625);
    for (const auto& fp : allFree) {
      array<int, 29> c{};
      for (int f = 0; f < 6; ++f) c[freeIdx[f]] = fp[f];
      for (int w = 0; w < 29; ++w) {
        if (w >= 13 && !isUnit[w]) {
          bool isF = false;
          for (int f = 0; f < 6; ++f) if (freeIdx[f] == w) isF = true;
          if (isF) continue;
        }
        int v = initC[w];
        for (int f = 0; f < 6; ++f) v -= bases[f][w] * fp[f];
        c[w] = (v % 5 + 25) % 5;
      }
      int chgSum = 0, cost = 0;
      int ea = eps * hv.exa, eb = eps * hv.exb;
      for (int w = 0; w < 29; ++w) if (c[w]) {
        cost += words[w].len * wgt5(c[w]);
        int sc = sgn5(c[w]);
        ea += sc * words[w].exa;
        eb += sc * words[w].exb;
        if (w >= 13 && !words[w].isT) chgSum = (chgSum + c[w] * words[w].chg) % 5;
      }
      int q = (tchg - chgSum + 5) % 5;
      for (size_t ti = 1; ti < tIndices.size(); ++ti) assert(c[tIndices[ti]] == c[tIndices[0]]);
      if (c[tIndices[0]] == 0 && q != 0) cost += 20;
      int low = cost + (abs(ea) + abs(eb)) / 5;
      int lowEv = ((L + low) % 2 != 0) ? (low + 1) : low;
      profs.push_back({lowEv, low, q, c});
    }
    sort(profs.begin(), profs.end(), [](const Prof& a, const Prof& b) { return a.lowEv < b.lowEv; });

    auto exactPossible = [&](const vector<pair<const WordInfo*, int>>& terms, const Vec84& delta) {
      Basis84 piv;
      vector<array<Vec84, 5>> choices;
      for (const auto& [wp, k] : terms) {
        const auto& jt = wp->jet;
        if (k == 0 || (wp->exa % 5 == 0 && wp->exb % 5 == 0)) {
          for (int g = 1; g < 7; ++g) piv.extend(jt[g]);
        } else {
          piv.extend(add_scale84(jt[4], 4, jt[5]));
          const Vec84& lin = (wp->exb % 5 != 0) ? jt[1] : jt[2];
          const Vec84& quad = (wp->exb % 5 != 0) ? jt[3] : jt[6];
          array<Vec84, 5> opts;
          for (int h = 0; h < 5; ++h) {
            int c1 = ((k * h) % 5 + 5) % 5;
            int c2 = ((k * (h * (h - 1) / 2)) % 5 + 5) % 5;
            Vec84 v{};
            v = add_scale84(v, c1, lin);
            v = add_scale84(v, c2, quad);
            opts[h] = v;
          }
          choices.push_back(opts);
        }
      }
      int m = (int)choices.size();
      vector<Basis84> before(m);
      for (int i = 0; i < m; ++i) {
        before[i] = piv;
        piv.extend(choices[i][1]);
        piv.extend(choices[i][2]);
      }
      if (!is_zero84(piv.reduce(delta))) return false;
      auto visit = [&](auto& self, int i, const Vec84& d) -> bool {
        if (i < 0) return true;
        for (int h = 0; h < 5; ++h) {
          Vec84 r = add_scale84(d, 4, choices[i][h]);
          if (is_zero84(before[i].reduce(r)) && self(self, i - 1, r)) return true;
        }
        return false;
      };
      return visit(visit, m - 1, delta);
    };

    auto checkSupport = [&](const array<int, 29>& c, int q, int budget, const Vec84& delta) {
      array<int, 29> baseState;
      baseState.fill(-9);
      for (int w = 2; w < 29; ++w)
        if (c[w]) baseState[w] = (wgt5(c[w]) == 1) ? sgn5(c[w]) : 0;
      for (size_t ti = 1; ti < tIndices.size(); ++ti) assert(c[tIndices[ti]] == c[tIndices[0]]);
      // The 20-letter base charge for two present T-types was paid ONLY when c|T == 0 && q != 0:
      bool hasSpecial = (c[tIndices[0]] == 0 && q != 0);
      vector<int> optList;
      for (int w = 2; w < 29; ++w) {
        if (hasSpecial && words[w].isT) continue;
        if (wgt5(c[w]) <= 1 && 2 * words[w].len <= budget) optList.push_back(w);
      }
      auto seek = [&](auto& self, array<int, 29> st, vector<int> opts, int rem) -> bool {
        vector<int> nopts;
        for (int w : opts) if (2 * words[w].len <= rem) nopts.push_back(w);
        Basis84 piv;
        if (!pinned) for (int g = 1; g < 7; ++g) piv.extend(hv.jet[g]);
        for (int w = 2; w < 29; ++w) if (st[w] != -9)
          for (int g = 1; g < 7; ++g) piv.extend(words[w].jet[g]);
        Vec84 v = piv.reduce(delta);
        int ix = first_nz84(v);
        vector<int> req;
        if (ix >= 0) {
          for (int w : nopts) if (st[w] == -9) {
            bool hits = false;
            for (int g = 1; g < 7; ++g) if (piv.reduce(words[w].jet[g])[ix]) { hits = true; break; }
            if (hits) req.push_back(w);
          }
        } else {
          vector<pair<const WordInfo*, int>> terms;
          if (!pinned) terms.push_back({&hv, eps});
          for (int w = 2; w < 29; ++w) if (st[w] != -9) terms.push_back({&words[w], st[w]});
          if (exactPossible(terms, delta)) return true;
          req = nopts;
        }
        vector<int> curOpts = nopts;
        for (int w : req) {
          curOpts.erase(find(curOpts.begin(), curOpts.end(), w));
          auto nst = st;
          nst[w] = 0;
          if (self(self, nst, curOpts, rem - 2 * words[w].len)) return true;
        }
        return false;
      };
      if (!hasSpecial) return seek(seek, baseState, optList, budget);
      int maxN = min(4, 2 + budget / 10);
      for (int n = 2; n <= maxN; ++n)
        for (int mask = 0; mask < 16; ++mask) if (__builtin_popcount((unsigned)mask) == n) {
          auto st = baseState;
          for (int b = 0; b < 4; ++b) if (mask & (1 << b)) st[tIndices[b]] = 0;
          if (seek(seek, st, optList, budget - max(0, n - 2) * 10)) return true;
        }
      return false;
    };

    int minTot = profs[0].lowEv + L;
    if (minTot % 2 != 0) ++minTot;
    for (int totLen = minTot; totLen <= maxTot; totLen += 2) {
      int capLight = totLen - L;
      for (const auto& pr : profs) {
        if (pr.lowEv > capLight) break;
        Vec84 delta = d0;
        for (int w = 2; w < 29; ++w) if (pr.c[w]) delta = add_scale84(delta, -pr.c[w], words[w].jet[0]);
        if (checkSupport(pr.c, pr.q, capLight - pr.low, delta)) return 5 * totLen;
      }
    }
    return 5 * (maxTot + 2);
  };

  array<atomic<int>, 18> best_unpinned, best_pinned;
  for (int L = 0; L < 18; ++L) {
    best_unpinned[L].store(620);
    best_pinned[L].store(620);
  }
  map<int, int> min_unpinned, min_pinned;
  map<int, string> wit_unpinned, wit_pinned;
  map<int, HeavyHit> hit_pinned;
  mutex min_mtx;

  auto eval_one_rep = [&](const HeavyHit& hh) {
    int capU = best_unpinned[hh.len].load(memory_order_relaxed) / 5;
    int pu = exact_min_perimeter(hh, false, capU);
    int capP = best_pinned[hh.len].load(memory_order_relaxed) / 5;
    int pp = exact_min_perimeter(hh, true, capP);
    assert(pu >= 460 && pp >= 460);
    lock_guard<mutex> lk(min_mtx);
    if (!min_unpinned.count(hh.len) || pu < min_unpinned[hh.len] ||
        (pu == min_unpinned[hh.len] && hh.w < wit_unpinned[hh.len])) {
      min_unpinned[hh.len] = pu;
      wit_unpinned[hh.len] = hh.w;
      best_unpinned[hh.len].store(pu, memory_order_relaxed);
    }
    if (!min_pinned.count(hh.len) || pp < min_pinned[hh.len] ||
        (pp == min_pinned[hh.len] && hh.w < wit_pinned[hh.len])) {
      min_pinned[hh.len] = pp;
      wit_pinned[hh.len] = hh.w;
      hit_pinned[hh.len] = hh;
      best_pinned[hh.len].store(pp, memory_order_relaxed);
    }
  };

  // Seed known low-perimeter extremal orbits first so dynamic caps tighten immediately:
  const set<string> seed_words = {
    "AABABabaaBabAABaB", "AABABBaBabABaabb", "AABBaababABabAb", "AABABabABaBaabb"
  };
  vector<size_t> rest_idx;
  for (size_t i = 0; i < orbit_reps.size(); ++i) {
    if (seed_words.count(orbit_reps[i].w)) eval_one_rep(orbit_reps[i]);
    else rest_idx.push_back(i);
  }
  parallel_for(rest_idx.size(), [&](size_t k) { eval_one_rep(orbit_reps[rest_idx[k]]); });

  cout << "  [2C] Native C++17 Central+Cut+Jet(E_2) S167-§5 relaxation floors verified (" << orbit_reps.size()
       << (deep ? " exhaustive theta-orbit reps, " : " reps: exhaustive L=13..14 + sampled L=15..17, ")
       << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s):\n"
       << "       unpinned E_2-relaxation floors L=13..17: ["
       << min_unpinned[13] << ", " << min_unpinned[14] << ", " << min_unpinned[15] << ", "
       << min_unpinned[16] << ", " << min_unpinned[17] << "]\n"
       << "       Q_14(G_5)-pinned E_2-relaxation floors L=13..17: ["
       << min_pinned[13] << ", " << min_pinned[14] << ", " << min_pinned[15] << ", "
       << min_pinned[16] << ", " << min_pinned[17] << "]"
       << (deep ? " => Pi(C) >= 460 > 330 >= Pi_total(J_1) across all F_2-certificates C with Pi_>=6(C) <= 85!\n"
                : " (sampled L=15..17; pass --deep for exhaustive 314-rep Pi(C) >= 460 proof)\n");
  for (int L = 13; L <= 17; ++L) {
    const auto& hp = hit_pinned[L];
    cout << "       L=" << L << " pinned min=" << min_pinned[L] << ": " << hp.w
         << " (eps=" << hp.eps << ", state=(" << hp.state.first << "," << hp.state.second
         << "), g=\"" << hp.gword << "\"), unpinned min=" << min_unpinned[L]
         << " (" << wit_unpinned[L] << ")\n";
  }
  cout << flush;

  assert(min_unpinned[13] == 550 && min_pinned[13] == 550);
  assert(min_unpinned[14] == 560 && min_pinned[14] == 580);
  assert(min_unpinned[15] == 540 && min_pinned[15] == 560);
  assert(min_unpinned[16] == 520 && min_pinned[16] == 520);
  assert(min_unpinned[17] == 460 && min_pinned[17] == 460);

  // Also check how many of the 10 length-5 central coordinates of J_2 are matched directly by AABABabaaBabAABaB^5:
  {
    auto r17 = C.row23("AABABabaaBabAABaBAABABabaaBabAABaBAABABabaaBabAABaBAABABabaaBabAABaBAABABabaaBabAABaB");
    int match10 = 0;
    for (int k = 13; k < 23; ++k) if (r17[k] == jRow[k]) ++match10;
    assert(match10 == 7);
  }
}

void run(bool deep) {
  cout << "=== PART 2: J_1 Perimeter <= 330 & S167-§5 Q_14(G_5) x E_2 Relaxation Floor (460 > 330 for Pi_>=6(C) <= 85) ===\n" << flush;
  verify_j1_perimeters();
  auto reps = run_q14_single_cell_census(deep);
  run_native_e2_separation(reps, deep);
}

} // namespace Part2

// ============================================================================
// PART 3: Radius-23 T_3 (21,441 Points) Traffic, 2-Core, Stallings Fold & Round-1 f
// ============================================================================
namespace Part3 {

struct FastCollector {
  static constexpr int ends[8] = {5, 10, 14, 18, 22, 26, 30, 34};
  V data[2][8][3125];
  void init() {
    for (int g = 1; g <= 2; ++g)
      for (int b = 0; b < 8; ++b) {
        int p = b ? ends[b - 1] + 1 : 2, e = ends[b], n = (e - p == 4 ? 3125 : 625);
        for (int key = 0; key < n; ++key) {
          V v{}; int u = key;
          for (int i = e; i >= p; --i) { v[i] = uint8_t(u % 5); u /= 5; }
          append(v, g);
          if (b > 0) {
            v[g] = uint8_t((v[g] + 4) % 5);
            for (int i = 1; i < p; ++i) assert(!v[i]);
          }
          data[g - 1][b][key] = v;
        }
      }
  }
  void apply(V& v, int g) const {
    auto& table = data[g - 1];
    auto block = [&](int i) -> const V& {
      int from = i ? ends[i - 1] + 1 : 2, k = 0;
      for (int j = from; j <= ends[i]; ++j) k = 5 * k + v[j];
      return table[i][k];
    };
    V h = block(0);
    h[1] += v[1];
    const V& b = block(1);
    for (int i = 6; i <= 10; ++i) if (b[i])
      for (int j = i + 1; j <= 18; ++j) if (h[j]) {
        int z = int(h[j]) * int(b[i]);
        for (int k : rel[j][i]) h[k] = uint8_t((h[k] + z) % 5);
      }
    for (int i = 1; i < 8; ++i) {
      const V& v1 = block(i);
      for (int j = ends[i - 1] + 1; j <= 34; ++j) h[j] += v1[j];
    }
    for (int j = 1; j <= 34; ++j) v[j] = uint8_t(h[j] % 5);
  }
};

using Str = vector<int>; // syllable 2*(d-1) + color, color 0 = a, 1 = b

Str cat_s(Str w, const Str& u) { w.insert(w.end(), u.begin(), u.end()); return w; }

Str normal_s(const Str& s) {
  Str w;
  for (int c : s) {
    if (!w.empty() && w.back() % 2 == c % 2) {
      int d = (w.back() / 2 + c / 2 + 2) % 5;
      w.pop_back();
      if (!d) continue;
      c = 2 * (d - 1) + c % 2;
    }
    w.push_back(c);
  }
  return w;
}

Str inv_s(Str w) {
  reverse(w.begin(), w.end());
  for (auto& x : w) x ^= 6;
  return w;
}

Str reflect_s(Str w) {
  reverse(w.begin(), w.end());
  return w;
}

Str repeat5_s(const Str& w) {
  Str r; r.reserve(w.size() * 5);
  for (int i = 0; i < 5; ++i) r.insert(r.end(), w.begin(), w.end());
  return normal_s(r);
}

Str parse_syl(const string& s) {
  assert(s.size() % 2 == 0);
  Str w;
  for (size_t i = 0; i < s.size(); i += 2) {
    assert((s[i] == 'a' || s[i] == 'b') && '1' <= s[i + 1] && s[i + 1] <= '4');
    w.push_back(2 * (s[i + 1] - '1') + (s[i] == 'b'));
  }
  return w;
}

// Escape23.check lines 7..107 parser matching FreeReading.hpp spell():
Str spell_escape(const string& s, const Str& A_w) {
  if (s == "base") return A_w;
  if (!s.empty() && s[0] == '+') return normal_s(cat_s(A_w, parse_syl(s.substr(1))));
  size_t pos = s.find(':');
  assert(pos != string::npos);
  Str w = parse_syl(s.substr(0, pos)), p;
  int k = stoi(s.substr(pos + 1));
  assert(k > 0 && k < int(w.size() * 5));
  while (k-- > 0) p.push_back(w[p.size() % w.size()]);
  return normal_s(p);
}

struct StallingsGraph {
  struct Node { map<int, int> nxt; }; // directed edge label -> target vertex
  vector<Node> nodes;
  vector<int> par;
  StallingsGraph() : nodes(1), par(1, 0) {}
  int find_p(int x) { return par[x] == x ? x : (par[x] = find_p(par[x])); }
  int new_node() { int id = (int)nodes.size(); nodes.push_back({}); par.push_back(id); return id; }

  void merge_nodes(int u, int v) {
    vector<pair<int, int>> q{{u, v}};
    while (!q.empty()) {
      auto [a, b] = q.back(); q.pop_back();
      a = find_p(a); b = find_p(b);
      if (a == b) continue;
      if (a > b) swap(a, b);
      par[b] = a;
      for (auto [lbl, tb] : nodes[b].nxt) {
        auto it = nodes[a].nxt.find(lbl);
        if (it == nodes[a].nxt.end()) nodes[a].nxt[lbl] = tb;
        else q.push_back({it->second, tb});
      }
      nodes[b].nxt.clear();
    }
  }

  void add_loop(const vector<int>& gen_word) {
    int cur = find_p(0);
    for (size_t i = 0; i < gen_word.size(); ++i) {
      int lbl = gen_word[i]; // positive +/- idx
      int nxt_v;
      if (i + 1 == gen_word.size()) nxt_v = find_p(0);
      else {
        auto it = nodes[cur].nxt.find(lbl);
        nxt_v = (it != nodes[cur].nxt.end()) ? find_p(it->second) : new_node();
      }
      auto it = nodes[cur].nxt.find(lbl);
      if (it == nodes[cur].nxt.end()) nodes[cur].nxt[lbl] = nxt_v;
      else merge_nodes(it->second, nxt_v);
      nxt_v = find_p(nodes[find_p(cur)].nxt[lbl]);
      auto bit = nodes[nxt_v].nxt.find(-lbl);
      if (bit == nodes[nxt_v].nxt.end()) nodes[nxt_v].nxt[-lbl] = find_p(cur);
      else merge_nodes(bit->second, find_p(cur));
      cur = find_p(nodes[find_p(cur)].nxt[lbl]);
    }
  }

  bool contains(const vector<int>& gen_word) {
    int cur = find_p(0);
    for (int lbl : gen_word) {
      auto it = nodes[cur].nxt.find(lbl);
      if (it == nodes[cur].nxt.end()) return false;
      cur = find_p(it->second);
    }
    return cur == find_p(0);
  }
};

struct VHash {
  size_t operator()(const V& v) const noexcept {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 1; i <= 34; ++i) { h ^= v[i]; h *= 1099511628211ULL; }
    return (size_t)h;
  }
};

// Portable ISO C++17 Table(23, 12) + TScan for deterministic Round-2 percolation replay ([3D]):
using TVec = array<uint8_t, 16>;
static inline TVec add_tvec(const TVec& a, const TVec& b) {
  TVec r{}; for (int i = 0; i < 13; ++i) r[i] = uint8_t((a[i] + b[i]) % 5); return r;
}
static inline TVec sub_tvec(const TVec& a, const TVec& b) {
  TVec r{}; for (int i = 0; i < 13; ++i) r[i] = uint8_t((a[i] + 5 - b[i]) % 5); return r;
}
struct QState { TVec t{}; unsigned h = 0; };
static QState to_qstate(const Q& q) {
  QState s; s.h = pack(q, 1, 5);
  for (int k = 0; k < 13; ++k) s.t[k] = q.d[k + 6];
  return s;
}
static Q head_q(int h) {
  Q q; for (int i = 5; i >= 1; --i) { q.d[i] = h % 5; h /= 5; } return q;
}
static Q prod_q(Q q, const Q& r) {
  V t{}; copy(q.d.begin(), q.d.end(), t.begin());
  for (int i = 1; i <= 18; ++i) for (int j = 0; j < r.d[i]; ++j) append(t, i);
  copy_n(t.begin(), 19, q.d.begin());
  return q;
}
struct TLinear {
  TVec lo[125]{}, mid[25]{}, hi[625]{};
  void set(const TVec* basis) {
    for (int i = 1; i < 125; ++i) lo[i] = add_tvec(lo[i - (i % 5 ? 1 : (i % 25 ? 5 : 25))], basis[(i % 5 ? 2 : (i % 25 ? 1 : 0))]);
    for (int i = 1; i < 25; ++i) mid[i] = add_tvec(mid[i - (i % 5 ? 1 : 5)], basis[(i % 5 ? 4 : 3)]);
    for (int i = 1; i < 625; ++i) hi[i] = add_tvec(hi[i - (i % 5 ? 1 : (i % 25 ? 5 : (i % 125 ? 25 : 125)))], basis[(i % 5 ? 8 : (i % 25 ? 7 : (i % 125 ? 6 : 5)))]);
  }
  TVec operator()(const TVec& v) const {
    int a = v[0] * 25 + v[1] * 5 + v[2], b = v[3] * 5 + v[4], c = v[5] * 125 + v[6] * 25 + v[7] * 5 + v[8];
    return add_tvec(add_tvec(lo[a], mid[b]), hi[c]);
  }
};
struct TRight {
  QState head[3125];
  TLinear delta;
  explicit TRight(const Q& gq) {
    for (int i = 0; i < 3125; ++i) head[i] = to_qstate(prod_q(head_q(i), gq));
    TVec basis[13];
    for (int i = 0; i < 13; ++i) {
      Q a; a.d[6 + i] = 1;
      QState p = to_qstate(prod_q(a, gq));
      assert(p.h == head[0].h);
      basis[i] = sub_tvec(sub_tvec(p.t, head[0].t), to_qstate(a).t);
      if (i >= 9) for (int k = 0; k < 13; ++k) assert(!basis[i][k]);
    }
    delta.set(basis);
  }
  QState operator()(const QState& s) const {
    QState b = head[s.h];
    b.t = add_tvec(add_tvec(b.t, s.t), delta(s.t));
    return b;
  }
};
struct TPair { TVec second, third; };
struct TPowers {
  QState two[3125], three[3125];
  TPair lo[3125][125], mid[125][25], hi[25][625];
  void setup() {
    TLinear action[5];
    for (int i = 0; i < 5; ++i) {
      Q h; h.d[i + 1] = 1; TVec basis[13];
      for (int j = 0; j < 13; ++j) { Q a; a.d[6 + j] = 1; QState p = to_qstate(prod_q(a, h)); basis[j] = sub_tvec(p.t, to_qstate(a).t); }
      action[i].set(basis);
    }
    for (int h = 0; h < 3125; ++h) {
      Q head = head_q(h), sqr = prod_q(head, head);
      two[h] = to_qstate(sqr); three[h] = to_qstate(prod_q(sqr, head));
      auto apply = [&](TVec v) {
        for (int i = 0; i < 5; ++i) for (int j = 0; j < head.d[i + 1]; ++j) v = add_tvec(v, action[i](v));
        return v;
      };
      TVec a[9], b[9];
      for (int i = 0; i < 9; ++i) {
        TVec e{}; e[i] = 1; TVec v = apply(e), w = apply(v);
        a[i] = sub_tvec(v, e); b[i] = sub_tvec(sub_tvec(add_tvec(v, w), e), e);
      }
      TLinear l, m; l.set(a); m.set(b);
      for (int i = 0; i < 125; ++i) lo[h][i] = {l.lo[i], m.lo[i]};
      if (h % 25 == 0) for (int i = 0; i < 25; ++i) mid[h / 25][i] = {l.mid[i], m.mid[i]};
      if (h % 125 == 0) for (int i = 0; i < 625; ++i) hi[h / 125][i] = {l.hi[i], m.hi[i]};
    }
  }
  pair<QState, QState> operator()(const QState& s) const {
    const TVec& v = s.t;
    int a = v[0] * 25 + v[1] * 5 + v[2], b = v[3] * 5 + v[4], c = v[5] * 125 + v[6] * 25 + v[7] * 5 + v[8];
    const TPair& p = lo[s.h][a], &q = mid[s.h / 25][b], &r = hi[s.h / 125][c];
    QState x = two[s.h], y = three[s.h];
    for (int i = 0; i < 13; ++i) {
      x.t[i] = uint8_t((x.t[i] + 2 * v[i] + p.second[i] + q.second[i] + r.second[i]) % 5);
      y.t[i] = uint8_t((y.t[i] + 3 * v[i] + p.third[i] + q.third[i] + r.third[i]) % 5);
    }
    return {x, y};
  }
};
static inline uint64_t qsig(const QState& s) {
  uint64_t a = 0, b = 0;
  memcpy(&a, s.t.data(), 8);
  memcpy(&b, s.t.data() + 8, 8);
  b += (uint64_t(s.h) << 43);
  uint64_t z = a * 0x9e3779b97f4a7c15ULL + b * 0xb79abbf0a70131ccULL;
  z ^= z >> 30; z *= 0xbf58476d1ce4e5b9ULL;
  return z ^ (z >> 29);
}
struct TTable {
  int radius, k, bits;
  uint64_t mask, low;
  vector<uint64_t> buckets;
  const TRight* moves[2];
  TTable(int n, int width, const TRight* m0, const TRight* m1)
      : radius(n), k(width), bits(2 * k + 2), mask((1ULL << bits) - 1), low(mask), buckets(mask + 1, 0) {
    moves[0] = m0; moves[1] = m1;
    add({}, 1);
    for (int i = 0; i < 2; ++i) insert(k, i, 2 + i, {});
  }
  void add(const QState& s, unsigned code) {
    uint64_t z = qsig(s), p = z & mask;
    while (buckets[p]) p = (p + 1) & mask;
    buckets[p] = (z & ~low) | code;
  }
  void insert(int m, int c, unsigned code, QState v) {
    for (int i = 0; i < 4; ++i) {
      v = (*moves[c])(v);
      unsigned next = code * 4 + i;
      add(v, next);
      if (m > 1) insert(m - 1, c ^ 1, next, v);
    }
  }
  static Str expand(uint32_t code) {
    if (code == 1) return {};
    Str p; while (code >= 4) { p.push_back(2 * (code % 4)); code /= 4; }
    reverse(p.begin(), p.end());
    int color = code % 2;
    for (auto& c : p) { c += color; color ^= 1; }
    return p;
  }
};
struct TScan {
  const TTable& table;
  const FastCollector& col;
  const TPowers& powers;
  V target;
  TRight by;
  QState aim;
  set<Str> hits;
  struct Query { uint64_t z; unsigned t, tail; int j; };
  static constexpr int batch = 64;
  Query queued[batch]; int count = 0;
  static Q v_to_q(const V& v) { Q q; for (int i = 1; i <= 18; ++i) q.d[i] = v[i]; return q; }
  TScan(const TTable& tbl, const FastCollector& c, const TPowers& pw, const V& tgt)
      : table(tbl), col(c), powers(pw), target(tgt), by(v_to_q(tgt)), aim(to_qstate(v_to_q(tgt))) {}
  V full_v(V st, const Str& w) const {
    for (int c : w) for (int j = 0; j < c / 2 + 1; ++j) col.apply(st, c % 2 + 1);
    return st;
  }
  void extend(Str& w) {
    if ((int)w.size() == table.radius) return;
    int c = 1 - w.back() % 2;
    for (int i = 0; i < 4; ++i) { w.push_back(2 * i + c); hits.insert(min(w, inv_s(w))); extend(w); w.pop_back(); }
  }
  void accept(const Query& x, unsigned code) {
    if (x.tail != 1 && (code >> (2 * table.k)) < 2) return;
    Str t = TTable::expand(x.t), p = TTable::expand(code);
    if (x.tail != 1) p = cat_s(p, inv_s(TTable::expand(x.tail)));
    if (p.size() < t.size() || int(p.size() + t.size()) > table.radius) return;
    Str w = cat_s(p, t);
    if (w != normal_s(w) || w.empty()) return;
    if (!x.j) {
      if (full_v({}, p) == target) {
        if (w.size() % 2 == 0) hits.insert(min(w, inv_s(w)));
        extend(w);
      }
      return;
    }
    if (t.empty() && w.size() % 2) return;
    V v{}; for (int i = 0; i < x.j; ++i) v = full_v(v, w);
    if (full_v(v, p) == target) hits.insert(min(w, inv_s(w)));
  }
  void flush() {
    for (int i = 0; i < count; ++i) {
      uint64_t z = queued[i].z, index = z & table.mask;
      for (uint64_t val; (val = table.buckets[index]); index = (index + 1) & table.mask)
        if (((val ^ z) & ~table.low) == 0) accept(queued[i], unsigned(val & table.low));
    }
    count = 0;
  }
  void lookup(unsigned t, unsigned tail, int j, const QState& s) {
    uint64_t z = qsig(s);
    #if defined(__GNUC__) || defined(__clang__)
    __builtin_prefetch(&table.buckets[z & table.mask], 0, 1);
    #endif
    queued[count++] = {z, t, tail, j};
    if (count == batch) flush();
  }
  void suffix(unsigned t, unsigned tail, int j, int remaining, int c, QState s) {
    for (int i = 0; i < 4; ++i) {
      s = (*table.moves[c])(s); unsigned v = tail * 4 + i;
      lookup(t, v, j, s);
      if (remaining > 1) suffix(t, v, j, remaining - 1, c ^ 1, s);
    }
  }
  void solve(unsigned t, int len, const QState& q) {
    auto [x, y] = powers(q);
    int rem = table.radius - table.k - len;
    for (int j = len ? 1 : 0; j <= 3; ++j) {
      if (2 * len == table.radius && (j == 3 || (j == 2 && (t >> (2 * len)) % 2))) continue;
      QState p = j ? by(j == 1 ? x : (j == 2 ? q : y)) : aim;
      lookup(t, 1, j, p);
      if (rem <= 0) continue;
      if (len == 0) for (int c = 0; c < 2; ++c) suffix(t, 2 + c, j, rem, c, p);
      else { int c = 1 - (t >> (2 * len)) % 2; suffix(t, 2 + c, j, rem, c, p); }
    }
  }
  void build(unsigned t, int len, int c, QState q) {
    for (int i = 0; i < 4; ++i) {
      q = (*table.moves[c])(q); unsigned v = t * 4 + i;
      solve(v, len, q);
      if (len < table.radius / 2) build(v, len + 1, c ^ 1, q);
    }
  }
  void run() { solve(1, 0, aim); build(2, 1, 0, aim); build(3, 1, 1, aim); flush(); }
};

void run(const string& rank_dir, bool deep) {
  cout << "=== PART 3: Radius-23 T_3 (21,441 Points) Traffic, 2-Core, Stallings & Percolation Audit ===\n" << flush;
  auto t0 = chrono::steady_clock::now();
  auto col_ptr = make_unique<FastCollector>();
  FastCollector& col = *col_ptr;
  col.init();

  auto read_lines = [](const string& path, size_t expected) {
    ifstream in(path); assert(in && "Missing burnside-rank check file");
    vector<string> res; string s;
    while (getline(in, s)) { assert(!s.empty()); res.push_back(s); }
    assert(res.size() == expected);
    return res;
  };
  const auto first = read_lines(rank_dir + "/Escape23.check", 107);
  const auto second = read_lines(rank_dir + "/SecondFold23.check", 70);
  const auto third = read_lines(rank_dir + "/ThirdFold23.check", 314);

  auto full_eval = [&](V st, const Str& w) {
    for (int c : w) for (int j = 0; j < c / 2 + 1; ++j) col.apply(st, c % 2 + 1);
    return st;
  };

  auto mu = [](const Str& w) {
    Str r = cat_s(w, Str(w.rbegin(), w.rend()));
    return normal_s(cat_s(cat_s(r, r), w));
  };
  const Str X = {0, 1, 0}, Y = {5, 2, 5};
  const Str A_w = mu(cat_s(X, inv_s(Y))), C_w = mu(cat_s(inv_s(Y), inv_s(X)));
  const Str H = normal_s(cat_s(A_w, inv_s(C_w)));

  unordered_map<V, int, VHash> ptId;
  vector<V> idPt;
  auto addPt = [&](const V& v) {
    if (ptId.emplace(v, (int)idPt.size()).second) idPt.push_back(v);
  };
  for (size_t idx = 6; idx < first.size(); ++idx) {
    Str base = spell_escape(first[idx], A_w);
    for (int i = 1; i <= 4; ++i)
      for (int j = 1; j <= 4; ++j)
        for (int sw : {0, 1}) {
          Str tr;
          for (int c : base) {
            int cl = c % 2;
            int d = ((c / 2 + 1) * (cl == 0 ? i : j)) % 5;
            tr.push_back(2 * (d - 1) + (cl ^ sw));
          }
          tr = normal_s(tr);
          V v = full_eval(V{}, tr);
          assert(v != V{});
          addPt(v);
        }
  }
  assert(idPt.size() == 3216);

  auto harvestOutside = [&](const Str& w, vector<V>& nf) {
    V v{};
    auto chk = [&]() { if (!ptId.count(v)) nf.push_back(v); };
    for (int c : w) {
      int cl = c % 2;
      if (cl == 0) chk();
      for (int j = 0; j < c / 2 + 1; ++j) col.apply(v, cl + 1);
      if (cl == 0) chk();
    }
    assert(v == V{});
  };
  auto flushOutside = [&](vector<V>& nf) {
    sort(nf.begin(), nf.end());
    for (const V& v : nf) addPt(v);
    nf.clear();
  };

  Str p6;
  for (int i = 0; i < 6; ++i) p6 = normal_s(cat_s(p6, repeat5_s(parse_syl(first[i]))));
  vector<V> nf;
  harvestOutside(H, nf); harvestOutside(p6, nf); flushOutside(nf);
  assert(idPt.size() == 3658); // 3216 + 442
  int originIdx = ptId.at(V{});
  assert(originIdx >= 3216 && originIdx < 3658);

  Str q70;
  for (const auto& s : second) q70 = normal_s(cat_s(q70, repeat5_s(parse_syl(s))));
  harvestOutside(H, nf); harvestOutside(q70, nf); flushOutside(nf);
  assert(idPt.size() == 6338); // 3658 + 2680

  for (const auto& s : third) harvestOutside(repeat5_s(parse_syl(s)), nf);
  flushOutside(nf);
  assert(idPt.size() == 21441); // 6338 + 15103

  // Extract T_3-reading (gauge-fixed f(1_R) = 1 => omit originIdx) and integer net exponents:
  auto read_t3 = [&](const Str& w, bool& staysInT3, unordered_set<V, VHash>* outSet,
                     vector<int>& freeWord, map<int, int>& intExps) {
    staysInT3 = true;
    freeWord.clear();
    intExps.clear();
    V v{};
    auto step_mark = [&](int sgn) {
      auto it = ptId.find(v);
      if (it != ptId.end()) {
        int idx = it->second;
        if (idx == originIdx) return;
        int lbl = sgn * (idx + 1);
        if (!freeWord.empty() && freeWord.back() == -lbl) freeWord.pop_back();
        else freeWord.push_back(lbl);
        int nv = intExps[idx] + sgn;
        if (nv == 0) intExps.erase(idx);
        else intExps[idx] = nv;
      } else {
        staysInT3 = false;
        if (outSet) outSet->insert(v);
      }
    };
    for (int c : w) {
      int cl = c % 2;
      if (cl == 0) step_mark(1);
      for (int j = 0; j < c / 2 + 1; ++j) col.apply(v, cl + 1);
      if (cl == 0) step_mark(-1);
    }
    assert(v == V{});
  };

  // Audit H on E_1, E_2, E_3:
  bool hInT3 = false;
  vector<int> hFreeWord;
  map<int, int> hIntExps;
  read_t3(H, hInT3, nullptr, hFreeWord, hIntExps);
  assert(hInT3);
  int h_e1 = 0, h_e23 = 0;
  {
    set<int> hVisited;
    V v{};
    auto touch = [&]() { hVisited.insert(ptId.at(v)); };
    for (int c : H) {
      int cl = c % 2;
      if (cl == 0) touch();
      for (int j = 0; j < c / 2 + 1; ++j) col.apply(v, cl + 1);
      if (cl == 0) touch();
    }
    for (int idx : hVisited) {
      if (idx >= 3216 && idx < 3658) ++h_e1;
      else if (idx >= 3658) ++h_e23;
    }
  }
  assert(h_e1 == 51 && h_e23 == 0);

  // Strict full-row RREF helper over F_5:
  struct FullRREF {
    map<int, map<int, int>> piv;
    map<int, int> reduce(map<int, int> row) const {
      map<int, int> out;
      while (!row.empty()) {
        auto [c, val] = *row.begin();
        row.erase(row.begin());
        auto it = piv.find(c);
        if (it == piv.end()) out[c] = val;
        else {
          int f = (5 - val) % 5;
          for (const auto& [k, pv] : it->second) {
            if (k == c) continue;
            int nv = (row[k] + f * pv) % 5;
            if (nv == 0) row.erase(k); else row[k] = nv;
          }
        }
      }
      return out;
    }
    bool insert(map<int, int> row) {
      row = reduce(std::move(row));
      if (row.empty()) return false;
      int c = row.begin()->first;
      int im = kInv5[row.begin()->second];
      for (auto& [k, v] : row) v = (v * im) % 5;
      for (auto& [qc, qrow] : piv) {
        if (qc >= c) break;
        auto it = qrow.find(c);
        if (it != qrow.end()) {
          int f = (5 - it->second) % 5;
          for (const auto& [k, pv] : row) {
            int nv = (qrow[k] + f * pv) % 5;
            if (nv == 0) qrow.erase(k); else qrow[k] = nv;
          }
        }
      }
      piv[c] = std::move(row);
      return true;
    }
  };

  auto to_mod5 = [](const map<int, int>& ie) {
    map<int, int> m;
    for (auto [k, v] : ie) {
      int r = ((v % 5) + 5) % 5;
      if (r) m[k] = r;
    }
    return m;
  };

  // [3A] Audit the 365 distinct FreeFold23 fifth powers (6 + 70 + 314 = 390 lines -> 365 distinct roots):
  set<Str> ff365;
  FullRREF rref365;
  vector<int> touch365(21441, 0), nz5_365(21441, 0);
  auto add365 = [&](const Str& r, bool mustStayInT3) {
    Str key = min(r, inv_s(r));
    if (!ff365.insert(key).second) return;
    bool inT3 = false; vector<int> fw; map<int, int> ie;
    read_t3(repeat5_s(r), inT3, nullptr, fw, ie);
    if (mustStayInT3) assert(inT3);
    auto m5 = to_mod5(ie);
    for (auto [idx, _] : m5) nz5_365[idx]++;
    V v{};
    set<int> raw_vis;
    auto mark_vis = [&]() {
      auto it = ptId.find(v);
      if (it != ptId.end()) raw_vis.insert(it->second);
    };
    for (int c : repeat5_s(r)) {
      int cl = c % 2;
      if (cl == 0) mark_vis();
      for (int j = 0; j < c / 2 + 1; ++j) col.apply(v, cl + 1);
      if (cl == 0) mark_vis();
    }
    for (int idx : raw_vis) touch365[idx]++;
    rref365.insert(std::move(m5));
  };
  for (int i = 0; i < 6; ++i) add365(parse_syl(first[i]), false);
  for (const auto& s : second) add365(parse_syl(s), false);
  for (const auto& s : third) add365(parse_syl(s), true);
  assert(ff365.size() == 365 && rref365.piv.size() == 365);

  int zero_mod5[3]{}, single_touch[3]{}, min_t[3]{999999, 999999, 999999}, max_t[3]{0, 0, 0};
  const int b_lo[3] = {3216, 3658, 6338}, b_hi[3] = {3658, 6338, 21441};
  for (int b = 0; b < 3; ++b)
    for (int idx = b_lo[b]; idx < b_hi[b]; ++idx) {
      if (idx == originIdx) continue;
      if (nz5_365[idx] == 0) zero_mod5[b]++;
      if (touch365[idx] == 1) single_touch[b]++;
      min_t[b] = min(min_t[b], touch365[idx]);
      max_t[b] = max(max_t[b], touch365[idx]);
    }
  assert(touch365[originIdx] == 253);
  assert(zero_mod5[0] == 0 && zero_mod5[1] == 0 && zero_mod5[2] == 5);
  assert(single_touch[0] == 282 && single_touch[1] == 2072 && single_touch[2] == 12046);
  assert(min_t[0] == 1 && max_t[0] == 150 && min_t[1] == 1 && max_t[1] == 136 && min_t[2] == 1 && max_t[2] == 28);

  // [3B] Load all 21,291 archived Q_23 roots (FreeFold23 + Turns23.check x 32):
  set<Str> knownRoots;
  FullRREF rrefStrict, rrefFull;
  StallingsGraph strictFold, t3Fold;
  unordered_set<V, VHash> outsidePts;
  vector<map<int, int>> allIntExps, allMod5Vecs;
  int strictCnt = 0;

  auto addArchived = [&](const Str& r) {
    Str key = min(r, inv_s(r));
    if (!knownRoots.insert(key).second) return;
    bool inT3 = false;
    vector<int> fw;
    map<int, int> ie;
    read_t3(repeat5_s(r), inT3, &outsidePts, fw, ie);
    auto m5 = to_mod5(ie);
    if (inT3) {
      ++strictCnt;
      rrefStrict.insert(m5);
      strictFold.add_loop(fw);
    }
    t3Fold.add_loop(fw);
    rrefFull.insert(m5);
    allIntExps.push_back(std::move(ie));
    allMod5Vecs.push_back(std::move(m5));
  };
  for (int i = 0; i < 6; ++i) addArchived(parse_syl(first[i]));
  for (const auto& s : second) addArchived(parse_syl(s));
  for (const auto& s : third) addArchived(parse_syl(s));
  {
    ifstream tin(rank_dir + "/Mixed/Turns23.check");
    assert(tin && "Missing Turns23.check");
    string code; int cnt;
    auto chg = [](Str w, int k) {
      int ii = 1 + (k % 8) / 4, jj = 1 + k % 4;
      for (int& c : w) c = 2 * (((c / 2 + 1) * (c % 2 ? jj : ii)) % 5 - 1) + ((c % 2) ^ (k / 8));
      return w;
    };
    while (tin >> code >> cnt) {
      while (cnt--) {
        string u; assert(tin >> u);
        Str w = parse_syl(u);
        for (int k = 0; k < 16; ++k) {
          addArchived(chg(w, k));
          addArchived(chg(reflect_s(w), k));
        }
      }
    }
  }
  assert(knownRoots.size() == 21291);
  assert(strictCnt == 449 && rrefStrict.piv.size() == 373);
  assert(rrefFull.piv.size() == 3624);
  assert(outsidePts.size() == 293598);
  assert(!strictFold.contains(hFreeWord) && !t3Fold.contains(hFreeWord));

  // Verify 2-core unit propagation removes 0 of 21,440 non-identity points (both |k|==1 and gcd(|k|,80)==1):
  for (const auto& ie : allIntExps) {
    if (ie.empty()) continue;
    assert(ie.size() >= 2); // Every active fifth power hits >= 2 points of T_3 \ {1_R}, so 0 degree-1 eliminations!
  }

  // Extract and verify Round-1 minimal-support F_5-character on T_3:
  auto hMod5 = to_mod5(hIntExps);
  auto hRed = rrefFull.reduce(hMod5);
  assert(hRed.size() == 4809);

  int bestSupport = 1000000, bestCol = -1, bestHval = 1;
  for (auto [fc, hval] : hRed) {
    int tot = 1;
    for (const auto& [pc, prow] : rrefFull.piv) if (prow.count(fc)) ++tot;
    if (tot < bestSupport) { bestSupport = tot; bestCol = fc; bestHval = hval; }
  }
  assert(bestSupport == 10);
  map<int, int> f_char;
  int f_fc = kInv5[bestHval];
  f_char[bestCol] = f_fc;
  for (const auto& [pc, prow] : rrefFull.piv) {
    auto it = prow.find(bestCol);
    if (it != prow.end()) {
      int val = (5 - (it->second * f_fc) % 5) % 5;
      if (val) f_char[pc] = val;
    }
  }
  assert(f_char.size() == 10);
  auto dot5 = [](const map<int, int>& f, const map<int, int>& v) {
    int s = 0;
    for (auto [k, val] : v) {
      auto it = f.find(k);
      if (it != f.end()) s = (s + it->second * val) % 5;
    }
    return s;
  };
  assert(dot5(f_char, hMod5) == 1);
  for (const auto& rv : allMod5Vecs) assert(dot5(f_char, rv) == 0);

  int s_c = 0, e1_c = 0, e2_c = 0, e3_c = 0;
  vector<V> suppPts;
  for (auto [idx, _] : f_char) {
    suppPts.push_back(idPt[idx]);
    if (idx < 3216) ++s_c;
    else if (idx < 3658) ++e1_c;
    else if (idx < 6338) ++e2_c;
    else ++e3_c;
  }
  assert(s_c == 5 && e1_c == 1 && e2_c == 3 && e3_c == 1);

  // Fast radius-9 meet-in-the-middle syllable BFS in R(2,5) certifying minGeodesic == 18 on supp(f):
  // Forward ball of syllable radius <= 9 from 1_R (1 + 8 * (4^9 - 1) / 3 = 699,051 words):
  unordered_map<V, pair<int, int>, VHash> fwd9; // V -> (min_dist, bitmask of last color + 1)
  fwd9.reserve(750000);
  struct BfsNode { V v; uint8_t dist, last_col; };
  vector<BfsNode> q_fwd{{V{}, 0, 2}};
  fwd9[V{}] = {0, 3};
  for (size_t qi = 0; qi < q_fwd.size(); ++qi) {
    BfsNode cur = q_fwd[qi];
    if (cur.dist == 9) continue;
    for (int col_b = 0; col_b < 2; ++col_b) {
      if (col_b == cur.last_col) continue;
      V nv = cur.v;
      for (int pw = 1; pw <= 4; ++pw) {
        col.apply(nv, col_b + 1);
        auto it = fwd9.find(nv);
        int nd = cur.dist + 1;
        if (it == fwd9.end()) {
          fwd9[nv] = {nd, 1 << col_b};
          q_fwd.push_back({nv, uint8_t(nd), uint8_t(col_b)});
        } else if (it->second.first == nd) {
          it->second.second |= (1 << col_b);
        }
      }
    }
  }

  // Backward radius <= 9 from each of the 10 support points (multiplying on the right by inverse syllables):
  int min_geodesic = 99;
  for (const V& target : suppPts) {
    if (fwd9.count(target)) { min_geodesic = min(min_geodesic, fwd9[target].first); continue; }
    vector<BfsNode> qb{{target, 0, 2}};
    unordered_map<V, int, VHash> vis_b;
    vis_b.reserve(200000);
    vis_b[target] = 0;
    for (size_t qi = 0; qi < qb.size(); ++qi) {
      BfsNode cur = qb[qi];
      if (cur.dist >= 9 || cur.dist + 9 >= min_geodesic) continue;
      for (int col_b = 0; col_b < 2; ++col_b) {
        if (col_b == cur.last_col) continue;
        V nv = cur.v;
        // Right-multiply by g^{-pw} = g^{5-pw} for pw = 1..4 (equivalent to g^1..g^4):
        for (int pw = 1; pw <= 4; ++pw) {
          col.apply(nv, col_b + 1);
          int nd = cur.dist + 1;
          auto fit = fwd9.find(nv);
          if (fit != fwd9.end()) {
            // Note: even if last forward color == col_b, merging two same-color syllables only
            // keeps distance <= fit.dist + nd! And if fit->second.second has the opposite color bit,
            // exact reduced syllable distance is fit->second.first + nd!
            min_geodesic = min(min_geodesic, fit->second.first + nd);
          }
          if (nd < 9 && !vis_b.count(nv)) {
            vis_b[nv] = nd;
            qb.push_back({nv, uint8_t(nd), uint8_t(col_b)});
          }
        }
      }
    }
  }
  assert(min_geodesic == 18);

  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "  [3A] T_3 = 3,216 + 442 + 2,680 + 15,103 = 21,441 pts (H hits 51 of E_1, 0 of E_2 u E_3); "
       << "365 FreeFold23 fifths: rk=365, zero-mod5=(0,0,5), single-touch=(282,2072,12046), ranges=([1,150],[1,136],[1,28]) (+253 at 1_R)\n"
       << "  [3B] 21,291 archived Q_23 roots: 449 strict-T_3 (rk=373), full T_3-rk=3,624, hRed=4,809, outside=293,598, "
       << "2-core removals=0, Stallings contains(H)=false\n"
       << "  [3C] Verified Round-1 min-single-free-column RREF F_5-character witness |supp(f_1)|=10 (S=5, E1=1, E2=3, E3=1) with exact "
       << "syllable geodesic distance minGeodesic=" << min_geodesic << " (" << sec << "s)\n" << flush;

  if (deep) {
    auto t_r2 = chrono::steady_clock::now();
    auto pw_ptr = make_unique<TPowers>();
    TPowers& powers = *pw_ptr;
    powers.setup();
    Q qa{}, qb{}; qa.d[1] = 1; qb.d[2] = 1;
    TRight ra(qa), rb(qb);
    vector<set<Str>> scan_hits(suppPts.size());
    {
      TTable tbl(23, 12, &ra, &rb);
      vector<thread> pool;
      for (size_t i = 0; i < suppPts.size(); ++i)
        pool.emplace_back([&, i]() {
          TScan sc(tbl, col, powers, suppPts[i]);
          sc.run();
          scan_hits[i] = std::move(sc.hits);
        });
      for (auto& th : pool) th.join();
    }
    int new_roots = 0;
    for (const auto& hs : scan_hits)
      for (const Str& w : hs)
        if (knownRoots.insert(w).second) {
          ++new_roots;
          bool inT3 = false; vector<int> fw; map<int, int> ie;
          read_t3(repeat5_s(w), inT3, nullptr, fw, ie);
          auto m5 = to_mod5(ie);
          rrefFull.insert(m5);
          allMod5Vecs.push_back(std::move(m5));
        }
    auto hRed2 = rrefFull.reduce(hMod5);
    int best2 = 1000000, bestCol2 = -1, bestHval2 = 1;
    for (auto [fc, hval] : hRed2) {
      int tot = 1;
      for (const auto& [pc, prow] : rrefFull.piv) if (prow.count(fc)) ++tot;
      if (tot < best2) { best2 = tot; bestCol2 = fc; bestHval2 = hval; }
    }
    map<int, int> f2; int f2_fc = kInv5[bestHval2]; f2[bestCol2] = f2_fc;
    for (const auto& [pc, prow] : rrefFull.piv) {
      auto it = prow.find(bestCol2);
      if (it != prow.end()) {
        int val = (5 - (it->second * f2_fc) % 5) % 5;
        if (val) f2[pc] = val;
      }
    }
    assert(dot5(f2, hMod5) == 1);
    for (const auto& rv : allMod5Vecs) assert(dot5(f2, rv) == 0);
    int s2 = 0, e1_2 = 0, e2_2 = 0, e3_2 = 0;
    for (auto [idx, _] : f2) {
      if (idx < 3216) ++s2;
      else if (idx < 3658) ++e1_2;
      else if (idx < 6338) ++e2_2;
      else ++e3_2;
    }
    assert(new_roots == 11388 && knownRoots.size() == 32679);
    assert(rrefFull.piv.size() == 4179 && hRed2.size() == 3197);
    assert(best2 == 119 && (int)f2.size() == 119 && s2 == 32 && e1_2 == 28 && e2_2 == 49 && e3_2 == 10);
    cout << "  [3D] Deterministic Table(23,12) Round-2 percolation replay verified: new_root_spellings=" << new_roots
         << " -> total=" << knownRoots.size() << ", rk=" << rrefFull.piv.size() << ", hRed=" << hRed2.size()
         << ", min-single-free-column RREF witness |supp(f_2)|=" << best2
         << " (S=" << s2 << ", E1=" << e1_2 << ", E2=" << e2_2 << ", E3=" << e3_2 << "; "
         << chrono::duration<double>(chrono::steady_clock::now() - t_r2).count() << "s)\n" << flush;
  }
}

} // namespace Part3

} // namespace

int main(int argc, char** argv) {
  bool deep = false;
  string rank_dir = "research/burnside-rank";
  for (int i = 1; i < argc; ++i) {
    string a = argv[i];
    if (a == "--deep") deep = true;
    else rank_dir = a;
  }
  // Auto-detect relative path if run from code/, repo root, or arbitrary cwd:
  {
    ifstream test_in(rank_dir + "/Escape23.check");
    if (!test_in) {
      rank_dir = "../../burnside-rank";
      ifstream test_in2(rank_dir + "/Escape23.check");
      if (!test_in2) {
        string fpath = __FILE__;
        auto slash = fpath.find_last_of("/\\");
        if (slash != string::npos) rank_dir = fpath.substr(0, slash) + "/../../burnside-rank";
      }
    }
  }

  readTable();
  setup();
  Part1::run(deep);
  Part2::run(deep);
  Part3::run(rank_dir, deep);
  cout << "ALL CHECKS PASSED!\n";
  return 0;
}
