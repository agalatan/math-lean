// g5_spectral.cpp — Exact verifier for the global G_5 spectral obstructions on L and W.
// gemini-a631, task #845 (refs #65, #60, #66, #693, #769).
//
// Proves in Q_14(G_5) = G_5 / gamma_15(G_5) (order 5^56, degree-14 truncated Magnus ring):
//   1. The marked subgroup V = <c, d> (p=[b,a], q=[p,a], c=q^{a^2}, d=q^{a^3}) is isomorphic
//      to the full free nilpotent class-3 group V_3125 of exponent 5 (order 5^5 = 3125),
//      with Tc=[[c,d],c], Td=[[c,d],d] in D_13 \ D_14 and Tc*Td^-1 in D_14 \ D_15,
//      while D_3(Q)^5 <= D_15(Q) = 1 automatically enforces all pure (c,d) fifth powers
//      and all gamma_3(F_2)^5 in Q_14(G_5).
//   2. Over all 66 cyclically reduced length-6 words in F_2 up to rotation & inversion
//      (58 primitive roots plus 8 proper powers):
//      - 44 vanish in Q_14(G_5), 2 act at degree 12 only, and all 46 non-degree-8 words
//        together leave logOrder = 54 and V ~= V_3125 intact (rank(<Tc, Td>) = 2);
//      - exactly 20 roots act at degree 8, and any single one individually drops logOrder
//        from 56 to 46 and kills both Tc and Td while retaining [c,d] != 1 (collapsing V
//        to Heisenberg of order 125).
//   3. Exact Z[zeta_5] matrix arithmetic (zero floating-point trust) verifies both 5D unitary
//      representations of V_3125:
//      - V_3125 / <Tc*Td^-1> (cubic shift): L has eigenvalue (5 - 7*sqrt(5))/2 < -5.061238;
//      - V_3125 / <Td> (quadratic diagonal D e_j = zeta^{j^2-1} e_j): u = (1,1,1,1,1) is an
//        exact eigenvector with X*u = 10*u and W*u = -185*u (185 > 251251/5345).
//
// Build & run from repo root:
//   c++ -O3 -std=c++17 -Wall -Wextra -Iresearch/burnside-5/code/shear \
//       -Iresearch/burnside-star/code research/burnside-5/code/collision/g5_spectral.cpp \
//       -o /tmp/g5_spectral && /tmp/g5_spectral

#include "ExceptionalModel.hpp"

#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>

namespace {

// Exact arithmetic in Z[zeta_5] = Z[z] / (1 + z + z^2 + z^3 + z^4).
struct Cyc5 {
  array<int64_t, 4> c = {0, 0, 0, 0};

  static Cyc5 from_int(int64_t k) { return Cyc5{{k, 0, 0, 0}}; }
  static Cyc5 zeta_pow(int e) {
    e = ((e % 5) + 5) % 5;
    if (e < 4) {
      Cyc5 r;
      r.c[e] = 1;
      return r;
    }
    return Cyc5{{-1, -1, -1, -1}};
  }
  bool operator==(const Cyc5 &o) const { return c == o.c; }
  bool operator!=(const Cyc5 &o) const { return c != o.c; }
  Cyc5 operator+(const Cyc5 &o) const {
    return Cyc5{{c[0] + o.c[0], c[1] + o.c[1], c[2] + o.c[2], c[3] + o.c[3]}};
  }
  Cyc5 operator-(const Cyc5 &o) const {
    return Cyc5{{c[0] - o.c[0], c[1] - o.c[1], c[2] - o.c[2], c[3] - o.c[3]}};
  }
  Cyc5 operator*(const Cyc5 &o) const {
    array<int64_t, 5> t = {0, 0, 0, 0, 0};
    for (int i = 0; i < 4; ++i)
      for (int j = 0; j < 4; ++j) t[(i + j) % 5] += c[i] * o.c[j];
    return Cyc5{{t[0] - t[4], t[1] - t[4], t[2] - t[4], t[3] - t[4]}};
  }
  Cyc5 conj() const {
    // conj(z^k) = z^{5-k}
    Cyc5 r = from_int(c[0]);
    for (int k = 1; k < 4; ++k) {
      Cyc5 zk = zeta_pow(5 - k);
      for (int i = 0; i < 4; ++i) r.c[i] += c[k] * zk.c[i];
    }
    return r;
  }
};

using Mat5 = array<array<Cyc5, 5>, 5>;
using Vec5 = array<Cyc5, 5>;

Mat5 mat_id() {
  Mat5 I{};
  for (int i = 0; i < 5; ++i) I[i][i] = Cyc5::from_int(1);
  return I;
}

Mat5 mat_scale(const Mat5 &M, int64_t s) {
  Mat5 R{};
  Cyc5 cs = Cyc5::from_int(s);
  for (int i = 0; i < 5; ++i)
    for (int j = 0; j < 5; ++j) R[i][j] = M[i][j] * cs;
  return R;
}

Mat5 mat_add(const Mat5 &A, const Mat5 &B) {
  Mat5 R{};
  for (int i = 0; i < 5; ++i)
    for (int j = 0; j < 5; ++j) R[i][j] = A[i][j] + B[i][j];
  return R;
}

Mat5 mat_sub(const Mat5 &A, const Mat5 &B) {
  Mat5 R{};
  for (int i = 0; i < 5; ++i)
    for (int j = 0; j < 5; ++j) R[i][j] = A[i][j] - B[i][j];
  return R;
}

Mat5 mat_mul(const Mat5 &A, const Mat5 &B) {
  Mat5 R{};
  for (int i = 0; i < 5; ++i)
    for (int k = 0; k < 5; ++k)
      for (int j = 0; j < 5; ++j) R[i][j] = R[i][j] + A[i][k] * B[k][j];
  return R;
}

Mat5 mat_dag(const Mat5 &A) {
  Mat5 R{};
  for (int i = 0; i < 5; ++i)
    for (int j = 0; j < 5; ++j) R[i][j] = A[j][i].conj();
  return R;
}

Mat5 mat_pow(const Mat5 &A, int k) {
  Mat5 R = mat_id();
  for (int i = 0; i < k; ++i) R = mat_mul(R, A);
  return R;
}

Mat5 mat_comm(const Mat5 &A, const Mat5 &B) {
  return mat_mul(mat_mul(mat_dag(A), mat_dag(B)), mat_mul(A, B));
}

Vec5 mat_vec(const Mat5 &A, const Vec5 &v) {
  Vec5 r{};
  for (int i = 0; i < 5; ++i)
    for (int j = 0; j < 5; ++j) r[i] = r[i] + A[i][j] * v[j];
  return r;
}

bool mat_eq(const Mat5 &A, const Mat5 &B) {
  for (int i = 0; i < 5; ++i)
    for (int j = 0; j < 5; ++j)
      if (A[i][j] != B[i][j]) return false;
  return true;
}

Mat5 mat_scalar_cyc(const Cyc5 &z) {
  Mat5 R{};
  for (int i = 0; i < 5; ++i) R[i][i] = z;
  return R;
}

void verify_exact_unitary_obstructions() {
  const Mat5 I5 = mat_id();
  // Shift matrix C e_j = e_{j+1}
  Mat5 C{};
  for (int j = 0; j < 5; ++j) C[(j + 1) % 5][j] = Cyc5::from_int(1);
  assert(mat_eq(mat_mul(C, mat_dag(C)), I5));
  assert(mat_eq(mat_pow(C, 5), I5));

  // --- Representation 1: V_3125 / <Tc*Td^-1> (cubic-phase shift, f(j) = j^3 - j) ---
  // Obstructs L = 3*Delta^2 - 8*Delta at (7*sqrt(5) - 5)/2 > 5.061238.
  int f1[5];
  for (int j = 0; j < 5; ++j) f1[j] = ((j * j * j - j) % 5 + 5) % 5;
  Mat5 D1{};
  for (int j = 0; j < 5; ++j) D1[(j + 1) % 5][j] = Cyc5::zeta_pow(f1[(j + 1) % 5] - f1[j]);
  assert(mat_eq(mat_mul(D1, mat_dag(D1)), I5));
  assert(mat_eq(mat_pow(D1, 5), I5));
  Mat5 K1 = mat_comm(C, D1);
  Mat5 Tc1 = mat_comm(K1, C);
  Mat5 Td1 = mat_comm(K1, D1);
  assert(mat_eq(Tc1, mat_scalar_cyc(Cyc5::zeta_pow(4))));
  assert(mat_eq(Td1, mat_scalar_cyc(Cyc5::zeta_pow(4))));
  assert(mat_eq(Tc1, Td1));
  // Fixed vectors u = (1,1,1,1,1) and v_j = zeta^{f1(j)} satisfy N_C u = 5u, N_D v = 5v,
  // and exact inner product <u, v> = 3 + zeta + zeta^4 = (5 + sqrt(5))/2 in Z[zeta_5].
  Vec5 u_vec, v1_vec;
  for (int j = 0; j < 5; ++j) {
    u_vec[j] = Cyc5::from_int(1);
    v1_vec[j] = Cyc5::zeta_pow(f1[j]);
  }
  Cyc5 ip1 = Cyc5::from_int(0);
  for (int j = 0; j < 5; ++j) ip1 = ip1 + u_vec[j].conj() * v1_vec[j];
  // 3 + z + z^4 = 2 - z^2 - z^3 in the basis {1, z, z^2, z^3}
  assert(ip1 == (Cyc5::from_int(3) + Cyc5::zeta_pow(1) + Cyc5::zeta_pow(4)));
  // Verify exact operator equation (2*Delta - 5)^2 = 5 on u + v (i.e. Delta = (5 - sqrt(5))/2)
  // and 2*L + 5 = -7*sqrt(5) on u + v!
  Mat5 Nc{}, Nd1{};
  for (int k = 0; k < 5; ++k) {
    Nc = mat_add(Nc, mat_pow(C, k));
    Nd1 = mat_add(Nd1, mat_pow(D1, k));
  }
  Mat5 Delta1 = mat_sub(mat_sub(mat_scale(I5, 10), Nc), Nd1);
  Mat5 L1 = mat_sub(mat_scale(mat_mul(Delta1, Delta1), 3), mat_scale(Delta1, 8));
  Vec5 uv1;
  for (int j = 0; j < 5; ++j) uv1[j] = u_vec[j] + v1_vec[j];
  // sqrt(5) = 1 + 2*(z + z^4) in Z[zeta_5] (verify s5^2 == 5!)
  Cyc5 s5 = Cyc5::from_int(1) + Cyc5::from_int(2) * (Cyc5::zeta_pow(1) + Cyc5::zeta_pow(4));
  assert(s5 * s5 == Cyc5::from_int(5));
  Vec5 two_D_uv = mat_vec(mat_scale(Delta1, 2), uv1);
  Cyc5 eig_2D = Cyc5::from_int(5) - s5;
  for (int j = 0; j < 5; ++j) assert(two_D_uv[j] == eig_2D * uv1[j]);
  Vec5 two_L_uv = mat_vec(mat_scale(L1, 2), uv1);
  Cyc5 eig_2L = Cyc5::from_int(5) - Cyc5::from_int(7) * s5;
  for (int j = 0; j < 5; ++j) assert(two_L_uv[j] == eig_2L * uv1[j]);
  // Exact integer comparison: (7*sqrt(5) - 5)/2 > 5061238/1000000 <=> 245*q^2 > (5*q + 2*p)^2
  const __int128 pL = 5061238, qL = 1000000;
  assert(245 * qL * qL > (5 * qL + 2 * pL) * (5 * qL + 2 * pL));

  // --- Representation 2: V_3125 / <Td> (quadratic-phase diagonal, D e_j = zeta^{j^2 - 1} e_j) ---
  // Obstructs W = (X - 5)(12*X - 157) at exact rational eigenvalue X = 10, W = -185!
  Mat5 D2{};
  for (int j = 0; j < 5; ++j) D2[j][j] = Cyc5::zeta_pow(j * j - 1);
  assert(mat_eq(mat_mul(D2, mat_dag(D2)), I5));
  assert(mat_eq(mat_pow(D2, 5), I5));
  Mat5 K2 = mat_comm(C, D2);
  Mat5 Tc2 = mat_comm(K2, C);
  Mat5 Td2 = mat_comm(K2, D2);
  assert(mat_eq(Td2, I5));
  assert(mat_eq(Tc2, mat_scalar_cyc(Cyc5::zeta_pow(3))));

  Mat5 Nd2{};
  for (int k = 0; k < 5; ++k) Nd2 = mat_add(Nd2, mat_pow(D2, k));
  Mat5 Delta2 = mat_sub(mat_sub(mat_scale(I5, 10), Nc), Nd2);
  Mat5 A2 = mat_sub(mat_scale(I5, 5), Delta2);
  Mat5 X2 = mat_mul(A2, A2);
  Mat5 W2 = mat_mul(mat_sub(X2, mat_scale(I5, 5)), mat_sub(mat_scale(X2, 12), mat_scale(I5, 157)));

  Vec5 X2u = mat_vec(X2, u_vec);
  Vec5 W2u = mat_vec(W2, u_vec);
  for (int j = 0; j < 5; ++j) {
    assert(X2u[j] == Cyc5::from_int(10));
    assert(W2u[j] == Cyc5::from_int(-185));
  }
  // Exact integer comparison: 185 > 251251 / 5345
  assert(185LL * 5345LL > 251251LL);
}

void collect_cyc_reduced_reps(int target_len, vector<string> &out, const string &s = "") {
  if (int(s.size()) == target_len) {
    if ((s.front() ^ 32) == s.back()) return;
    for (const string &u : {s, inverseWord(s)})
      for (size_t j = 0; j < u.size(); ++j)
        if ((u + u).substr(j, u.size()) < s) return;
    out.push_back(s);
    return;
  }
  for (char c : string("abAB"))
    if (s.empty() || (s.back() ^ 32) != c) collect_cyc_reduced_reps(target_len, out, s + c);
}

} // namespace

int main() {
  verify_exact_unitary_obstructions();

  setup();
  nc = int(coords.size());
  assert(nc == 2533);

  Basis q5;
  shortLaws(q5);
  assert(logOrder(q5) == 56);

  vector<Basis> md(16);
  for (int d = 8; d <= 14; ++d) md[d] = modDegree(q5, d);
  md[15] = q5;
  assert(logOrder(md[8]) == 18);
  assert(logOrder(md[9]) == 23);

  // Marked pair c = q^{a^2}, d = q^{a^3}, where p = [b, a], q = [p, a]
  const E ep = comm(B, A);
  const E eq = comm(ep, A);
  const E ec = inv(A) * inv(A) * eq * A * A;
  const E ed = inv(A) * inv(A) * inv(A) * eq * A * A * A;
  assert(ec.wt() == 3 && ed.wt() == 3);
  // Every word in V = <c, d> lies in D_3(U_14), so its fifth power lies in D_15 = 1 in U_14.
  assert(pw(ec, 5).f() == N && pw(ed, 5).f() == N);

  const E eK = comm(ec, ed);
  const E eTc = comm(eK, ec);
  const E eTd = comm(eK, ed);
  const E eDiff = eTc * inv(eTd);
  const E eJ2 = spell("aabABABaBBabAbABababABBABaBabAABabbabAbbAB");

  // Exact degree stratification of Tc, Td, Tc*Td^-1 in Q_14(G_5)
  assert(!md[13].independent(project(logarithm(eTc)), false));
  assert(!md[13].independent(project(logarithm(eTd)), false));
  assert(md[14].independent(project(logarithm(eTc)), false));
  assert(md[14].independent(project(logarithm(eTd)), false));
  assert(!md[14].independent(project(logarithm(eDiff)), false));
  assert(q5.independent(project(logarithm(eDiff)), false));

  // Verify <Tc, Td> has exact order 25 in Q_14(G_5) (all 24 nontrivial products nonzero)
  for (int u = 0; u < 5; ++u) {
    for (int v = 0; v < 5; ++v) {
      if (u == 0 && v == 0) continue;
      E z = pw(eTc, u) * pw(eTd, v);
      assert(q5.independent(project(logarithm(z)), false));
    }
  }

  // Verify all four class-4 commutators vanish in Q_14(G_5) => V ~= V_3125 (free class-3 exp-5)
  assert(!q5.independent(project(logarithm(comm(eTc, ec))), false));
  assert(!q5.independent(project(logarithm(comm(eTc, ed))), false));
  assert(!q5.independent(project(logarithm(comm(eTd, ec))), false));
  assert(!q5.independent(project(logarithm(comm(eTd, ed))), false));

  // Exhaustive classification of all 66 cyclically reduced length-6 words (up to rotation & inversion)
  vector<string> len6;
  collect_cyc_reduced_reps(6, len6);
  assert(len6.size() == 66);

  int n_vanish = 0, n_deg8 = 0, n_deg12 = 0, n_kill_both = 0;
  Basis q_non8 = q5;
  Basis q6 = q5;
  for (const string &r : len6) {
    E l5 = logarithm(pw(spell(r), 5));
    Row rw = project(l5);
    int first_deg = -1;
    for (int d = 8; d <= 14; ++d) {
      if (md[d + 1].independent(rw, false)) {
        first_deg = d;
        break;
      }
    }
    if (first_deg == -1) n_vanish++;
    else if (first_deg == 8) n_deg8++;
    else if (first_deg == 12) n_deg12++;
    else assert(false && "unexpected first_deg at length 6");

    Basis single = q5;
    impose(single, l5);
    bool t1 = single.independent(project(logarithm(eTc)), false);
    bool t2 = single.independent(project(logarithm(eTd)), false);
    if (first_deg == 8) {
      assert(!t1 && !t2);
      assert(single.independent(project(logarithm(eK)), false));
      assert(logOrder(single) == 46);
      assert(single.independent(project(logarithm(eJ2)), false));
      n_kill_both++;
    } else {
      assert(t1 && t2);
      impose(q_non8, l5);
    }
    impose(q6, l5);
  }
  assert(n_vanish == 44 && n_deg8 == 20 && n_deg12 == 2 && n_kill_both == 20);

  // All 46 non-degree-8 length-6 roots together still leave V ~= V_3125 intact!
  assert(logOrder(q_non8) == 54);
  for (int u = 0; u < 5; ++u) {
    for (int v = 0; v < 5; ++v) {
      if (u == 0 && v == 0) continue;
      assert(q_non8.independent(project(logarithm(pw(eTc, u) * pw(eTd, v))), false));
    }
  }

  // Full G_6 (all length <= 6 fifth powers) collapses logOrder to 35 and kills Tc, Td, J2.
  assert(logOrder(q6) == 35);
  assert(!q6.independent(project(logarithm(eTc)), false));
  assert(!q6.independent(project(logarithm(eTd)), false));
  assert(!q6.independent(project(logarithm(eJ2)), false));

  cout << "G_5 spectral obstruction verified (exact Magnus + Z[zeta_5]):\n"
       << "  |Q_14(G_5)| = 5^56, V = <c, d> ~= V_3125 (free class-3 exp-5, order 5^5 = 3125)\n"
       << "  Tc, Td in D_13 \\ D_14; Tc*Td^-1 in D_14 \\ D_15; [Tc,c]=[Tc,d]=[Td,c]=[Td,d]=1\n"
       << "  Rep 1 (Tc=Td=zeta^4): 2*L(u+v) = (5 - 7*sqrt(5))*(u+v)  => cost(L) >= (7*sqrt(5)-5)/2 > 5.061238\n"
       << "  Rep 2 (Td=1, Tc=zeta^3): X*u = 10*u, W*u = -185*u       => cost(W) >= 185 > 251251/5345\n"
       << "  Length-6 roots (66 total): 44 vanish, 2 deg-12 (46 non-deg8 jointly leave logOrder=54, V~=V_3125),\n"
       << "                             20 deg-8 (each individually drops logOrder=46 and kills Tc, Td)\n"
       << "  Full G_6 (len <= 6): logOrder = 35, Tc = Td = J_2 = 1\n";
  return 0;
}
