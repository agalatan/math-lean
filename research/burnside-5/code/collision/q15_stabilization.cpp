// q15_stabilization.cpp — Exact degree-15 Magnus verifier for pro-5 stabilization and
// degree-8 length-6 collapse of W52_mirror, W58_zero, Tc, and Td across all finite 5-group
// quotients.
// gemini-a631, task #859 (refs #850, #853, #845).
//
// Works in U_15 = <1+X, 1+Y> <= (F_5<<X,Y>> / J^16)^x (n = 15, nc = 4717 restricted Lyndon
// coordinates). For wt(z) >= 5, z^4 in J^20 = 0, so the cubic characteristic-5 logarithm
//   log_15(1 + z) = z - z^2/2 + z^3/3 = z + 2*z^2 + 2*z^3  (mod 5, J^16)
// is exact. Closing L <= log_15(U_15 \cap (1 + J^5)) under conjugation differences
// delta(l, Z) = (1+Z)*l*(1+Z)^-1 - l makes L Ad(U_15)-invariant; explicitly asserting
// [l_1, l_2] in L and [l_1, [l_2, l_3]] in L for all weight-5 basis elements certifies via
// BCH modulo J^16 (log(exp(l_1)*exp(l_2)) = l_1 + l_2 + 3*[l_1, l_2] + 3*[l_1,[l_1,l_2]]
// + 3*[l_2,[l_2,l_1]]) that exp(L) is an exact normal subgroup of U_15.
//
// Verified exact results at degree 15:
//   1. |Q_15(G_5)| = 5^56 = |Q_14(G_5)| (D_15(G_5) = D_16(G_5)).
//      In Q_15(G_5):
//        - W52_mirror is conjugate to Tc*Td (a * W52_mirror * a^-1 = Tc*Td, with literal value
//          W52_mirror = Tc*Td * (Tc*Td^-1)^2 == Tc*Td mod D_14) and lies in D_13 \ D_14;
//        - W58_zero equals Tc^-1*Td literally in Q_15(G_5), vanishes mod D_14, and lies in
//          D_14 \ D_15! Hence W58_zero is obstructed in G_5 (--light-only) despite Central33=(0,0).
//   2. Adding ANY single one of the 20 degree-8 length-6 roots r (in particular r = "AABBab",
//      included in bbeam --brick-profile compact33) yields:
//        |Q_15(G_5 + r^5)| = 5^46 = |Q_14(G_5 + r^5)| (D_15 = D_16),
//      killing Tc, Td, W52_mirror, and W58_zero simultaneously while retaining [c,d] != 1
//      and J_2 != 1. Combined with gamma_15(G_5) = gamma_16(G_5) (S173), Q_14(G_5 + r^5) =
//      Q_15(G_5 + r^5) is the maximal finite 5-group quotient of G_5 / <<r^5>> across ALL
//      nilpotency classes.
//   3. Full G_6 (all 66 cyclically reduced length-6 fifth powers) satisfies
//        |Q_15(G_6)| = 5^35 = |Q_14(G_6)| (D_15(G_6) = D_16(G_6)),
//      killing Tc, Td, W52_mirror, W58_zero, and J_2 across all finite 5-group quotients.
//
// Build & run from repo root:
//   c++ -O3 -std=c++17 -Wall -Wextra -Iresearch/burnside-star/code \
//       research/burnside-5/code/collision/q15_stabilization.cpp \
//       -o /tmp/q15_stabilization && /tmp/q15_stabilization

constexpr int n = 15;
#include <Magnus.hpp>

#include <cassert>
#include <iostream>
#include <string>
#include <vector>

namespace {

int logOrder15(const Basis &b) { return nc + 8 - b.depth(); }

E spell(const string &s) {
  E z;
  for (char c : s) {
    assert(c == 'a' || c == 'b' || c == 'A' || c == 'B');
    z = z * (c == 'a' ? A : c == 'b' ? B : c == 'A' ? inv(A) : inv(B));
  }
  return z;
}

// Exact cubic logarithm mod (5, J^16) on 1 + J^5: z - z^2/2 + z^3/3 == z + 2*z^2 + 2*z^3 (mod 5).
E logarithm15(E z) {
  assert(z.wt() >= 5);
  E z2 = dotp(z, z);
  E z3 = dotp(z2, z);
  for (int j = 2; j < N; ++j) z.a[j] = (z.a[j] + 2 * z2.a[j] + 2 * z3.a[j]) % 5;
  return z;
}

E lie_bracket(const E &x, const E &y) {
  E xy = dotp(x, y);
  E yx = dotp(y, x);
  E out;
  for (int j = 2; j < N; ++j) out.a[j] = (xy.a[j] + 5 - yx.a[j]) % 5;
  return out;
}

Row project(const E &z) {
  Row r;
  r.reserve(nc);
  for (int j : coords) r.push_back(z.a[j]);
  return r;
}

// Solve delta * (1 + Z) = Z * l - l * Z for Z in {X, Y} by increasing degree <= 15.
E delta(const E &l, int bit) {
  E out;
  for (int j = 2; j < N; ++j) {
    int half = 1 << (len[j] - 1);
    int v = (int(bool(j & half)) == bit) ? l.a[(j & (half - 1)) + half] : 0;
    if ((j & 1) == bit) v -= l.a[j >> 1] + out.a[j >> 1];
    out.a[j] = (v + 10) % 5;
  }
  return out;
}

void impose(Basis &b, const E &l, vector<E> *wt5_elems = nullptr) {
  if (!b.independent(project(l), true)) return;
  if (wt5_elems && l.wt() == 5) wt5_elems->push_back(l);
  if (l.wt() < n) {
    for (int t : {0, 1}) impose(b, delta(l, t), wt5_elems);
  }
}

Basis modDegree(Basis b, int degree) {
  for (int j = 0; j < nc; ++j) {
    if (len[coords[j]] >= degree) {
      Row e(nc);
      e[j] = 1;
      b.add(e);
    }
  }
  return b;
}

string inverseWord(const string &s) {
  string r;
  for (auto it = s.rbegin(); it != s.rend(); ++it) r += char((*it) ^ 32);
  return r;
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

void verify_bch_lie_closure(Basis &b, const vector<E> &wt5_elems) {
  // Only elements of weight 5 can form triple brackets [l1, [l2, l3]] of weight <= 15.
  // Verify explicitly that all double and triple Lie brackets among weight-5 elements lie in b.
  for (const E &l1 : wt5_elems) {
    for (const E &l2 : wt5_elems) {
      E br12 = lie_bracket(l1, l2);
      assert(!b.independent(project(br12), false));
      for (const E &l3 : wt5_elems) {
        E br3 = lie_bracket(l3, br12);
        assert(!b.independent(project(br3), false));
      }
    }
  }
}

} // namespace

int main() {
  setup();
  nc = int(coords.size());
  assert(nc == 4717);

  // Cross-check logarithm15 against Magnus.hpp's built-in logrow on a^5 and b^5 (weight 5 -> z^3 at deg 15)
  for (const E &g : {A, B}) {
    E g5 = pw(g, 5);
    assert(g5.wt() == 5);
    Row p1 = project(logarithm15(g5));
    Row p2 = logrow(g5);
    p2.pop_back(); // strip additive tag slot
    assert(p1 == p2);
  }

  // Impose all 41 primitive cyclically reduced roots of length <= 5
  Basis q5;
  vector<E> wt5_gens;
  for (int L = 1; L <= 5; ++L) {
    vector<string> reps;
    collect_cyc_reduced_reps(L, reps);
    for (const string &s : reps) impose(q5, logarithm15(pw(spell(s), 5)), &wt5_gens);
  }
  verify_bch_lie_closure(q5, wt5_gens);

  // 1. Exact degree-15 stabilization of G_5: |Q_15(G_5)| = 5^56 = |Q_14(G_5)|
  Basis q5_deg14 = modDegree(q5, 15);
  Basis q5_deg13 = modDegree(q5, 14);
  Basis q5_deg12 = modDegree(q5, 13);
  assert(logOrder15(q5_deg14) == 56);
  assert(logOrder15(q5) == 56);

  // Marked subgroup V = <c, d> and finiteness words W52_mirror, W58_zero, J2
  const E ep = comm(B, A);
  const E eq = comm(ep, A);
  const E ec = inv(A) * inv(A) * eq * A * A;
  const E ed = inv(A) * inv(A) * inv(A) * eq * A * A * A;
  const E eK = comm(ec, ed);
  const E eTc = comm(eK, ec);
  const E eTd = comm(eK, ed);

  const E eW52 = spell("BabABAbaaBabABAbABabaaBAbABabaBAbAABabaBAbaBabAABAba");
  const E eW58 = spell("aBAbABabABAbaaBabABAbABabaBAbABabaBAbaBabAABAbaBabaBAbABab");
  const E eJ2 = spell("aabABABaBBabAbABababABBABaBabAABabbabAbbAB");

  // Exact degree stratification and Tc, Td identifications in Q_15(G_5):
  //   a * W52_mirror * a^-1 = Tc*Td and W52_mirror = Tc*Td * (Tc*Td^-1)^2 (so W52_mirror != Tc*Td
  //   literally in Q_14 / Q_15, while W52_mirror == Tc*Td mod D_14 and lies in D_13 \ D_14);
  //   W58_zero = Tc^-1*Td literally in Q_15(G_5) and lies in D_14 \ D_15 (obstructed in G_5!).
  assert(!q5_deg12.independent(project(logarithm15(eW52)), false));
  assert(q5_deg13.independent(project(logarithm15(eW52)), false));
  assert(q5_deg14.independent(project(logarithm15(eW52 * inv(eTc * eTd))), false));
  assert(q5.independent(project(logarithm15(eW52 * inv(eTc * eTd))), false));
  assert(!q5.independent(project(logarithm15(ad(A, eW52) * inv(eTc * eTd))), false));
  assert(!q5.independent(project(logarithm15(eW52 * inv(eTc * eTd * pw(eTc * inv(eTd), 2)))), false));
  assert(!q5_deg13.independent(project(logarithm15(eW58)), false));
  assert(q5_deg14.independent(project(logarithm15(eW58)), false));
  assert(q5.independent(project(logarithm15(eW58)), false));
  assert(!q5.independent(project(logarithm15(eW58 * inv(inv(eTc) * eTd))), false));

  // 2. Degree-15 stabilization across all 66 cyclically reduced length-6 roots
  vector<string> len6;
  collect_cyc_reduced_reps(6, len6);
  assert(len6.size() == 66);

  Basis q5_mod9 = modDegree(q5, 9);
  int n_deg8 = 0;
  bool saw_compact33_AABBab = false;
  Basis q_non8 = q5;
  Basis q_non8_deg14 = q5_deg14;
  Basis q6 = q5;
  Basis q6_deg14 = q5_deg14;

  for (const string &r : len6) {
    E l5 = logarithm15(pw(spell(r), 5));
    Row rw = project(l5);
    bool is_deg8 = q5_mod9.independent(rw, false);
    if (is_deg8) {
      ++n_deg8;
      if (r == "AABBab") saw_compact33_AABBab = true;
      Basis single = q5;
      impose(single, l5);
      Basis single_deg14 = q5_deg14;
      impose(single_deg14, l5);
      // Exact stabilization at degree 15: |Q_15(G_5 + r^5)| = |Q_14(G_5 + r^5)| = 5^46
      assert(logOrder15(single_deg14) == 46);
      assert(logOrder15(single) == 46);
      // Kills Tc, Td, W52_mirror, and W58_zero across all finite 5-group quotients!
      assert(!single.independent(project(logarithm15(eTc)), false));
      assert(!single.independent(project(logarithm15(eTd)), false));
      assert(!single.independent(project(logarithm15(eW52)), false));
      assert(!single.independent(project(logarithm15(eW58)), false));
      // Retains Heisenberg center [c, d] != 1 and J_2 != 1
      assert(single.independent(project(logarithm15(eK)), false));
      assert(single.independent(project(logarithm15(eJ2)), false));
    } else {
      impose(q_non8, l5);
      impose(q_non8_deg14, l5);
    }
    impose(q6, l5);
    impose(q6_deg14, l5);
  }
  assert(n_deg8 == 20 && saw_compact33_AABBab);

  // Non-degree-8 length-6 roots stabilize at 5^54 and still leave W52_mirror and W58_zero nontrivial!
  assert(logOrder15(q_non8_deg14) == 54);
  assert(logOrder15(q_non8) == 54);
  assert(q_non8.independent(project(logarithm15(eW52)), false));
  assert(q_non8.independent(project(logarithm15(eW58)), false));

  // 3. Full G_6 stabilizes at 5^35 (|Q_15(G_6)| = |Q_14(G_6)| = 5^35) and kills J_2 as well
  assert(logOrder15(q6_deg14) == 35);
  assert(logOrder15(q6) == 35);
  assert(!q6.independent(project(logarithm15(eTc)), false));
  assert(!q6.independent(project(logarithm15(eTd)), false));
  assert(!q6.independent(project(logarithm15(eW52)), false));
  assert(!q6.independent(project(logarithm15(eW58)), false));
  assert(!q6.independent(project(logarithm15(eJ2)), false));

  cout << "Degree-15 pro-5 stabilization verified (n = 15, nc = 4717, exact cubic char-5 log):\n"
       << "  |Q_15(G_5)| = |Q_14(G_5)| = 5^56 (D_15 = D_16)\n"
       << "    W52_mirror in D_13 \\ D_14; W58_zero in D_14 \\ D_15 (obstructed in G_5 despite Central33=(0,0))\n"
       << "  |Q_15(G_5 + S_6^{!=8})| = |Q_14(G_5 + S_6^{!=8})| = 5^54 (W52_mirror != 1, W58_zero != 1)\n"
       << "  All 20 deg-8 length-6 roots r (incl. compact33 AABBab):\n"
       << "    |Q_15(G_5 + r^5)| = |Q_14(G_5 + r^5)| = 5^46 (D_15 = D_16)\n"
       << "    Tc = Td = W52_mirror = W58_zero = 1; [c, d] != 1, J_2 != 1\n"
       << "  Full G_6 (66 roots): |Q_15(G_6)| = |Q_14(G_6)| = 5^35 (D_15 = D_16), J_2 = 1\n";
  return 0;
}
