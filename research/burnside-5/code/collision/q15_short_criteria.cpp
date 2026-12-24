// q15_short_criteria.cpp — Exact degree-15 F_5 Magnus verifier for ShortCriteria (#921, G19)
// Deposited by gemini-a631, task #921 (refs #810, #850, #867).
//
// Build & run (~2s):
//   c++ -O3 -std=c++17 -isystem ../../../burnside-star/code q15_short_criteria.cpp -o q15_short_criteria
//   ./q15_short_criteria
//
// Verifies in the exact degree-15 truncated Magnus algebra over F_5 (zero floating-point trust,
// zero assert statements):
//   1. Literal word spellings and commutator definitions matching Burnside5/Core/ShortCriteria.lean
//      and burnside-compute/finiteness/short_finiteness_targets.json.
//   2. Quotient orders |Q_15(G_4)| = 5^232, |Q_15(G_5)| = 5^56, |Q_15(G_6)| = 5^35,
//      |Q_15(G_5 + compact33)| = 5^34 = |R(2,5)|.
//   3. Exact leading Magnus degrees:
//        - Bridge60_zero = [t, t^w] (60 letters, 30=30 bidir-eq): F_2 wt 13, Q_15(G_4) deg 13,
//          Q_15(G_5) deg 16 (vanishes identically in Q_15(G_5) ~= G_5^(5)!);
//        - PC608 = cyc_red([T, a]) (608 letters): F_2 wt 9, Q_15(G_4) deg 13,
//          Q_15(G_5) deg 16 (vanishes identically in Q_15(G_5)!);
//        - Bridge50 = [t, t^h] (50 letters, 25=25), Test54 = [t0, bridge(t0, s0)] (54 letters, 26=28),
//          Triple125_L = [b, b^L] (88 letters, 44=44), Triple125_M = [b, b^M] (88 letters, 44=44),
//          HWW98 = cyc_red([g_11, g_9]) (98 letters, 36=68): nonzero in Q_15(G_5),
//          Q_15(G_6) deg 16 (all vanish identically in Q_15(G_6)!);
//        - Pos31_diff62 = P_31 * (P_31^rev)^-1 (62 letters, 31=31): Q_15(G_5) deg 8,
//          Q_15(G_6) deg 10 (requires L >= 7 brick), Q_15(G_5 + compact33) deg 16.

constexpr int n = 15;
#include <Magnus.hpp>

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

namespace {

void require(bool cond, const char *msg) {
  if (!cond) {
    cerr << "VERIFICATION FAILED: " << msg << "\n";
    exit(1);
  }
}

int logOrder15(const Basis &b) { return nc + 8 - b.depth(); }

E spell(const string &s) {
  E z;
  for (char c : s) {
    require(c == 'a' || c == 'b' || c == 'A' || c == 'B', "invalid generator letter");
    z = z * (c == 'a' ? A : c == 'b' ? B : c == 'A' ? inv(A) : inv(B));
  }
  return z;
}

string inv_word(const string &s) {
  string out;
  out.reserve(s.size());
  for (auto it = s.rbegin(); it != s.rend(); ++it) out.push_back(char(*it ^ 32));
  return out;
}

string free_red_word(const string &s) {
  string out;
  out.reserve(s.size());
  for (char c : s) {
    if (!out.empty() && (out.back() ^ 32) == c) out.pop_back();
    else out.push_back(c);
  }
  return out;
}

string cyc_red_word(const string &s) {
  string r = free_red_word(s);
  size_t i = 0, j = r.size();
  while (i + 1 < j && (r[i] ^ 32) == r[j - 1]) { ++i; --j; }
  return r.substr(i, j - i);
}

string cj_word(const string &u, const string &v) {
  return free_red_word(inv_word(v) + u + v);
}

string cm_word(const string &u, const string &v) {
  return free_red_word(inv_word(u) + cj_word(u, v));
}

E logarithm15(E z) {
  require(z.wt() >= 5, "logarithm15 requires element in 1 + J^5");
  E z2 = dotp(z, z);
  E z3 = dotp(z2, z);
  for (int j = 2; j < N; ++j) z.a[j] = (z.a[j] + 2 * z2.a[j] + 2 * z3.a[j]) % 5;
  return z;
}

Row project(const E &z) {
  Row r;
  r.reserve(nc);
  for (int j : coords) r.push_back(z.a[j]);
  return r;
}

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

void impose(Basis &b, const E &l) {
  if (!b.independent(project(l), true)) return;
  if (l.wt() < n) {
    for (int t : {0, 1}) impose(b, delta(l, t));
  }
}

bool is_primitive(const string &s) {
  int m = int(s.size());
  for (int d = 1; d < m; ++d) {
    if (m % d != 0) continue;
    bool ok = true;
    for (int i = d; i < m; ++i)
      if (s[i] != s[i % d]) { ok = false; break; }
    if (ok) return false;
  }
  return true;
}

void collect_cyc_reduced_reps(int target_len, vector<string> &out, const string &s = "") {
  if (int(s.size()) == target_len) {
    if ((s.front() ^ 32) == s.back()) return;
    if (!is_primitive(s)) return;
    for (const string &u : {s, inv_word(s)})
      for (size_t j = 0; j < u.size(); ++j)
        if ((u + u).substr(j, u.size()) < s) return;
    out.push_back(s);
    return;
  }
  for (char c : string("abAB"))
    if (s.empty() || (s.back() ^ 32) != c) collect_cyc_reduced_reps(target_len, out, s + c);
}

int leadingDegreeMod(const Basis &q, const string &w) {
  E z = spell(w);
  require(z.wt() >= 5, "word does not have F_2 weight >= 5");
  Row r = project(logarithm15(z));
  for (int j = 0; j < nc; ++j) {
    if (r[j] && !q.b[j].empty()) {
      int t = 5 - r[j];
      const auto &v = q.b[j];
      for (int l = j; l < nc; ++l) r[l] = (r[l] + v[l] * t) % 5;
    }
  }
  for (int j = 0; j < nc; ++j)
    if (r[j]) return len[coords[j]];
  return 16;
}

} // namespace

int main() {
  setup();
  nc = int(coords.size());
  for (int j = 0; j + 1 < nc; ++j) require(len[coords[j]] <= len[coords[j + 1]], "coords degree order");

  Basis q4;
  for (int L = 1; L <= 4; ++L) {
    vector<string> reps;
    collect_cyc_reduced_reps(L, reps);
    for (const string &s : reps) impose(q4, logarithm15(pw(spell(s), 5)));
  }
  require(logOrder15(q4) == 232, "|Q_15(G_4)| == 5^232");

  Basis q5 = q4;
  {
    vector<string> reps5;
    collect_cyc_reduced_reps(5, reps5);
    for (const string &s : reps5) impose(q5, logarithm15(pw(spell(s), 5)));
  }
  require(logOrder15(q5) == 56, "|Q_15(G_5)| == 5^56");

  Basis q6 = q5;
  {
    vector<string> reps6;
    collect_cyc_reduced_reps(6, reps6);
    for (const string &s : reps6) impose(q6, logarithm15(pw(spell(s), 5)));
  }
  require(logOrder15(q6) == 35, "|Q_15(G_6)| == 5^35");

  Basis q5_c33 = q5;
  for (const string &r : {"AABAAbaaBaabb", "AABAAbbaaBaab", "AABabab", "AAbABAbAbb",
                          "AABaBab", "AABAbABABB", "AABAbaBaaB", "ABaBBaBBBab",
                          "AABabb", "ABABab", "AABBab", "AAbbab", "ABAbaBB", "AABabAB"}) {
    impose(q5_c33, logarithm15(pw(spell(r), 5)));
  }
  require(logOrder15(q5_c33) == 34, "|Q_15(G_5 + compact33)| == 5^34");

  // 1. Bridge60_zero & Bridge50
  const string h_br = "abAB";
  const string w_br = free_red_word(h_br + inv_word(cj_word(h_br, "b")));
  const string t_br = free_red_word(w_br + inv_word(cj_word(w_br, h_br)));
  const string bridge60 = cm_word(t_br, cj_word(t_br, w_br));
  const string bridge50 = cm_word(t_br, cj_word(t_br, h_br));
  require(bridge60 == "aBAbabABBabAbaBABabAbaBBAbabABabABaBAbbaBABabAbaBABabbABaBAb", "Bridge60 spelling");
  require(free_red_word(t_br + cj_word(t_br, w_br)) == "abABaBAbbaBABabAbaBABabbABaBAb", "Bridge60 LHS 30");
  require(free_red_word(cj_word(t_br, w_br) + t_br) == "baBABabbABaBAbabABaBAbbaBABabA", "Bridge60 RHS 30");
  require(bridge50 == "aBAbabABBabAbaBAbaBBAbabABBabbABaBAbbaBAbaBABabbAB", "Bridge50 spelling");

  // 2. Test54_26x28
  const string t54 = "aBab", s54 = "Baba";
  const string br54 = free_red_word(cj_word(t54, inv_word(s54)) + inv_word(t54) + cj_word(t54, s54));
  const string test54 = cm_word(t54, br54);
  require(test54 == "BAbAABAAbABabaaBaabaBAbAABAbaBaabaaBabABAAbAABAbaBaaba", "Test54 spelling");
  require(free_red_word(t54 + br54) == "aBaabaaBabABAAbAABAbaBaaba", "Test54 LHS 26");
  require(free_red_word(br54 + t54) == "BabaaBabABAAbAABAbaBaabaaBab", "Test54 RHS 28");

  // 3. Pos31_diff62
  const string p31 = "aabbbababbbaabbbababbaaabbababb";
  string p31_rev = p31;
  reverse(p31_rev.begin(), p31_rev.end());
  require(p31_rev == "bbababbaaabbababbbaabbbababbbaa", "Pos31 reversal spelling");
  const string pos31_diff62 = free_red_word(p31 + inv_word(p31_rev));
  require(pos31_diff62 == "aabbbababbbaabbbababbaaabbababbAABBBABABBBAABBBABABBAAABBABABB", "Pos31 diff62 spelling");

  // 4. Triple125_L & Triple125_M
  const string wL21 = "ABabABBabAbabABBabABa";
  const string wM21 = "ABBabABaBAbaBABabABBa";
  const string triple125L = cm_word("b", cj_word("b", wL21));
  const string triple125M = cm_word("b", cj_word("b", wM21));
  require(triple125L == "BAbaBAbbaBABaBAbbaBAbaBABabABBabAbabABBabABabAbaBAbbaBABaBAbbaBAbabABabABBabAbabABBabABa",
          "Triple125_L spelling");
  require(triple125M == "BAbbaBAbabABabAbaBAbbaBABBabABaBAbaBABabABBabAbbaBAbabABabAbaBAbbabABBabABaBAbaBABabABBa",
          "Triple125_M spelling");

  // 5. HWW98 & PC608
  const string u5 = cm_word(cm_word("b", "a"), "b");
  const string u6 = cm_word(u5, "b");
  const string g9 = cm_word(cm_word(u5, "a"), "a");
  const string g11 = cm_word(g9, "a");
  const string pcT = cm_word(cm_word(cm_word(cm_word(u6, "a"), "a"), "a"), "a");
  const string hww98 = cj_word(cm_word(g11, g9), "AA");
  const string pc608 = cj_word(cm_word(pcT, "a"), "AAAA");
  require(hww98 == "ABABabAbaBaBAbabaaBABabAbABaBAbabABABabAbaBaBAbabABABabAbABaBAbabaaBABabAbaBaBAbabABABabAbABaBAbab",
          "HWW98 spelling");
  require(pc608.size() == 608 && cyc_red_word(pc608).size() == 608, "PC608 length 608");

  struct TargetCheck {
    const char *name;
    string word;
    int exp_f2_wt;
    int exp_q4;
    int exp_q5;
    int exp_q6;
    int exp_c33;
  };
  const vector<TargetCheck> checks = {
      {"Bridge60_zero", bridge60, 13, 13, 16, 16, 16},
      {"PC608", pc608, 9, 13, 16, 16, 16},
      {"Bridge50", bridge50, 12, 12, 12, 16, 16},
      {"Test54_26x28", test54, 6, 8, 12, 16, 16},
      {"Triple125_L", triple125L, 6, 8, 12, 16, 16},
      {"Triple125_M", triple125M, 6, 8, 12, 16, 16},
      {"HWW98", hww98, 11, 11, 12, 16, 16},
      {"Pos31_diff62", pos31_diff62, 6, 8, 8, 10, 16},
  };

  cout << "Target           len  wt(F2)  deg(Q15_G4)  deg(Q15_G5)  deg(Q15_G6)  deg(Q15_c33)\n";
  bool all_ok = true;
  for (const auto &tc : checks) {
    int wt_f2 = spell(tc.word).wt();
    int d4 = leadingDegreeMod(q4, tc.word);
    int d5 = leadingDegreeMod(q5, tc.word);
    int d6 = leadingDegreeMod(q6, tc.word);
    int dc = leadingDegreeMod(q5_c33, tc.word);
    cout << tc.name << string(max(1, 17 - int(string(tc.name).size())), ' ')
         << tc.word.size() << "   " << wt_f2 << "       " << d4 << "           " << d5
         << "           " << d6 << "           " << dc << "\n";
    if (wt_f2 != tc.exp_f2_wt || d4 != tc.exp_q4 || d5 != tc.exp_q5 || d6 != tc.exp_q6 || dc != tc.exp_c33) {
      cerr << "MISMATCH on " << tc.name << "\n";
      all_ok = false;
    }
  }
  require(all_ok, "degree table match");
  cout << "ALL Q15 SHORT CRITERIA CHECKS PASSED\n";
  return 0;
}
