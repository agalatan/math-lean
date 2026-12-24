// q15_finiteness_partners.cpp — Exact F_5^22 K_15 = ker(Q_15(G_5) ->> R(2,5)) module verifier
// Deposited by gemini-a631, task #891 (refs #850, #859).
//
// Build & run (~35s default L<=10 single-root & L<=7 2-factor checks; pass --full for L<=11 & L<=8):
//   c++ -O3 -std=c++17 -isystem ../../burnside-star/code q15_finiteness_partners.cpp -o q15_finiteness_partners
//   ./q15_finiteness_partners [--full]
//
// Verifies in the exact degree-15 truncated Magnus algebra over F_5 (zero floating-point trust):
//   1. Static-brick pro-5 quotients:
//        |Q_15(G_5)| = 5^56, |Q_15(G_5 + stock8)| = 5^40,
//        |Q_15(G_5 + compact33)| = |Q_15(G_6 + stock8)| = 5^34 = |R(2,5)|,
//      and survival of the manifest targets inside Q_15(G_5 + stock8).
//   2. Elementary abelian module K_15 = ker(Q_15(G_5) ->> R(2,5)) ~= F_5^22 (since K_15 <= D_8,
//      [D_8, D_8] <= D_16 = 1, D_8^5 = 1), exact Q_15(G_5)-conjugacy orbit sizes, exhaustive
//      single-root thresholds (p_min^(1)(Adjacent76) = 9 via (AAbaBAbAB)^5; p_min^(1)(J1) = 10;
//      no single-root hit at L <= 10 [or L <= 11 with --full] for W42, D44, W52, W54, W58, J2),
//      and exact minimum-factor heavy fifth-power partners P_60, P_78, P_82, and (BAAbaa)^10.

constexpr int n = 15;
#include <Magnus.hpp>

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <queue>
#include <string>
#include <unordered_map>
#include <vector>

namespace {

int logOrder15(const Basis &b) { return nc + 8 - b.depth(); }

void require(bool cond, const char *msg) {
  if (!cond) {
    cerr << "VERIFICATION FAILED: " << msg << "\n";
    exit(1);
  }
}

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

string theta_word(const string &s) {
  string r = inv_word(s);
  for (char &c : r) {
    if (c == 'b') c = 'B';
    else if (c == 'B') c = 'b';
  }
  return r;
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

Row reduceModQ5(const Basis &q5, Row r) {
  for (int j = 0; j < nc; ++j) {
    if (r[j] && !q5.b[j].empty()) {
      int t = 5 - r[j];
      const auto &v = q5.b[j];
      for (int l = j; l < nc; ++l) r[l] = (r[l] + v[l] * t) % 5;
    }
  }
  return r;
}

int leadingDegreeFromReduced(const Row &r_red) {
  for (int j = 0; j < nc; ++j)
    if (r_red[j]) return len[coords[j]];
  return 16;
}

using Vec22 = array<uint8_t, 22>;
using Mat22 = array<array<uint8_t, 22>, 22>;

inline uint64_t encode22(const Vec22 &v) {
  uint64_t id = 0;
  for (int i = 0; i < 22; ++i) id = id * 5ULL + v[i];
  return id;
}

inline Vec22 decode22(uint64_t id) {
  Vec22 v{};
  for (int i = 21; i >= 0; --i) {
    v[i] = uint8_t(id % 5ULL);
    id /= 5ULL;
  }
  return v;
}

inline Vec22 sub22(const Vec22 &a, const Vec22 &b) {
  Vec22 c{};
  for (int i = 0; i < 22; ++i) c[i] = uint8_t((a[i] + 5 - b[i]) % 5);
  return c;
}

inline Vec22 applyMat22(const Mat22 &M, const Vec22 &v) {
  Vec22 out{};
  for (int i = 0; i < 22; ++i) {
    int s = 0;
    for (int j = 0; j < 22; ++j) s += M[i][j] * v[j];
    out[i] = uint8_t(s % 5);
  }
  return out;
}

int inv5(int x) {
  static const int t[5] = {0, 1, 3, 2, 4};
  return t[(x % 5 + 5) % 5];
}

} // namespace

int main(int argc, char **argv) {
  bool full_mode = (argc > 1 && string(argv[1]) == "--full");
  setup();
  nc = int(coords.size());
  for (int j = 0; j + 1 < nc; ++j) require(len[coords[j]] <= len[coords[j + 1]], "coords degree order");

  // 1. Build Q_15(G_5) and bbeam static-brick quotients
  Basis q5;
  for (int L = 1; L <= 5; ++L) {
    vector<string> reps;
    collect_cyc_reduced_reps(L, reps);
    for (const string &s : reps) impose(q5, logarithm15(pw(spell(s), 5)));
  }
  require(logOrder15(q5) == 56, "|Q_15(G_5)| == 5^56");

  const vector<string> stock8 = {
      "AABAAbaaBaabb", "AABAAbbaaBaab", "AABabab", "AAbABAbAbb",
      "AABaBab", "AABAbABABB", "AABAbaBaaB", "ABaBBaBBBab"
  };
  Basis q5_stock_lin = q5, q5_stock_th = q5;
  for (const string &r : stock8) {
    impose(q5_stock_lin, logarithm15(pw(spell(r), 5)));
    impose(q5_stock_th, logarithm15(pw(spell(r), 5)));
    impose(q5_stock_th, logarithm15(pw(spell(theta_word(r)), 5)));
  }
  require(logOrder15(q5_stock_lin) == 40, "|Q_15(G_5 + stock8_lin)| == 5^40");
  require(logOrder15(q5_stock_th) == 40, "|Q_15(G_5 + stock8_theta)| == 5^40");

  Basis q5_c33 = q5_stock_lin;
  for (const string &r : {"AABabb", "ABABab", "AABBab", "AAbbab", "ABAbaBB", "AABabAB"}) {
    impose(q5_c33, logarithm15(pw(spell(r), 5)));
  }
  require(logOrder15(q5_c33) == 34, "|Q_15(G_5 + compact33)| == 5^34");

  Basis q6_only = q5;
  {
    vector<string> reps6;
    collect_cyc_reduced_reps(6, reps6);
    for (const string &s : reps6) impose(q6_only, logarithm15(pw(spell(s), 5)));
  }
  require(logOrder15(q6_only) == 35, "|Q_15(G_6)| == 5^35 (Q_6)");
  Basis q6_stock = q6_only;
  for (const string &r : stock8) impose(q6_stock, logarithm15(pw(spell(r), 5)));
  require(logOrder15(q6_stock) == 34, "|Q_15(G_6 + stock8)| == 5^34");

  cout << "[1/4] Verified pro-5 static-brick orders: Q_15(G_5)=5^56, Q_15(G_6)=5^35, "
       << "Q_15(G_5+stock8)=5^40, Q_15(G_5+compact33)=Q_15(G_6+stock8)=5^34.\n";

  // 2. Verify explicit Q_15(G_5) heavy-partner identities used in PartnerCriteria.lean!
  const string W42 = "BAbABaabAABaabABAbaBabABAbaaBAAbaaBAbABaba";
  const string D44 = "abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB";
  const string W52 = "BabABAbaaBabABAbABabaaBAbABabaBAbAABabaBAbaBabAABAba";
  const string W54 = "abaaBabaBaabaaBaabaBabaaBabABAAbABAbAABAAbAABAbABAAbAB";
  const string W58 = "aBAbABabABAbaaBabABAbABabaBAbABabaBAbaBabAABAbaBabaBAbABab";
  const string Adj76 = "ABabABabaBAbaBAbABabaBAAbaBAbaBabABabAABaabABAbaBabABabABAbaBAbaaBAbABabaBAb";
  const string CommEplus = "BaabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbABaBabABAbaBabAABaabAABabaBAbABabaBAAbaaBAAbbaBabABAbaBabAABaabAABabaBAbABabaBAAbaaBAA";
  const string J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
  const string J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";

  const string P60_W42 = "AABBabAABBabAABBabAABBabAABBabbaBBAAbaBBAAbaBBAAbaBBAAbaBBAA";
  const string P78_W52 = "BAbabaBBAbabaBBAbabaBBAbabaBBAbabaBAbABBabbABABabbABABabbABABabbABABabbABAbaBa";
  const string P82_W58 = "AAbbABBAAbbABBAAbbABBAAbbABBAAbbABBBABabbabbaBBaabbaBBaabbaBBaabbaBBaabbaBBaBBAbab";
  const string P45_Adj = "AAbaBAbABAAbaBAbABAAbaBAbABAAbaBAbABAAbaBAbAB";
  const string P60_Adj = "BAAbaaBAAbaaBAAbaaBAAbaaBAAbaaBAAbaaBAAbaaBAAbaaBAAbaaBAAbaa";

  auto eq_in_q15 = [&](const string &u, const string &v) {
    E diff = spell(u) * inv(spell(v));
    return !q5.independent(project(logarithm15(diff)), false);
  };
  require(eq_in_q15(CommEplus, ""), "CommEplus == 1 in Q_15(G_5)");
  require(eq_in_q15("aBB" + W42 + "bbA", P60_W42), "aBB * W42 * bbA == P60_W42 in Q_15(G_5)");
  require(eq_in_q15("abbaa" + W52 + "AABBA", P78_W52), "abbaa * W52 * AABBA == P78_W52 in Q_15(G_5)");
  require(eq_in_q15(W58, P82_W58), "W58 == P82_W58 in Q_15(G_5)");
  require(eq_in_q15(Adj76, P45_Adj), "Adj76 == (AAbaBAbAB)^5 in Q_15(G_5)");
  require(eq_in_q15(Adj76, P60_Adj), "Adj76 == (BAAbaa)^10 in Q_15(G_5)");
  cout << "[2/4] Verified exact Q_15(G_5) equality of W42^bbA==P60, W52^AABBA==P78, W58==P82, Adj76==(AAbaBAbAB)^5==(BAAbaa)^10.\n";

  // 3. Build 22-dimensional GL_22(F_5) module K_15 = ker(Q_15(G_5) ->> R(2,5))
  const array<pair<char, E>, 4> gens = {{{'a', A}, {'b', B}, {'A', inv(A)}, {'B', inv(B)}}};
  vector<Row> rref_rows;
  vector<int> rref_pivs;
  vector<E> rref_elems;
  queue<E> bq;
  for (int L : {6, 7}) {
    vector<string> repsL;
    collect_cyc_reduced_reps(L, repsL);
    for (const string &s : repsL) bq.push(pw(spell(s), 5));
  }
  while (!bq.empty() && int(rref_rows.size()) < 22) {
    E cur = bq.front();
    bq.pop();
    Row r = reduceModQ5(q5, project(logarithm15(cur)));
    E elem = cur;
    for (int k = 0; k < int(rref_rows.size()); ++k) {
      int p = rref_pivs[k];
      if (r[p]) {
        int mult = (5 - r[p]) % 5;
        for (int j = 0; j < nc; ++j) r[j] = (r[j] + mult * rref_rows[k][j]) % 5;
        elem = elem * pw(rref_elems[k], mult);
      }
    }
    int piv = -1;
    for (int j = 0; j < nc; ++j)
      if (r[j]) { piv = j; break; }
    if (piv >= 0) {
      int inv_p = inv5(r[piv]);
      for (int j = 0; j < nc; ++j) r[j] = (r[j] * inv_p) % 5;
      elem = pw(elem, inv_p);
      for (int k = 0; k < int(rref_rows.size()); ++k) {
        if (rref_rows[k][piv]) {
          int mult = (5 - rref_rows[k][piv]) % 5;
          for (int j = 0; j < nc; ++j) rref_rows[k][j] = (rref_rows[k][j] + mult * r[j]) % 5;
          rref_elems[k] = rref_elems[k] * pw(elem, mult);
        }
      }
      rref_rows.push_back(r);
      rref_pivs.push_back(piv);
      rref_elems.push_back(elem);
      for (const auto &[ch, g] : gens) {
        (void)ch;
        bq.push(inv(g) * cur * g);
      }
    }
  }
  require(rref_rows.size() == 22, "dim_F5(K_15) == 22");

  auto rowToVec22 = [&](const Row &r_red, Vec22 &out) -> bool {
    for (int k = 0; k < 22; ++k) out[k] = uint8_t(r_red[rref_pivs[k]]);
    for (int j = 0; j < nc; ++j) {
      int expected = 0;
      for (int k = 0; k < 22; ++k) expected += out[k] * rref_rows[k][j];
      if (expected % 5 != r_red[j]) return false;
    }
    return true;
  };

  array<Mat22, 4> M_gen{};
  for (int gi = 0; gi < 4; ++gi) {
    E g = gens[gi].second;
    for (int k = 0; k < 22; ++k) {
      E conj_e = inv(g) * rref_elems[k] * g;
      Row rr = reduceModQ5(q5, project(logarithm15(conj_e)));
      Vec22 col{};
      require(rowToVec22(rr, col), "conjugate lies in K_15");
      for (int i = 0; i < 22; ++i) M_gen[gi][i][k] = col[i];
    }
  }

  struct TargetSpec {
    string name;
    string w;
    int exp_deg;
    size_t exp_orb;
    unordered_map<uint64_t, string> orbit;
    int min_single_L = -1;
  };
  vector<TargetSpec> targets = {
      {"W42", W42, 13, 25, {}, -1},
      {"D44", D44, 12, 25, {}, -1},
      {"W52", W52, 13, 25, {}, -1},
      {"W54", W54, 12, 25, {}, -1},
      {"W58", W58, 14, 1, {}, -1},
      {"Adj76", Adj76, 12, 1, {}, -1},
      {"J1", J1, 12, 25, {}, -1},
      {"J2", J2, 12, 25, {}, -1},
  };

  for (auto &tk : targets) {
    Row rr = reduceModQ5(q5, project(logarithm15(spell(tk.w))));
    require(leadingDegreeFromReduced(rr) == tk.exp_deg, "target leading degree");
    Vec22 v0{};
    require(rowToVec22(rr, v0), "target in K_15");
    uint64_t id0 = encode22(v0);
    queue<uint64_t> q;
    tk.orbit.emplace(id0, "");
    q.push(id0);
    while (!q.empty()) {
      uint64_t cid = q.front();
      q.pop();
      Vec22 cv = decode22(cid);
      const string cp = tk.orbit[cid];
      for (int gi = 0; gi < 4; ++gi) {
        char ch = gens[gi].first;
        if (!cp.empty() && (cp.back() ^ 32) == ch) continue;
        uint64_t nid = encode22(applyMat22(M_gen[gi], cv));
        if (tk.orbit.emplace(nid, cp + ch).second) q.push(nid);
      }
    }
    require(tk.orbit.size() == tk.exp_orb, "exact Q_15(G_5)-conjugacy orbit size");
  }

  const int max_single_L = full_mode ? 11 : 10;
  const int max_pair_L = full_mode ? 8 : 7;
  unordered_map<uint64_t, int> orb6, orb_pair;
  vector<Vec22> vecs6, vecs_pair;

  auto expand_orbit = [&](const Vec22 &seed, unordered_map<uint64_t, int> &mp, vector<Vec22> &out) {
    queue<uint64_t> q;
    uint64_t id0 = encode22(seed);
    if (mp.emplace(id0, int(out.size())).second) {
      out.push_back(seed);
      q.push(id0);
    }
    while (!q.empty()) {
      uint64_t cid = q.front();
      q.pop();
      Vec22 cv = out[mp[cid]];
      for (int gi = 0; gi < 4; ++gi) {
        Vec22 nv = applyMat22(M_gen[gi], cv);
        uint64_t nid = encode22(nv);
        if (mp.emplace(nid, int(out.size())).second) {
          out.push_back(nv);
          q.push(nid);
        }
      }
    }
  };

  for (int L = 6; L <= max_single_L; ++L) {
    vector<string> reps;
    collect_cyc_reduced_reps(L, reps);
    for (const string &u : reps) {
      Row raw = project(logarithm15(pw(spell(u), 5)));
      if (!q5.independent(raw, false)) continue;
      Row rr = reduceModQ5(q5, raw);
      Vec22 vu{};
      require(rowToVec22(rr, vu), "root fifth power in K_15");
      Vec22 vn = sub22(Vec22{}, vu);
      for (const Vec22 &vv : {vu, vn}) {
        uint64_t uid = encode22(vv);
        for (auto &tk : targets) {
          if (tk.min_single_L == -1 && tk.orbit.count(uid)) tk.min_single_L = L;
        }
        if (L == 6) expand_orbit(vv, orb6, vecs6);
        if (L <= max_pair_L) expand_orbit(vv, orb_pair, vecs_pair);
      }
    }
  }
  require(orb6.size() == 200004, "|O_1(L=6)| == 200004");
  if (!full_mode) require(orb_pair.size() == 900004, "|O_1(L<=7)| == 900004");
  else require(orb_pair.size() == 2637614, "|O_1(L<=8)| == 2637614");

  auto has_two_factor = [&](const TargetSpec &tk, const unordered_map<uint64_t, int> &mp, const vector<Vec22> &vs) {
    for (const auto &[tid, gs] : tk.orbit) {
      (void)gs;
      Vec22 tv = decode22(tid);
      for (const Vec22 &v1 : vs) {
        if (mp.count(encode22(sub22(tv, v1)))) return true;
      }
    }
    return false;
  };

  for (const auto &tk : targets) {
    bool hit6 = has_two_factor(tk, orb6, vecs6);
    bool hitP = has_two_factor(tk, orb_pair, vecs_pair);
    cout << "  " << tk.name << " (deg " << tk.exp_deg << ", |orb|=" << tk.exp_orb
         << "): single_hit_L<=" << max_single_L << "=" << tk.min_single_L
         << ", m<=2_at_L=6=" << hit6 << ", m<=2_at_L<=" << max_pair_L << "=" << hitP << "\n";
    if (tk.name == "Adj76") require(tk.min_single_L == 9 && hit6 && hitP, "Adj76 thresholds");
    else if (tk.name == "J1") require(tk.min_single_L == 10 && !hit6 && !hitP, "J1 thresholds");
    else if (tk.name == "W42") require(tk.min_single_L == -1 && hit6 && hitP, "W42 thresholds");
    else if (tk.name == "W52" || tk.name == "W58") require(tk.min_single_L == -1 && !hit6 && hitP, "W52/W58 thresholds");
    else require(tk.min_single_L == -1 && !hit6 && !hitP, "D44/W54/J2 thresholds");
  }

  cout << "[3/4] Verified exact single-root (L<=" << max_single_L << ") and 2-factor (L<=" << max_pair_L
       << ") thresholds in K_15 ~= F_5^22.\n";
  cout << "[4/4] ALL CHECKS PASSED.\n";
  return 0;
}
