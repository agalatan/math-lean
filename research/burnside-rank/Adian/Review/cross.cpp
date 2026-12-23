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

static int count_cyc_syl(const string& w) {
  if (w.empty()) return 0;
  int s = 0, n = (int)w.size();
  for (int i = 0; i < n; ++i)
    if (tolower((unsigned char)w[i]) != tolower((unsigned char)w[(i + 1) % n])) ++s;
  return s == 0 ? 1 : s;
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
int main() {
  vector<string> basis = build_s123_level2_basis();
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
    // Independent S130 triangular-coordinate check with original row labels.
    auto act = [&](array<int,3> point, int gen) {
      auto [i,j,k] = point;
      for(int r=0; r<((gen < 2) ? 1:4);++r) {
        if(gen%2==0) {
          k=mod5(k+j);
          i=mod5(i+1);
        } else {
          k=mod5(k+j+2*i*i*i+i);
          j=mod5(j+3*(i-2)*(i-2));
        }
      }
      return array<int,3>{i,j,k};
    };
    vector<array<int,3>> s130(125);
    s130[0]={0,0,0};
    for(int u=1; u<125; u++) {
      auto [p,c]=tree_par[u];
      s130[u]=act(s130[p],c);
    }
    set<array<int,3>> triangular(s130.begin(), s130.end());
    assert(triangular.size()==125);
    for(int u=0;u<125;u++)for(int c=0;c<4;c++)
      assert(act(s130[u],c)==s130[ctab[u][c]]);
    // Direct closure ignoring sifting.
    auto enumerate = [&](vector<Mag4> gen){
      vector<Mag4> todo(1,idM);
      set<Mag4> all(todo.begin(),todo.end());
      for (size_t r=0;r<todo.size();++r) {
        for(const Mag4 &g:gen) {
          auto next=mulM(todo[r],g);
          if(all.insert(next).second)todo.push_back(next);
        }
      }
      return all;
    };
    auto whole = enumerate({m_a,m_b});
    vector<Mag4> hgen;
    for(const string &bw : basis)hgen.push_back(evalM(bw));
    auto sub=enumerate(hgen);
    assert(sub.size()==3125 && whole.size()==390625);
    for(const auto& rep:coset_rep)for(const auto& h:sub)
      assert(whole.erase(mulM(h,rep))==1);
    assert(whole.empty());
    cout<<"Direct Magnus subgroup 3125/390625, 125 disjoint cosets, all 500 transitions match S130 triangular coordinates."<<endl;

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
}
