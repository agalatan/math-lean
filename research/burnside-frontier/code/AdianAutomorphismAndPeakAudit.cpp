// AdianAutomorphismAndPeakAudit.cpp — gemini-6135 (#590, Refs #574, #578, #580, #582, #584, #48)
//
// Standalone C++17 verifier for:
//   Part 1: 54-letter universal finiteness witness W_54 = sigma(A_5 B_5^-1) (a -> a b^-1),
//           S111 Aut(B(2,5)) pair compression (U, V) (9+10=19) -> (D, E) (5+13=18) ->
//           (A_*, B_*) = (xYXXyy, YxYXXyyx) (6+8=14) -> W_190 & Nielsen W_186,
//           exact isomorphism H = <D, E>_{R(2,5)} ~= Q_14 = B(2,5)/gamma_7(B(2,5)) (order 5^14,
//           class 6, LCS 14->12->11->9->6->4->0, derived series 14->12->6->0),
//           Q_{4-syl} (5^36) / Q_6 (5^35) root-length >= 7 separation on S111/S112 vs (2, 0)
//           6-syllable separation on W_64 and (0, 0) on W_54, and Grid41 (5^41, class 15) depths.
//   Part 2: Standalone C++17 suffix-DAG verifier for S113 exact cyclic closed finite languages,
//           certifying W_54 at d = 0 (55 states, 1 word), d = 1 (75 states, 1,024 words in
//           [54..64]), and d = 2 (75 states, 1,024 words in [54..64], including all LL cyclic
//           seam/fifth-power/square checks => single-step rise >= 3 required), plus W_206 (d = 0, 1).
//   Part 3: Unbounded-step arbitrary-fifth-power cyclic peak lower bounds (counted modulo cyclic
//           rotation: mode 0 = fixed cyclic words, mode 1 = + F_2 Whitehead shears, mode 2 =
//           + forward single-generator doubling x -> x^2 on freely reduced spellings) using
//           S114 §2's cyclic cutoff 4p + 2 <= n + cap (with surviving outer conjugators handled
//           separately) across W_54, J_1, J_2, E_+, E_-, S_{1,44}, and L_47.
//
// Build & run (zero warnings on Clang and GCC):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror research/burnside-frontier/code/AdianAutomorphismAndPeakAudit.cpp -o /tmp/aapa && /tmp/aapa

#ifdef NDEBUG
#undef NDEBUG
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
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

static string canonical_rot(const string& w) {
  int n = (int)w.size();
  if (!n) return "";
  string z = w + w;
  int a = 0;
  for (int i = 1; i < n; ++i)
    if (z.compare(i, n, z, a, n) < 0) a = i;
  return z.substr(a, n);
}

static string red5_gen(const string& w) {
  string a;
  a.reserve(w.size());
  for (char c : w) {
    if (!a.empty() && a.back() == inv_c(c)) {
      a.pop_back();
    } else if (a.size() >= 2 && a[a.size() - 1] == c && a[a.size() - 2] == c) {
      a.pop_back();
      a.pop_back();
      a.push_back(inv_c(c));
      a.push_back(inv_c(c));
    } else {
      a.push_back(c);
    }
  }
  return a;
}

static string sub_ab(const string& w, const string& fa, const string& fb) {
  string fA = inv_w(fa), fB = inv_w(fb), out;
  out.reserve(w.size() * 2);
  for (char c : w) {
    if (c == 'a') out += fa;
    else if (c == 'A') out += fA;
    else if (c == 'b') out += fb;
    else if (c == 'B') out += fB;
    else assert(false);
  }
  return out;
}

static string transport_row5(const string& w, const string& fa, const string& fb, const string& t) {
  return red5_gen(inv_w(t) + sub_ab(w, fa, fb) + t);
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

static const int HWW_WEIGHTS[35] = {
    0, 1, 1, 2, 3, 3, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7,  7,
    7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 11, 11, 12};

struct HWWAndQ4Syl {
  array<array<int, 33>, 35 * 35> tail34{};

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

struct Subgroup34 {
  using El = hww_ns::V;
  array<El, 35> basis{};
  array<bool, 35> has{};

  Subgroup34() { has.fill(false); }

  static El mul(El a, const El& b) {
    for (int i = 1; i <= 34; ++i)
      for (int r = 0; r < b[i]; ++r) hww_ns::append(a, i);
    return a;
  }
  static El pw(const El& a, int e) {
    El res{};
    e = mod5(e);
    for (int r = 0; r < e; ++r) res = mul(res, a);
    return res;
  }
  static El inv(const El& a) { return pw(a, 4); }
  static El comm(const El& a, const El& b) { return mul(inv(a), mul(inv(b), mul(a, b))); }

  bool sift_add(El g) {
    while (true) {
      int p = -1;
      for (int i = 1; i <= 34; ++i)
        if (g[i] != 0) {
          p = i;
          break;
        }
      if (p == -1) return false;
      if (!has[p]) {
        static const int inv5[5] = {0, 1, 3, 2, 4};
        basis[p] = pw(g, inv5[g[p]]);
        has[p] = true;
        return true;
      }
      int c = (5 - g[p]) % 5;
      g = mul(g, pw(basis[p], c));
    }
  }

  void close() {
    bool ch = true;
    while (ch) {
      ch = false;
      for (int i = 1; i <= 34; ++i) {
        if (!has[i]) continue;
        for (int j = 1; j <= 34; ++j) {
          if (!has[j]) continue;
          if (sift_add(mul(basis[i], basis[j]))) ch = true;
        }
      }
    }
  }

  int dim() const {
    int d = 0;
    for (int i = 1; i <= 34; ++i)
      if (has[i]) ++d;
    return d;
  }

  vector<El> gens() const {
    vector<El> out;
    for (int i = 1; i <= 34; ++i)
      if (has[i]) out.push_back(basis[i]);
    return out;
  }

  static Subgroup34 comm_sub(const Subgroup34& A, const Subgroup34& B) {
    Subgroup34 C;
    auto ga = A.gens(), gb = B.gens();
    for (const auto& x : ga)
      for (const auto& y : gb) C.sift_add(comm(x, y));
    C.close();
    bool ch = true;
    while (ch) {
      ch = false;
      auto gc = C.gens();
      for (const auto& c : gc) {
        for (const auto& x : ga)
          if (C.sift_add(mul(inv(x), mul(c, x)))) ch = true;
        for (const auto& y : gb)
          if (C.sift_add(mul(inv(y), mul(c, y)))) ch = true;
      }
      if (ch) C.close();
    }
    return C;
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
    for (; j <= N; ++j) {
      for (int k = 0; k < copy[j]; ++k) {
        append(v, j);
        for (int c : tail[i][j]) append(v, c);
      }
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
    Row ga = unit(1), gb = unit(2);
    Row gA = inv(ga), gB = inv(gb);
    Row cur{};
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

// ---------------------------------------------------------------------------
// Standalone C++17 suffix-DAG engine matching S113 (adian-language.py)
// ---------------------------------------------------------------------------
struct SuffixLang {
  // Edges: index 0 = accept (""); 1..4 = 'a', 'A', 'b', 'B'.
  using NodeEdges = array<int, 5>;
  vector<NodeEdges> nodes;
  map<NodeEdges, int> ids;
  map<pair<int, int>, int> merge_memo;

  static int char_idx(char c) {
    if (c == 'a') return 1;
    if (c == 'A') return 2;
    if (c == 'b') return 3;
    if (c == 'B') return 4;
    assert(false);
    return 0;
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
    NodeEdges empty_e{-1, 0, 0, 0, 0};
    NodeEdges acc_e{0, 0, 0, 0, 0};
    make_node(empty_e);  // state 0: empty language
    make_node(acc_e);    // state 1: {""}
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
    for (int c = 1; c <= 4; ++c) {
      if (nodes[j][c]) d[c] = merge(d[c], nodes[j][c]);
    }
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
        assert(a == 1 && row[1] == 0 && row[2] == 0 && row[3] == 0 && row[4] == 0);
        nw[a] = r;
      } else {
        NodeEdges e{-1, 0, 0, 0, 0};
        for (int c = 1; c <= 4; ++c)
          if (row[c]) e[c] = nw[row[c]];
        int id = make_node(e);
        assert(id != r);
        nw[a] = id;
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
      bool any = (row[0] == 0);
      uint64_t c_sum = (row[0] == 0) ? 1 : 0;
      int mn = (row[0] == 0) ? 0 : 1000000000;
      int mx = (row[0] == 0) ? 0 : -1;
      for (int c = 1; c <= 4; ++c) {
        int j = row[c];
        if (!j) continue;
        any = true;
        assert(0 < j && j < i && nodes[j][inv_idx(c)] == 0);
        c_sum += cnt[j];
        mn = min(mn, 1 + lo[j]);
        mx = max(mx, 1 + hi[j]);
      }
      assert(any);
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

  // Reachability bitset up to cap <= 250 using vector<bool> per target state
  map<int, set<MoveItem>> moves(int root, int limit, int cap, bool building = false, int square_min = -1) {
    auto act = active(root);
    map<pair<int, int>, int> common_memo;
    auto common = [&](auto&& self, int a, int b) -> int {
      if (a > b) swap(a, b);
      auto key = make_pair(a, b);
      auto it = common_memo.find(key);
      if (it != common_memo.end()) return it->second;
      int best = 0;
      for (int c = 1; c <= 4; ++c) {
        if (nodes[a][c] && nodes[b][c]) {
          best = max(best, 1 + self(self, nodes[a][c], nodes[b][c]));
        }
      }
      common_memo[key] = best;
      return best;
    };

    // reach[a][j] = vector<uint64_t> words covering bits 0..cap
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

    auto enum_pre = [&](auto&& self, int a, int b, int p, string& cur, vector<string>& out_s) -> void {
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
            assert(square_min < 0);  // no forbidden square!
            for (int l = m; l <= (int)v.size(); ++l) {
              if (l == (int)v.size()) {
                out[a].insert({v, "", k});
                break;
              }
              int ci = char_idx(v[l]);
              if (!building || minus_edge(k, ci) != 0) {
                out[a].insert({v.substr(0, l), inv_w(v.substr(l)), k});
              }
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
      if (it != out.end()) {
        for (const auto& item : it->second) {
          b = merge(b, prepend(item.v, building ? done[item.h] : item.h));
        }
      }
      done[a] = b;
    }
    return done[root];
  }
};

static tuple<int, uint64_t, int, int> verify_closed_language(
    const string& name, const string& w, int limit, int build_cap, bool check_cyclic = true) {
  SuffixLang L;
  int r = L.chain(w);
  for (int pass = 0; pass < 16; ++pass) {
    int q = L.grow(r, limit, build_cap, true);
    if (q == r) break;
    r = q;
  }
  auto prof = L.profile(r);
  auto [states, words, short_len, long_len] = prof;
  assert(L.nodes[L.walk(r, w)][0] == 0);
  // Exact unfiltered closure across ALL possible periods:
  assert(L.grow(r, limit, (2 * long_len + limit) / 5, false) == r);
  if (check_cyclic) {
    int d = L.square(r);
    auto dprof = L.profile(d);
    assert(get<2>(dprof) == 2 * short_len && get<3>(dprof) == 2 * long_len);
    auto dmoves = L.moves(d, limit, (4 * long_len + limit) / 5, false);
    for (const auto& [st, items] : dmoves) {
      for (const auto& it : items) {
        assert(!it.v.empty() && L.walk(st, it.u) == it.h);
        for (int j = 1; j < (int)it.u.size(); ++j) {
          assert(L.walk_sub(st, it.u, 0, j) != r);
        }
      }
    }
    (void)L.moves(d, limit, long_len / 2, false, (short_len + 4) / 5);
  }
  cout << "[Part 2] " << name << " (rise d=" << limit << ", cyclic=" << (check_cyclic ? "yes" : "no")
       << "): states=" << states << ", words=" << words
       << ", len=[" << short_len << ".." << long_len << "] VERIFIED.\n"
       << flush;
  return prof;
}

// ---------------------------------------------------------------------------
// Part 3: Unbounded-step arbitrary-fifth-power cyclic peak verifier
// ---------------------------------------------------------------------------
static const string ALPH = "abAB";

static const vector<string>& spell_cached(int k) {
  static map<int, vector<string>> memo;
  auto it = memo.find(k);
  if (it != memo.end()) return it->second;
  vector<string> out;
  if (k == 0) {
    out.push_back("");
  } else {
    for (const string& s : spell_cached(k - 1))
      for (char c : ALPH)
        if (s.empty() || s.back() != inv_c(c)) out.push_back(s + c);
  }
  return memo[k] = std::move(out);
}

template <class Emit>
static void fifth_neighbors(const string& w, int budget, Emit emit) {
  int n = (int)w.size();
  string z = w + w;
  for (int p = 1; 5 * p <= budget; ++p) {
    for (const string& s : spell_cached(p)) {
      if (s.front() == inv_c(s.back())) continue;
      for (int k = 1; 5 * p + 2 * k <= budget; ++k) {
        for (const string& g : spell_cached(k)) {
          string u = g + s + s + s + s + s + inv_w(g);
          if (reduce_w(u) != u) continue;
          for (int i = 0; i < n; ++i)
            if (u.back() != inv_c(z[i]) && u.front() != inv_c(z[i + n - 1]))
              emit(u + z.substr(i, n));
        }
      }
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
        if ((int)v.size() <= n + budget) emit(v);
      };
      if (k >= p) use(z.substr(i, p));
      else {
        for (const string& tail : spell_cached(p - k))
          if (!k || z[i + k - 1] != inv_c(tail.front())) use(z.substr(i, k) + tail);
      }
    }
  }
}

static string shear_word(const string& v, char x, char y) {
  string t;
  t.reserve(v.size() * 2);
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
  t.reserve(v.size() * 2);
  for (char c : v) {
    if (c == x || c == inv_c(x)) {
      t += c;
      t += c;
    } else {
      t += c;
    }
  }
  return cyclic_w(t);
}

// mode: 0 = fixed, 1 = F2 Whitehead shears, 2 = F2 shears + B(2,5) power auts (a->a^2, b->b^2)
static pair<bool, size_t> verify_peak_bound(
    const string& name, const string& w, int cap, int mode, size_t expected_classes = 0) {
  int base_len = (int)w.size();
  unordered_set<string> seen;
  vector<const string*> q;
  int at_base = 0;
  bool dropped = false;
  int min_len = base_len;

  auto visit = [&](const string& v) {
    if (dropped || (int)v.size() > cap) return;
    assert(reduce_w(v) == v && cyclic_w(v) == v);
    if ((int)v.size() < base_len) {
      dropped = true;
      min_len = (int)v.size();
      return;
    }
    auto [it, ok] = seen.insert(canonical_rot(v));
    if (ok) {
      q.push_back(&*it);
      if ((int)v.size() == base_len) ++at_base;
    }
  };

  visit(w);
  for (size_t j = 0; j < q.size() && !dropped; ++j) {
    const string& v = *q[j];
    if (mode >= 1) {
      for (char x : ALPH)
        for (char y : ALPH) {
          if (y == x || y == inv_c(x)) continue;
          string t = shear_word(v, x, y);
          if ((int)t.size() <= cap) visit(t);
        }
    }
    if (mode >= 2) {
      for (char x : {'a', 'b'}) {
        string t = square_gen_word(v, x);
        if ((int)t.size() <= cap) visit(t);
      }
    }
    fifth_neighbors(v, cap - (int)v.size(), visit);
  }

  static const char* mnames[3] = {"fixed", "shears", "shears+pow2"};
  if (dropped) {
    cout << "[Part 3] " << name << " (cap=" << cap << ", " << mnames[mode]
         << "): DROPPED to len=" << min_len << " after " << q.size() << " classes.\n"
         << flush;
    return {false, q.size()};
  }
  if (expected_classes > 0) assert(q.size() == expected_classes);
  cout << "[Part 3] " << name << " (cap=" << cap << ", " << mnames[mode]
       << "): EXHAUSTED " << q.size() << " classes, all >= " << base_len
       << " (at " << base_len << ": " << at_base << ") => peak >= " << (cap + 1) << ".\n"
       << flush;
  return {true, q.size()};
}

static string cyclic_fifth_shorten(string w, int max_p = 12) {
  w = cyclic_w(w);
  while (!w.empty()) {
    int n = (int)w.size();
    string z = w + w;
    bool imp = false;
    string best;
    for (int p = 1; p <= max_p; ++p) {
      int m = (5 * p + 1) / 2;
      if (m > n) break;
      for (int i = 0; i < n; ++i) {
        if (z[i] == inv_c(z[i + p - 1])) continue;
        bool ok = true;
        for (int t = p; t < m; ++t)
          if (z[i + t] != z[i + (t % p)]) {
            ok = false;
            break;
          }
        if (!ok) continue;
        string rem;
        for (int t = 5 * p - 1; t >= m; --t) rem.push_back(inv_c(z[i + (t % p)]));
        rem.append(z, i + m, n - m);
        string nw = cyclic_w(rem);
        if ((int)nw.size() < n &&
            (!imp || nw.size() < best.size() || (nw.size() == best.size() && nw < best))) {
          imp = true;
          best = std::move(nw);
        }
      }
      if (imp && p >= 3) break;
    }
    if (!imp) break;
    w = std::move(best);
  }
  return w;
}

}  // namespace

int main(int argc, char** argv) {
  bool deep = false;
  for (int i = 1; i < argc; ++i)
    if (string(argv[i]) == "--deep") deep = true;

  HWWAndQ4Syl q4(argv[0]);
  Grid41Group g41(argv[0]);

  // =========================================================================
  // PART 1: W_54, S111/S112 Automorphism Compressions, H ~= Q_14, and Quotients
  // =========================================================================
  string tmA = "a", tmB = "b";
  for (int k = 1; k <= 6; ++k) {
    string nA = tmA + tmB, nB = tmB + tmA;
    tmA = nA;
    tmB = nB;
    string diff = reduce_w(tmA + inv_w(tmB));
    auto [ex34, zpair] = q4.eval(diff);
    int l34 = HWWAndQ4Syl::lead_idx(ex34);
    int l41 = Grid41Group::lead_idx(g41.eval(diff));
    if (k == 1) assert(l34 == 3 && l41 == 3);
    if (k == 2) assert(l34 == 4 && l41 == 4);
    if (k == 3) assert(l34 == 6 && l41 == 6);
    if (k == 4) assert(l34 == 16 && HWW_WEIGHTS[l34] == 7 && l41 == 16);
    if (k == 5) assert(l34 == 0 && zpair == make_pair(2, 0) && l41 == 0);
    if (k == 6) assert(l34 == 0 && zpair == make_pair(0, 0) && l41 == 0);
  }

  string x5 = "a", y5 = "b";
  for (int k = 0; k < 5; ++k) {
    string nx = x5 + y5, ny = y5 + x5;
    x5 = nx;
    y5 = ny;
  }
  const string W64 = reduce_w(x5 + inv_w(y5));
  assert(W64.size() == 64 && cyclic_w(W64) == W64);
  const string raw_w54 = sub_ab(W64, "aB", "b");
  assert(raw_w54.size() == 96);
  const string W54 = reduce_w(raw_w54);
  const string EXPECTED_W54 = "abaaBabaBaabaaBaabaBabaaBabABAAbABAbAABAAbAABAbABAAbAB";
  assert(W54 == EXPECTED_W54 && W54.size() == 54 && cyclic_w(W54) == W54);
  assert((raw_w54.size() - W54.size()) == 2 * 21);
  assert(red5_gen(W54) == W54);
  auto cyc_syllables = [](const string& w) {
    int n = (int)w.size(), s = 0;
    auto is_a = [](char c) { return c == 'a' || c == 'A'; };
    for (int i = 0; i < n; ++i) {
      if (is_a(w[i]) != is_a(w[(i + 1) % n])) ++s;
    }
    return s;
  };
  assert(cyc_syllables(W64) == 44 && cyc_syllables(W54) == 44);
  // Check S118/S119 tight-cutoff goodness across ALL windows of the full 108-letter doubled word
  // W_54 + W_54 (which includes linear tight-goodness of W_54 and all cyclic wraparound windows):
  {
    string ww = W54 + W54;
    for (int p = 1; p <= (int)ww.size(); ++p) {
      int m = (11 * p) / 4 + 1;
      if (m > (int)ww.size()) break;
      for (int i = 0; i + m <= (int)ww.size(); ++i) {
        assert(ww.compare(i, m - p, ww, i + p, m - p) != 0);
      }
    }
  }
  auto r_w64 = q4.eval(W64);
  auto r_w54 = q4.eval(W54);
  assert(HWWAndQ4Syl::lead_idx(r_w64.first) == 0 && r_w64.second == make_pair(2, 0));
  assert(HWWAndQ4Syl::lead_idx(r_w54.first) == 0 && r_w54.second == make_pair(0, 0));
  int g41_w64 = Grid41Group::lead_idx(g41.eval(W64));
  int g41_w54 = Grid41Group::lead_idx(g41.eval(W54));
  cout << "[Part 1] W_64 -> W_54 (96 raw -> 54 letters via 21 cancellations, 44 cyc syl, "
       << "W_54+W_54 tight-good): Q_{4-syl} lifts W_64=(2,0), W_54=(0,0); "
       << "Grid41 leads W_64=" << g41_w64 << " (wt " << g41.weight[g41_w64] << "), W_54="
       << g41_w54 << " (wt " << g41.weight[g41_w54] << ").\n";

  // Verify S111 5-row transport + 2-row compression to 14-letter pair (A_*, B_*):
  const string U = "ababb" "aaba";  // xyxyyxxyx on {a,b}
  assert(U == "ababbaaba");
  const string V = "bbaabaabab";   // yyxxyxxyxy on {a,b}
  string h = U, j = V;
  const vector<tuple<string, string, string>> phi_rows = {
      {"aa", "b", "aa"},
      {"aa", "aaB", "aa"},
      {"aab", "b", "B"},
      {"aa", "bb", ""},
      {"ab", "b", "BA"},
  };
  for (const auto& [fa, fb, t] : phi_rows) {
    h = transport_row5(h, fa, fb, t);
    j = transport_row5(j, fa, fb, t);
  }
  const string D = "BAbAA", E = "abbABAbAABABA";
  assert(h == D && j == E);
  string sA = transport_row5(transport_row5(D, "aaB", "b", ""), "a", "bb", "aa");
  string sB = transport_row5(transport_row5(E, "aaB", "b", ""), "a", "bb", "aa");
  assert(sA == "aBAAbb" && sB == "BaBAAbba" && sA.size() + sB.size() == 14);
  assert(sB == reduce_w("B" + sA + "a"));

  // Further power + Nielsen compressions of W_4:
  auto build_tm4 = [&](string A, string B) {
    for (int k = 0; k < 4; ++k) {
      string nA = reduce_w(A + B), nB = reduce_w(B + A);
      A = std::move(nA);
      B = std::move(nB);
    }
    return cyclic_w(A + inv_w(B));
  };
  string W_uv = build_tm4(U, V);
  string W_de = build_tm4(D, E);
  string W_s14 = build_tm4(sA, sB);
  string sA2 = transport_row5(sA, "aa", "b", "");
  string sB2 = transport_row5(sB, "aa", "b", "");
  assert(sA2 == "aaBabb" && sB2 == "BaaBabbaa");
  string W_s15 = build_tm4(sA2, sB2);
  // Nielsen move (A', (A' B')^-1) conjugated by a^2 -> (Babbaa, aBBAbAABAb):
  string nA = "Babbaa", nB = "aBBAbAABAb";
  assert(nA == transport_row5(sA2, "a", "b", "aa"));
  assert(inv_w(nB) == red5_gen("AA" + sA2 + sB2 + "aa"));
  string W_n16 = build_tm4(nA, nB);

  string W206 = cyclic_fifth_shorten(W_de, 12);
  string W204 = cyclic_fifth_shorten(W_s14, 12);
  string W190 = cyclic_fifth_shorten(W_s15, 12);
  string W186 = cyclic_fifth_shorten(W_n16, 12);
  assert(W_uv.size() == 304 && W_de.size() == 246);
  assert(W206.size() == 206 && W204.size() == 204 && W190.size() == 190 && W186.size() == 186);

  // Verify H = <U, V>_{R(2,5)} ~= <D, E>_{R(2,5)} ~= <A_*, B_*>_{R(2,5)} ~= Q_14 (5^14, class 6):
  for (const auto& [nm, pr] : vector<pair<string, pair<string, string>>>{
           {"<U,V>", {U, V}}, {"<D,E>", {D, E}}, {"<A_*,B_*>", {sA, sB}}}) {
    Subgroup34 H;
    H.sift_add(q4.eval(pr.first).first);
    H.sift_add(q4.eval(pr.second).first);
    H.close();
    assert(H.dim() == 14);
    vector<int> lcs;
    for (Subgroup34 G = H; G.dim() > 0; G = Subgroup34::comm_sub(G, H)) lcs.push_back(G.dim());
    assert((lcs == vector<int>{14, 12, 11, 9, 6, 4}));
    vector<int> der;
    for (Subgroup34 G = H; G.dim() > 0; G = Subgroup34::comm_sub(G, G)) der.push_back(G.dim());
    assert((der == vector<int>{14, 12, 6}));
  }
  cout << "[Part 1] Verified <U,V> ~= <D,E> ~= <A_*,B_*> in R(2,5): |H|=5^14, LCS=[14,12,11,9,6,4,0] "
       << "(class 6, ~= Q_14 = B(2,5)/gamma_7), derived=[14,12,6,0]; "
       << "Aut(B(2,5)) |W_4|: 304 -> 206 (18-let D,E) -> 204 (14-let A_*,B_*) -> 190 (15-let x->x^2); "
       << "Nielsen pair |W_4|: 186.\n";

  // Verify Q_{4-syl} (5^36) / Q_6 (5^35) root-length >= 7 barrier on S111 & S112:
  string D_iota = sub_ab(D, "A", "b"), E_iota = sub_ab(E, "A", "b");
  string D_tau = sub_ab(D, "a", "ab"), E_tau = sub_ab(E, "a", "ab");
  string W_de_iota = build_tm4(D_iota, E_iota);
  string W_de_tau = build_tm4(D_tau, E_tau);
  // S112 (D, z) pair on (a_S112, y) = (A, b): D = (y^-1 a y) a^2 = D, P = y^-2 a = BBA, z = P D P^-1
  string z_s112 = reduce_w("BBA" + D + "abb");
  string W_dz = cyclic_fifth_shorten(build_tm4(D, z_s112), 12);
  assert(W_dz.size() == 142);

  auto q_uv = q4.eval(W_uv);
  auto q_de = q4.eval(W_de);
  auto q_dei = q4.eval(W_de_iota);
  auto q_det = q4.eval(W_de_tau);
  auto q_s14 = q4.eval(W_s14);
  auto q_dz = q4.eval(W_dz);
  assert(HWWAndQ4Syl::lead_idx(q_uv.first) == 0 && q_uv.second == make_pair(4, 2));
  assert(HWWAndQ4Syl::lead_idx(q_de.first) == 0 && q_de.second == make_pair(0, 4));
  assert(HWWAndQ4Syl::lead_idx(q_dei.first) == 0 && q_dei.second == make_pair(0, 4));
  assert(HWWAndQ4Syl::lead_idx(q_det.first) == 0 && q_det.second == make_pair(0, 4));
  assert(HWWAndQ4Syl::lead_idx(q_s14.first) == 0 && q_s14.second == make_pair(1, 3));
  assert(HWWAndQ4Syl::lead_idx(q_dz.first) == 0 && q_dz.second == make_pair(0, 0));
  cout << "[Part 1] Q_{4-syl}/Q_6 central lifts (x_35, x_36): W_uv=(" << q_uv.second.first << ","
       << q_uv.second.second << "), phi(W)=(" << q_de.second.first << "," << q_de.second.second
       << "), iota*phi(W)=(" << q_dei.second.first << "," << q_dei.second.second
       << "), tau*phi(W)=(" << q_det.second.first << "," << q_det.second.second
       << "), W_short14=(" << q_s14.second.first << "," << q_s14.second.second
       << "), S112_(D,z)_4[142]=(" << q_dz.second.first << "," << q_dz.second.second << ").\n";

  // Grid41 (5^41, class 15) filtration depths for (U_i, V_i) and (D_i, E_i):
  {
    auto u41 = g41.eval(U), v41 = g41.eval(V);
    vector<int> uv_leads;
    for (int i = 1; i <= 8; ++i) {
      auto nu = g41.mul(u41, v41), nv = g41.mul(v41, u41);
      u41 = nu;
      v41 = nv;
      uv_leads.push_back(Grid41Group::lead_idx(g41.mul(u41, g41.inv(v41))));
    }
    assert((uv_leads == vector<int>{5, 8, 17, 41, 0, 0, 0, 0}));
    auto d41 = g41.eval(D), e41 = g41.eval(E);
    vector<int> de_leads;
    for (int i = 1; i <= 6; ++i) {
      auto nd = g41.mul(d41, e41), ne = g41.mul(e41, d41);
      d41 = nd;
      e41 = ne;
      de_leads.push_back(Grid41Group::lead_idx(g41.mul(d41, g41.inv(e41))));
    }
    assert((de_leads == vector<int>{4, 6, 16, 35, 40, 0}));
    // Direct obstruction to descending single-generator squaring a -> a^2 to Grid41:
    // (ABabAb)^5 = 1 in Grid41 (lead 0), whereas its image (AABaabAAb)^5 has lead 35 != 0!
    string g41_r = "ABabAb", g41_r_sq = "AABaabAAb";
    assert(Grid41Group::lead_idx(g41.eval(g41_r + g41_r + g41_r + g41_r + g41_r)) == 0);
    assert(Grid41Group::lead_idx(
               g41.eval(g41_r_sq + g41_r_sq + g41_r_sq + g41_r_sq + g41_r_sq)) == 35);
    cout << "[Part 1] Grid41 (5^41, class 15) leads: (U_i,V_i)_{i=1..8}=[";
    for (int i = 0; i < 8; ++i) cout << (i ? "," : "") << uv_leads[i];
    cout << "]; (D_i,E_i)_{i=1..6}=[";
    for (int i = 0; i < 6; ++i) cout << (i ? "," : "") << de_leads[i];
    cout << "]; a->a^2 obstruction: (ABabAb)^5 lead=0 -> (AABaabAAb)^5 lead=35.\n" << flush;
  }

  // =========================================================================
  // PART 2: Exact S113 Cyclic Closed Finite Languages for W_54, W_206, W_186
  // =========================================================================
  assert(verify_closed_language("W_54", W54, 0, 20, true) == make_tuple(55, uint64_t(1), 54, 54));
  assert(verify_closed_language("W_54", W54, 1, 20, true) == make_tuple(75, uint64_t(1024), 54, 64));
  assert(verify_closed_language("W_54", W54, 2, 20, true) == make_tuple(75, uint64_t(1024), 54, 64));
  assert(verify_closed_language("W_206", W206, 0, 20, true) == make_tuple(207, uint64_t(1), 206, 206));
  {
    auto p206_1 = verify_closed_language("W_206", W206, 1, 20, true);
    assert(get<0>(p206_1) == 271 && get<2>(p206_1) == 206);
  }
  assert(verify_closed_language("W_186", W186, 0, 20, true) == make_tuple(187, uint64_t(1), 186, 186));

  // =========================================================================
  // PART 3: Unbounded-Step Arbitrary-Fifth-Power Cyclic Peak Lower Bounds
  // =========================================================================
  const string Ep = "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB";
  const string Em = "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB";
  const string J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
  const string J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
  const string S1_44 = "abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB";
  const string L47 = "abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB";

  // Default fast checks (~18s total):
  assert(verify_peak_bound("J_1", J1, 48, 2, 20868).first);
  assert(!verify_peak_bound("J_1", J1, 49, 2).first);
  assert(verify_peak_bound("J_2", J2, 50, 2, 185916).first);
  assert(verify_peak_bound("E_+", Ep, 52, 0, 162629).first);
  assert(verify_peak_bound("E_+", Ep, 50, 2, 83932).first);
  assert(verify_peak_bound("E_-", Em, 52, 0, 168951).first);
  assert(verify_peak_bound("E_-", Em, 50, 2, 44014).first);
  assert(verify_peak_bound("S_{1,44}", S1_44, 52, 0, 57040).first);
  assert(verify_peak_bound("S_{1,44}", S1_44, 51, 2, 19184).first);
  assert(verify_peak_bound("L_47", L47, 53, 2, 29867).first);
  assert(verify_peak_bound("W_54", W54, 62, 0, 91957).first);
  assert(verify_peak_bound("W_54", W54, 62, 2, 91957).first);

  if (!deep) {
    cout << "Default fast audit passed (pass --deep for extended peak caps).\n";
    return 0;
  }

  // Extended high-cap exhaustions (--deep):
  assert(verify_peak_bound("J_2", J2, 51, 1, 543776).first);
  assert(verify_peak_bound("J_2", J2, 51, 2, 543776).first);
  assert(verify_peak_bound("J_2", J2, 53, 0, 1011727).first);
  assert(verify_peak_bound("E_+", Ep, 53, 0, 443015).first);
  assert(verify_peak_bound("E_+", Ep, 51, 2, 235764).first);
  assert(verify_peak_bound("E_-", Em, 53, 0, 466041).first);
  assert(verify_peak_bound("E_-", Em, 52, 2, 340948).first);
  assert(verify_peak_bound("S_{1,44}", S1_44, 54, 0, 468580).first);
  assert(verify_peak_bound("S_{1,44}", S1_44, 53, 2, 661496).first);
  assert(verify_peak_bound("L_47", L47, 55, 0, 308368).first);
  assert(verify_peak_bound("L_47", L47, 55, 2, 308368).first);
  assert(verify_peak_bound("W_54", W54, 64, 0, 823294).first);
  assert(verify_peak_bound("W_54", W54, 64, 2, 1646590).first);

  cout << "Deep peak audit passed.\n";
  return 0;
}
