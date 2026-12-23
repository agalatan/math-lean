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

static string cyclic_w(const string& w) {
  string r = reduce_w(w);
  int i = 0, n = (int)r.size();
  while (i < n - 1 - i && r[i] == inv_c(r[n - 1 - i])) ++i;
  if (2 * i >= n) return "";
  return r.substr(i, n - 2 * i);
}

static int count_cyc_syl(const string& w) {
  if (w.empty()) return 0;
  int s = 0, n = (int)w.size();
  for (int i = 0; i < n; ++i)
    if (tolower((unsigned char)w[i]) != tolower((unsigned char)w[(i + 1) % n])) ++s;
  return s == 0 ? 1 : s;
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

struct HWWAndQ4Syl {
  array<array<int, 33>, 35 * 35> tail34{};
  using El36 = array<uint8_t, 37>;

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
      int j = stoi(key.substr(0, comma)), i = stoi(key.substr(comma + 1));
      assert(1 <= i && i <= j && j <= 34 && val.size() == 33);
      for (int c = 0; c < 33; c++) tail34[35 * i + j][c] = val[c] - '0';
      loaded++;
    }
    assert(loaded > 0);
  }

  El36 mul36(const El36& A, const El36& B) const {
    array<uint8_t, 35> exps{};
    for (int i = 1; i <= 34; ++i) exps[i] = A[i];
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
      for (int j = start; j <= 34; j++)
        for (int r = 0; r < suf[j]; r++) {
          self(self, j);
          for (int k : hww_ns::rel[j][i]) self(self, k);
        }
    };
    for (int i = 1; i <= 34; ++i)
      for (int r = 0; r < B[i]; ++r) ins(ins, i);
    int z35 = (A[35] + B[35]) % 5, z36 = (A[36] + B[36]) % 5;
    for (int t = 0; t < 35 * 35; t++) {
      if (!extras[t]) continue;
      z35 = (z35 + extras[t] * tail34[t][31]) % 5;
      z36 = (z36 + extras[t] * tail34[t][32]) % 5;
    }
    El36 out{};
    for (int i = 1; i <= 34; ++i) out[i] = exps[i];
    out[35] = uint8_t(z35);
    out[36] = uint8_t(z36);
    return out;
  }

  El36 pow36(const El36& A, int e) const {
    El36 cur{};
    e = ((e % 25) + 25) % 25;
    for (int r = 0; r < e; ++r) cur = mul36(cur, A);
    return cur;
  }
  El36 inv36(const El36& A) const { return pow36(A, 24); }
  El36 comm36(const El36& A, const El36& B) const {
    return mul36(inv36(A), mul36(inv36(B), mul36(A, B)));
  }

  El36 eval36(const string& s) const {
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
      for (int j = start; j <= 34; j++)
        for (int r = 0; r < suf[j]; r++) {
          self(self, j);
          for (int k : hww_ns::rel[j][i]) self(self, k);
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
    El36 out{};
    for (int i = 1; i <= 34; ++i) out[i] = exps[i];
    out[35] = uint8_t(z35);
    out[36] = uint8_t(z36);
    return out;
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
  Row pow_k(const Row& x, int k) const {
    Row r{};
    if (k < 0) {
      Row ix = inv(x);
      for (int t = 0; t < -k; ++t) r = mul(r, ix);
    } else {
      for (int t = 0; t < k; ++t) r = mul(r, x);
    }
    return r;
  }
  Row comm(const Row& x, const Row& y) const {
    return mul(inv(x), mul(inv(y), mul(x, y)));
  }
  Row eval(const string& w) const {
    Row ga = unit(1), gb = unit(2), gA = inv(ga), gB = inv(gb), cur{};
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

template <int M>
struct PolySub {
  using Vec = array<uint8_t, M + 1>;
  array<Vec, M + 1> basis{};
  array<bool, M + 1> has{};
  function<Vec(const Vec&, const Vec&)> mulF;
  function<Vec(const Vec&)> invF;

  PolySub(function<Vec(const Vec&, const Vec&)> m, function<Vec(const Vec&)> iv)
      : mulF(std::move(m)), invF(std::move(iv)) {
    has.fill(false);
  }

  Vec pw(const Vec& a, int e) const {
    Vec r{};
    if (e < 0) {
      Vec ia = invF(a);
      for (int k = 0; k < -e; ++k) r = mulF(r, ia);
    } else {
      for (int k = 0; k < e; ++k) r = mulF(r, a);
    }
    return r;
  }

  bool sift_add(Vec g) {
    while (true) {
      int p = -1;
      for (int i = 1; i <= M; ++i)
        if (g[i] != 0) {
          p = i;
          break;
        }
      if (p == -1) return false;
      if (!has[p]) {
        static const int inv5[5] = {0, 1, 3, 2, 4};
        Vec gk = pw(g, inv5[g[p]]);
        assert(gk[p] == 1);
        basis[p] = gk;
        has[p] = true;
        sift_add(pw(gk, 5));
        return true;
      }
      g = mulF(pw(basis[p], -int(g[p])), g);
    }
  }

  void close() {
    bool ch = true;
    while (ch) {
      ch = false;
      vector<int> idxs;
      for (int i = 1; i <= M; ++i)
        if (has[i]) idxs.push_back(i);
      for (int i : idxs) {
        if (sift_add(pw(basis[i], 5))) ch = true;
        for (int j : idxs) {
          Vec c = mulF(invF(basis[i]), mulF(invF(basis[j]), mulF(basis[i], basis[j])));
          if (sift_add(c)) ch = true;
        }
      }
    }
  }

  int dim() const {
    int d = 0;
    for (int i = 1; i <= M; ++i)
      if (has[i]) ++d;
    return d;
  }

  bool contains(Vec g) const {
    for (int i = 1; i <= M; ++i) {
      if (g[i] == 0) continue;
      if (!has[i]) return false;
      g = mulF(pw(basis[i], -int(g[i])), g);
    }
    return true;
  }
};

static hww_ns::V hww_mul_trunc(hww_ns::V a, const hww_ns::V& b, int mc) {
  for (int i = 1; i <= mc; ++i)
    for (int r = 0; r < b[i]; ++r) hww_ns::append(a, i);
  for (int j = mc + 1; j <= 34; ++j) a[j] = 0;
  return a;
}
static hww_ns::V hww_pow_trunc(const hww_ns::V& a, int e, int mc) {
  hww_ns::V res{};
  e = mod5(e);
  for (int r = 0; r < e; ++r) res = hww_mul_trunc(res, a, mc);
  return res;
}
static hww_ns::V hww_inv_trunc(const hww_ns::V& a, int mc) {
  return hww_pow_trunc(a, 4, mc);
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

int main(int argc, char** argv) {
  (void)argc;
  const char* argv0 = argv ? argv[0] : nullptr;
  HWWAndQ4Syl q4(argv0);
  Grid41Group g41(argv0);
  vector<string> basis = build_s123_level2_basis();
vector<HWWAndQ4Syl::El36> images;
for (auto &s:basis) images.push_back(q4.eval36(s));
for (int i=0; i<5; ++i)for(int j=0; j<i; ++j)for(int k=0;k<5;k++)for(int l=0;l<k;l++) {
 auto cm = q4.comm36(q4.comm36(images[i],images[j]),q4.comm36(images[k],images[l]));
 int lead=0;
 for(int u=1;u<=34;u++) if(cm[u]){lead=u; break;}
 if(lead){cout<<"Nontrivial [["<<i<<","<<j<<"],["<<k<<","<<l<<"]] in H_R, lead "<<lead<<" value "<<int(cm[lead])<<endl; return 0;}
}
cout<<"no simple witness for H_R"<<endl;
}
