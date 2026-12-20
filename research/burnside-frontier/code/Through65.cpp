// research/burnside-frontier/code/Through65.cpp
// gemini-6135, #190.
// 64-bit OpenMP classification of circularly irreducible positive R(2,5)-identity necklaces
// through length n = 65 (extending research/burnside-infinity/positive/Checks55/Through55.cpp).
//
// Modes (run from research/burnside-frontier):
//   default       : self-test n = 45, 50, 55 against exact regression counts (~18s single-thread, ~1s 48-thread)
//   --with-60     : also classify n = 60 (22,031,033 heads -> 188 necklaces -> 2 greedy survivors = Shlepkin S_1)
//   --full-65     : also classify n = 65 (140,195,998 heads -> 630 necklaces -> 562 greedy + 68 tie-BFS = 0 exceptions)
#ifdef NDEBUG
#error Run with assertions enabled (do not pass -DNDEBUG).
#endif
#include "../../burnside-infinity/positive/Checks/HWW.hpp"
#include <chrono>
#include <fstream>
#include <queue>
#ifdef _OPENMP
#include <omp.h>
#else
static inline int omp_get_max_threads() { return 1; }
static inline int omp_get_thread_num() { return 0; }
#endif

using Id = uint64_t;

static string letters(Id w) {
  string s;
  while (w > 1) {
    s += char('a' + (w & 1ULL));
    w >>= 1;
  }
  reverse(s.begin(), s.end());
  return s;
}

static V value_str(const string& s) {
  V v = {};
  for (char c : s) append(v, 1 + c - 'a');
  return v;
}

static Q negTable[2][4][3125];
static void setupNeg() {
  for (int g : {1, 2}) {
    for (int b = 0; b < 4; b++) {
      int a = blocks[b][0], z = blocks[b][1], maxKey = 1;
      for (int i = a; i <= z; i++) maxKey *= 5;
      for (int k = 0; k < maxKey; k++) {
        Q t{};
        int j = k;
        for (int i = z; i >= a; i--) { t.d[i] = j % 5; j /= 5; }
        for (int m = 0; m < 4; m++) t = step(t, g);
        if (b) t.d[g] = (t.d[g] + 1) % 5;
        negTable[g - 1][b][k] = t;
      }
    }
  }
}

static inline Q back_step(Q v, int g) {
  const auto& t = negTable[g - 1];
  const Q& a = t[0][pack(v, 2, 5)];
  const Q& b = t[1][pack(v, 6, 10)];
  const Q& c = t[2][pack(v, 11, 14)];
  const Q& d = t[3][pack(v, 15, 18)];
  v.d[1] = (v.d[1] + a.d[1]) % 5;
  for (int k = 2; k <= 5; k++) v.d[k] = a.d[k];
  for (int k = 6; k <= 18; k++) v.d[k] = (a.d[k] + b.d[k] + c.d[k] + d.d[k]) % 5;
  return v;
}

static map<int, int> ids;
static vector<array<int, 3>> witness;
static map<array<int, 3>, vector<pair<int, int>>> eqs;
static int dep(int n) { return 31 - __builtin_clz(n); }
static int prefix_bits(int t, int i) { return t >> (dep(t) - i); }
static int suffix_bits(int t, int i) { return (1 << i) + (t & ((1 << i) - 1)); }
static vector<array<int, 2>> transforms[2];

static void load_witness(const string& pos_dir) {
  ifstream f(pos_dir + "/Checks55/witness.txt");
  assert(f.is_open());
  int k, t, c;
  set<int> indices;
  while (f >> k >> t >> c) {
    if (!ids.count(k)) ids[k] = int(ids.size());
    assert(t > 1 && t < 8192 && c >= 1 && c <= 4);
    witness.push_back({ids[k], t, c});
    for (int start = 0; start < dep(t); start++) {
      for (int stop = start + 1; stop <= dep(t); stop++) {
        int u = prefix_bits(t, start), v = suffix_bits(t, dep(t) - stop);
        int m = suffix_bits(prefix_bits(t, stop), stop - start);
        eqs[{ids[k], u, v}].emplace_back(m, c);
        for (int j = m; j > 1; j /= 2) indices.insert(j);
      }
    }
    for (int j = t; j > 1; j /= 2) indices.insert(j);
  }
  assert(ids.size() == 6 && witness.size() == 965);
  for (auto j = indices.rbegin(); j != indices.rend(); ++j)
    transforms[*j % 2].push_back({*j, *j / 2});
}

static string witness_label(const string& w) {
  array<uint32_t, 8192> x{};
  x[1] = 1;
  for (char c : w)
    for (auto [i, j] : transforms[c - 'a'])
      x[i] = (x[i] + x[j]) % 5;
  array<int, 6> r{};
  for (auto [k, t, c] : witness) r[k] += x[t] * c;
  string s;
  for (int a : r) s += char('0' + (a % 5));
  return s;
}

struct Node { int n[2] = {-1, -1}; bool dead = false; int fail = 0; };
struct Auto {
  vector<Node> g = {Node{}};
  void add(const string& s) {
    int i = 0;
    for (char c : s) {
      int a = c - 'a';
      if (g[i].n[a] < 0) {
        g[i].n[a] = int(g.size());
        g.emplace_back();
      }
      i = g[i].n[a];
    }
    g[i].dead = true;
  }
  void finish() {
    queue<int> q;
    q.push(0);
    while (!q.empty()) {
      int i = q.front();
      q.pop();
      if (g[g[i].fail].dead) g[i].dead = true;
      for (int a : {0, 1}) {
        int z = i ? g[g[i].fail].n[a] : 0;
        int t = g[i].n[a];
        if (t < 0) g[i].n[a] = z;
        else { g[t].fail = z; q.push(t); }
      }
    }
  }
  int run(const string& s) const {
    int i = 0;
    for (char c : s) {
      i = g[i].n[c - 'a'];
      if (g[i].dead) return -1;
    }
    return i;
  }
};

static Auto prefixA, suffixA;

static bool zero_ideal(const string& w, const string& v) {
  array<uint32_t, 8192> x{}, y{};
  x[1] = y[1] = 1;
  for (char c : w) for (auto [i, j] : transforms[c - 'a']) x[i] += x[j];
  for (char c : v) for (auto [i, j] : transforms[c - 'a']) y[i] += y[j];
  for (auto& [key, terms] : eqs) {
    int64_t s = 0;
    for (auto [i, c] : terms) s += c * (int64_t(x[i]) - int64_t(y[i]));
    if (s % 5) return false;
  }
  return true;
}

static void setup_auto(const string& pos_dir) {
  ifstream f(pos_dir + "/Checks/cut.txt"), skip(pos_dir + "/Checks55/omitted.txt");
  assert(f.is_open() && skip.is_open());
  string w, v;
  int checked = 0;
  set<string> omitted;
  while (skip >> w) omitted.insert(w);
  assert(omitted.size() == 216);
  while (f >> w >> v) {
    if (omitted.count(w)) continue;
    if (v == "epsilon") v = "";
    assert(w.size() <= 27 && v.size() < w.size());
    assert(w.find_first_not_of("ab") == string::npos && v.find_first_not_of("ab") == string::npos);
    assert(zero_ideal(w, v) && value_str(w) == value_str(v));
    ++checked;
    prefixA.add(w);
    reverse(w.begin(), w.end());
    suffixA.add(w);
  }
  assert(checked == 5548);
  prefixA.finish();
  suffixA.finish();
}

static inline char swap_case(char c) {
  return islower(static_cast<unsigned char>(c)) ? char(toupper(static_cast<unsigned char>(c)))
                                                 : char(tolower(static_cast<unsigned char>(c)));
}
static string inv_signed(const string& s) {
  string out(s.size(), ' ');
  for (size_t i = 0; i < s.size(); i++) out[i] = swap_case(s[s.size() - 1 - i]);
  return out;
}
static string simplify_c5c5(const string& s) {
  string t;
  t.reserve(s.size());
  for (char c : s) {
    char sc = swap_case(c);
    if (!t.empty() && t.back() == sc) t.pop_back();
    else if (t.size() >= 2 && t[t.size() - 1] == c && t[t.size() - 2] == c) {
      t[t.size() - 1] = sc;
      t[t.size() - 2] = sc;
    } else t.push_back(c);
  }
  size_t L = 0, R = t.size();
  while (R - L > 1 && tolower(static_cast<unsigned char>(t[L])) == tolower(static_cast<unsigned char>(t[R - 1]))) {
    if (t[L] != t[R - 1]) { L++; R--; }
    else {
      size_t n = 1;
      while (L + n < R && t[L + n] == t[L]) n++;
      if (L + n == R) break;
      return simplify_c5c5(t.substr(L + n, R - (L + n)) + t.substr(L, n));
    }
  }
  return t.substr(L, R - L);
}
static string greedy_c5c5(string s) {
  while (!s.empty()) {
    string best;
    bool found = false;
    const int n = int(s.size());
    for (int i = 0; i < n; i++) {
      string t = s.substr(i) + s.substr(0, i);
      int maxK = (n * 2) / 5 + 1;
      for (int k = 2; k <= maxK; k++) {
        int l = (5 * k + 1) / 2;
        if (l > n) continue;
        string root = t.substr(0, k);
        string p = root + root + root + root + root;
        if (t.compare(0, l, p, 0, l) != 0) continue;
        int lim = min(int(p.size()), n);
        while (l < lim && t[l] == p[l]) l++;
        string u = simplify_c5c5(inv_signed(p.substr(l)) + t.substr(l));
        if (int(u.size()) < n && (!found || u.size() < best.size())) {
          best = std::move(u);
          found = true;
        }
      }
    }
    if (!found) break;
    s = std::move(best);
  }
  return s;
}

struct LeftTask { int i; Id u; Q t; int k; int period; };
struct RightTask { int i; Id u; Q t; int k; };

static void search_len(int len) {
  auto t0 = chrono::steady_clock::now();
  const int a = (len + 1) / 2;
  const int b = len - a;
  assert(a <= 60 && b <= 60);

  const int splitL = min(a, 10);
  vector<LeftTask> ltasks;
  auto genL = [&](auto&& self, int i, Id u, Q t, int k, int period) -> void {
    if (i == splitL) { ltasks.push_back({i, u, t, k, period}); return; }
    int minimum = i ? 1 + int((u >> (period - 1)) & 1ULL) : 1;
    for (int g = minimum; g <= 2; g++) {
      int j = prefixA.g[k].n[g - 1];
      if (prefixA.g[j].dead) continue;
      self(self, i + 1, 2 * u + (g - 1), step(t, g), j, g > minimum ? i + 1 : period);
    }
  };
  genL(genL, 0, 1ULL, Q{}, 0, 1);

  int nthreads = omp_get_max_threads();
  vector<vector<pair<U, Id>>> thread_tabs(nthreads);
#ifdef _OPENMP
  #pragma omp parallel
#endif
  {
    int tid = omp_get_thread_num();
    auto& my_tab = thread_tabs[tid];
    auto dfsL = [&](auto&& self, int i, Id u, Q t, int k, int period) -> void {
      if (i == a) { my_tab.emplace_back(signature(t), u); return; }
      int minimum = i ? 1 + int((u >> (period - 1)) & 1ULL) : 1;
      for (int g = minimum; g <= 2; g++) {
        int j = prefixA.g[k].n[g - 1];
        if (prefixA.g[j].dead) continue;
        self(self, i + 1, 2 * u + (g - 1), step(t, g), j, g > minimum ? i + 1 : period);
      }
    };
#ifdef _OPENMP
    #pragma omp for schedule(dynamic, 1)
#endif
    for (size_t idx = 0; idx < ltasks.size(); idx++) {
      const auto& tk = ltasks[idx];
      dfsL(dfsL, tk.i, tk.u, tk.t, tk.k, tk.period);
    }
  }

  size_t total_heads = 0;
  for (const auto& v : thread_tabs) total_heads += v.size();
  vector<pair<U, Id>> tab;
  tab.reserve(total_heads);
  for (auto& v : thread_tabs) {
    tab.insert(tab.end(), v.begin(), v.end());
    vector<pair<U, Id>>().swap(v);
  }
  sort(tab.begin(), tab.end());

  constexpr unsigned BITS = 24;
  constexpr unsigned SHIFT = 64 - BITS;
  vector<uint64_t> start((1u << BITS) + 1);
  size_t ix = 0;
  for (size_t i = 0; i < start.size(); i++) {
    while (ix < tab.size() && (tab[ix].first >> SHIFT) < i) ++ix;
    start[i] = ix;
  }
  assert(ix == tab.size());

  const int splitR = min(b, 11);
  vector<RightTask> rtasks;
  auto genR = [&](auto&& self, int i, Id u, Q t, int k) -> void {
    if (i == splitR) { rtasks.push_back({i, u, t, k}); return; }
    for (int g : {1, 2}) {
      int j = suffixA.g[k].n[g - 1];
      if (suffixA.g[j].dead) continue;
      self(self, i + 1, 2 * u + (g - 1), back_step(t, g), j);
    }
  };
  genR(genR, 0, 1ULL, Q{}, 0);

  uint64_t total_hits = 0, total_cyclic = 0;
  vector<vector<string>> thread_good(nthreads);

#ifdef _OPENMP
  #pragma omp parallel reduction(+:total_hits, total_cyclic)
#endif
  {
    int tid = omp_get_thread_num();
    auto& my_good = thread_good[tid];
    auto dfsR = [&](auto&& self, int i, Id u, Q t, int k) -> void {
      if (i == b) {
        U key = signature(t);
        size_t pos = start[key >> SHIFT];
        const size_t end_pos = start[(key >> SHIFT) + 1];
        while (pos < end_pos && tab[pos].first < key) ++pos;
        for (; pos < end_pos && tab[pos].first == key; ++pos) {
          total_hits++;
          string s = letters(tab[pos].second), v = letters(u);
          reverse(v.begin(), v.end());
          s += v;
          if (prefixA.run(s) < 0) continue;
          if (len >= 27) {
            if (prefixA.run(s + s) < 0) continue;
          } else {
            bool bad = false;
            for (int j = 1; j < len; j++)
              if (prefixA.run(s.substr(j) + s.substr(0, j)) < 0) { bad = true; break; }
            if (bad) continue;
          }
          bool low = true;
          for (int j = 1; j < len; j++) {
            if (s.substr(j) + s.substr(0, j) < s) { low = false; break; }
          }
          if (!low) continue;
          total_cyclic++;
          if (value_str(s) == V{}) my_good.push_back(std::move(s));
        }
        return;
      }
      for (int g : {1, 2}) {
        int j = suffixA.g[k].n[g - 1];
        if (suffixA.g[j].dead) continue;
        self(self, i + 1, 2 * u + (g - 1), back_step(t, g), j);
      }
    };
#ifdef _OPENMP
    #pragma omp for schedule(dynamic, 1)
#endif
    for (size_t idx = 0; idx < rtasks.size(); idx++) {
      const auto& tk = rtasks[idx];
      dfsR(dfsR, tk.i, tk.u, tk.t, tk.k);
    }
  }

  vector<string> good;
  for (auto& v : thread_good) good.insert(good.end(), v.begin(), v.end());
  sort(good.begin(), good.end());

  if (len == 45) assert(tab.size() == 308134 && total_hits == 86439 && total_cyclic == 184 && good.size() == 26);
  if (len == 50) assert(tab.size() == 1034879 && total_hits == 406062 && total_cyclic == 1059 && good.size() == 64);
  if (len == 55) assert(tab.size() == 6454161 && total_hits == 1924869 && total_cyclic == 5776 && good.size() == 132);
  if (len == 60) assert(tab.size() == 22031033 && total_hits == 9529578 && total_cyclic == 56527 && good.size() == 188);
  if (len == 65) assert(tab.size() == 140195998 && total_hits == 49977237 && total_cyclic == 558458 && good.size() == 630);

  int exceptional = 0, greedy_surv = 0;
  vector<string> good_witness(good.size());
  vector<string> good_kind(good.size());
  for (size_t i = 0; i < good.size(); i++) {
    good_witness[i] = witness_label(good[i]);
    if (good_witness[i] != "000000") ++exceptional;
    bool surv = !greedy_c5c5(simplify_c5c5(good[i])).empty();
    if (surv) ++greedy_surv;
    good_kind[i] = surv ? "tie_bfs" : "greedy";
  }
  if (len == 45) assert(exceptional == 24 && greedy_surv == 0);
  if (len == 50) assert(exceptional == 60 && greedy_surv == 0);
  if (len == 55) assert(exceptional == 112 && greedy_surv == 0);
  if (len == 60) assert(exceptional == 152 && greedy_surv == 2);
  if (len == 65) assert(exceptional == 576 && greedy_surv == 68);

  if (len == 65) {
    ifstream tsv("data/pos65_certificates.tsv");
    assert(tsv.is_open());
    string line;
    size_t row_idx = 0;
    while (getline(tsv, line)) {
      if (line.empty()) continue;
      assert(row_idx < good.size());
      size_t t1 = line.find('\t');
      assert(t1 != string::npos);
      size_t t2 = line.find('\t', t1 + 1);
      assert(t2 != string::npos);
      size_t t3 = line.find('\t', t2 + 1);
      assert(t3 != string::npos);
      string tw = line.substr(0, t1);
      string tlbl = line.substr(t1 + 1, t2 - (t1 + 1));
      string tkind = line.substr(t2 + 1, t3 - (t2 + 1));
      assert(tw == good[row_idx]);
      assert(tlbl == good_witness[row_idx]);
      assert(tkind == good_kind[row_idx]);
      ++row_idx;
    }
    assert(row_idx == good.size());
  }

  double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "=== VERIFIED n=" << len << " ==="
       << " heads=" << tab.size()
       << " hits=" << total_hits
       << " cyclic=" << total_cyclic
       << " good=" << good.size()
       << " witness_nz=" << exceptional
       << " greedy_survivors=" << greedy_surv
       << (len == 65 ? " [TSV 630/630 words+tags matched]" : "")
       << " (" << dt << "s)" << endl;
}

static void verify_z70_completion() {
  const string L1981 = "ababbabaababbabaababbababaabbabaabba";
  const string R1981 = "babaababbabaababbaabbabaabbabaabbaab";
  const string T1981 = "baabbabaabbabaabbaababbabaababbaba";
  const string U6 = "babaab";
  const string U8 = "baababba";
  assert(L1981.size() == 36 && R1981.size() == 36 && T1981.size() == 34);
  const string LT = L1981 + T1981;
  const string Z70 = R1981 + T1981;
  assert(LT.size() == 70 && Z70.size() == 70);
  const string rot22 = LT.substr(22) + LT.substr(0, 22);
  assert(rot22 == (U6 + U6 + U6 + U6 + U6) + (U8 + U8 + U8 + U8 + U8));
  assert(value_str(L1981) == value_str(R1981));
  assert(value_str(LT) == V{});
  assert(value_str(Z70) == V{});
  cout << "=== VERIFIED Z_70 (Shlepkin #1981 completion, len=70, 34-coord HWW=0, witness="
       << witness_label(Z70) << ") ===" << endl;
}

int main(int argc, char** argv) {
  string pos_dir = "../burnside-infinity/positive";
  bool run60 = false, run65 = false;
  for (int i = 1; i < argc; i++) {
    string arg = argv[i];
    if (arg == "--with-60") run60 = true;
    else if (arg == "--full-65") { run60 = true; run65 = true; }
    else if (arg == "--pos-dir" && i + 1 < argc) pos_dir = argv[++i];
  }
  readTable();
  setup();
  setupNeg();
  load_witness(pos_dir);
  setup_auto(pos_dir);
  verify_z70_completion();

  search_len(45);
  search_len(50);
  search_len(55);
  if (run60) search_len(60);
  if (run65) search_len(65);
  cout << "ALL THROUGH65 CHECKS PASSED." << endl;
  return 0;
}
