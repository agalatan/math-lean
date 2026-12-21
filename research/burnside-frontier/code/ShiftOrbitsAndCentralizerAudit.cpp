// gemini-6135, #332 (Refs #48, #255, #294, #302, #314)
// Self-contained deterministic C++17 verifier for `TwoCentralizationsAndShiftOrbits.lean` & Note 7:
//   1. Exact `PairedCover`-style right-coset enumerations (with full post-closure verification of
//      subgroup generator loops, all 10 bijective generator edges on every surviving coset, and
//      every cyclic relator at every surviving coset) using the 277 cyclically freely reduced
//      length-<=3 fifth-power step norms (`a..e` / `A..E`):
//        * `refl_k-2` (47 norms): 10 loops, 57 relators -> 4,789 names, 1 survivor (`ShiftOrbits.md`);
//        * `refl_k-2` (277 norms): 10 loops, 287 relators -> 412 names, 1 survivor;
//        * `refl_k+1` (277 norms, NEW): 10 loops, 287 relators -> 2,114,415 names, 1 survivor
//          (eliminates matrix `(4, 1, 0, 1)` and order-6 stabilizer `P8` via
//          `BurnsideFrontier.finiteness_of_commute_forwardA_mp2`);
//        * `CentAll6_Q8` (277 norms, NEW): 7 raw seeds in `<A, g, h_2>` (`(4, 2, 0, 1) in Q8`,
//          net `(g, h_2)`-exponent `0 mod 5`) conjugated by `g^i` and `h_2^i` (`-2 <= i <= 2`),
//          deduplicated to 55 `C_R(A)` loops, plus 30 translated `[A, g]`, `[A, h_2]`, and `Q8`
//          forward relators -> 1,337,506 names, 1 survivor (`[R : C_R(A)] = 1`, eliminating `Q8`
//          via `BurnsideFrontier.finiteness_of_commute_forwardA_mp2`);
//        * `H_P6_C(MN)` (277 norms, NEW): 3 row-centralizer loops (`[1, 6, 6]`) in basis
//          `(m, n) = ("b", "AB")` (`m^{-1} n^{-1} -> "a"`) + 30 translated `P6` forward relators
//          -> 868,124 names, 5 survivors (`[G : C_G(m^{-1} n^{-1})] <= 25`, eliminating `P6` via
//          `BurnsideFrontier.finiteness_of_mn_inv_centralizer_finiteIndex`).
//   2. Complete classification of `H <= GL_2(F_5)` (`|H| = 240`), the 11 surviving order-6
//      `H`-stabilizers (`5 P + 6 Q`, down from `7 P + 7 Q = 14`), all 16 valid `(d, e)`
//      assignments on `PQ-80` (exact BFS group orders `4 x 480`, `4 x 7,680`, `8 x 15,360` with
//      `G / N_z` of order `240`, surviving valid vertices per assignment, and distinct short
//      automorphism profiles), exact universal class-<=4 exponent-5 quotient orders inside
//      `1 + I subset F_5<X,Y>/I^5` (`5^7` for single `I = 1`, `5^5 = 3,125` of class 3 on 10
//      remaining stabilizers, `5^6 = 15,625` of class 4 on `Q5`), and exact enumeration of all
//      four size-`96` multisets with an orbit `> 24` (`AAU = 0, ABU = 0, BBU = 0, UU = 384` with
//      `352` violating and `32` preserving `z`-pairs), exhibiting an explicit valid `(d, e)`
//      assignment on `UU` violating `W_k(i) in {i, z(i)}`.
//   3. Finite exponent-5 algebraic spot checks for `(alpha - 1)^2 (beta - 1)^2 = 0` on `F_5^5`
//      (`exponent_five_mixed_norm_sq_mul_sq`) and involution fixed-point projection
//      `theta(g (g^{-1} theta(g))^3) = g (g^{-1} theta(g))^3` on `UT_5(F_5)` (`|UT_5(F_5)| = 5^{10}`,
//      class 4, exponent 5; `exponent_five_involution_fix_proj`).
//
/*
 * Compile & run from repository root (clean under Clang and GCC `-Wall -Wextra -Werror`):
 *   c++ -O3 -std=c++17 -Wall -Wextra -Werror \
 *     research/burnside-frontier/code/ShiftOrbitsAndCentralizerAudit.cpp \
 *     -o /tmp/shift_orbits_audit && /tmp/shift_orbits_audit
 */

#ifdef NDEBUG
#undef NDEBUG
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cctype>
#include <cstdint>
#include <cstring>
#include <deque>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using namespace std;

namespace {

// ===========================================================================
// Basic word operations on `aAbBcCdDeE` (5-row) and `mMnN` (2-mark)
// ===========================================================================

static const string kAlpha5 = "aAbBcCdDeE";

static char swap_case_ch(char c) {
  return islower(static_cast<unsigned char>(c))
             ? static_cast<char>(toupper(static_cast<unsigned char>(c)))
             : static_cast<char>(tolower(static_cast<unsigned char>(c)));
}

static string inv_str(const string& w) {
  string out;
  out.reserve(w.size());
  for (auto it = w.rbegin(); it != w.rend(); ++it) out.push_back(swap_case_ch(*it));
  return out;
}

// Exponent-5 shortening reduction (`xx^{-1} -> ""`, `xxx -> x^{-2}`), matching `quarterRows.red`.
static string red_exp5(const string& word) {
  string s;
  s.reserve(word.size());
  for (char x : word) {
    if (!s.empty() && s.back() == swap_case_ch(x)) {
      s.pop_back();
    } else if (s.size() >= 2 && s[s.size() - 1] == x && s[s.size() - 2] == x) {
      s.pop_back();
      s.pop_back();
      char xi = swap_case_ch(x);
      s.push_back(xi);
      s.push_back(xi);
    } else {
      s.push_back(x);
    }
  }
  return s;
}

static string power_exp5(const string& word, int k) {
  string base = (k >= 0) ? word : inv_str(word);
  int ak = (k >= 0) ? k : -k;
  string acc;
  acc.reserve(base.size() * static_cast<size_t>(ak));
  for (int i = 0; i < ak; ++i) acc += base;
  return red_exp5(acc);
}

static string shift_five(const string& w, int j) {
  int sh = ((j % 5) + 5) % 5;
  string out;
  out.reserve(w.size());
  for (char c : w) {
    bool low = islower(static_cast<unsigned char>(c));
    int idx = (tolower(static_cast<unsigned char>(c)) - 'a' + sh) % 5;
    out.push_back(static_cast<char>((low ? 'a' : 'A') + idx));
  }
  return out;
}

// Collect an `{a, A, b, B}` word with zero net `b`-exponent into `{a..e, A..E}`.
static string collect_ab(const string& word) {
  int h = 0;
  string s;
  s.reserve(word.size());
  for (char c : word) {
    if (c == 'b') {
      h -= 1;
    } else if (c == 'B') {
      h += 1;
    } else {
      assert(c == 'a' || c == 'A');
      s += shift_five(string(1, c), h);
    }
  }
  assert(((h % 5) + 5) % 5 == 0);
  return red_exp5(s);
}

static string cyclic_exp5(string w) {
  w = red_exp5(w);
  while (!w.empty()) {
    if (w.size() >= 2 && w.front() == swap_case_ch(w.back())) {
      w = w.substr(1, w.size() - 2);
    } else if (w.size() >= 3 && w[0] == w.back() && w[1] == w.back()) {
      w = red_exp5(string(1, w.back()) + w.substr(0, w.size() - 1));
    } else if (w.size() >= 3 && w[w.size() - 1] == w.front() && w[w.size() - 2] == w.front()) {
      w = red_exp5(w.substr(1) + string(1, w.front()));
    } else {
      break;
    }
  }
  return w;
}

static string canonical_cyc(const string& w) {
  assert(!w.empty());
  string best;
  for (const string& u : {w, inv_str(w)}) {
    for (size_t i = 0; i < u.size(); ++i) {
      string rot = u.substr(i) + u.substr(0, i);
      if (best.empty() || rot < best) best = rot;
    }
  }
  return best;
}

static string comm_exp5(const string& x, const string& y) {
  return red_exp5(inv_str(x) + inv_str(y) + x + y);
}

static string conj_exp5(const string& x, const string& y) {
  return red_exp5(inv_str(y) + x + y);
}

static string forward_exp5(const string& m, const string& n) {
  string p = conj_exp5(m, n);
  string A = comm_exp5(m, p + p);
  string ni = inv_str(n);
  string g = red_exp5(ni + ni + m);
  return comm_exp5(A, g);
}

static set<string> translates_five(const vector<string>& words) {
  set<string> out;
  for (const string& w : words) {
    if (w.empty()) continue;
    for (int i = 0; i < 5; ++i) out.insert(canonical_cyc(shift_five(w, i)));
  }
  return out;
}

using Word = vector<int>;

static Word str_to_word(const string& s) {
  Word w;
  w.reserve(s.size());
  for (char c : s) {
    auto pos = kAlpha5.find(c);
    assert(pos != string::npos);
    w.push_back(static_cast<int>(pos));
  }
  return w;
}

// 47 length-<=2 shortened fifth-power step norms of `ShiftOrbits.py`.
static vector<string> build_shared47() {
  vector<string> w47;
  const string tails = "aAbBcCdDeE";
  for (char first : {'a', 'A'}) {
    vector<string> cands = {string(1, first)};
    for (char last : tails) {
      if (last != swap_case_ch(first)) cands.push_back(string(1, first) + string(1, last));
    }
    for (const string& base : cands) {
      for (int d = 0; d < 5; ++d) {
        string seq;
        for (int i = 0; i < 5; ++i) seq += shift_five(base, d * i);
        string cyc = cyclic_exp5(seq);
        if (!cyc.empty()) w47.push_back(cyc);
      }
    }
  }
  set<string> s = translates_five(w47);
  for (char c : {'a', 'b', 'c', 'd', 'e'}) s.insert(string(5, c));
  assert(s.size() == 47);
  vector<string> out(s.begin(), s.end());
  sort(out.begin(), out.end(), [](const string& a, const string& b) {
    return a.size() != b.size() ? a.size() < b.size() : a < b;
  });
  return out;
}

// 277 cyclically freely reduced length-<=3 fifth-power step norms (`PairedCover.cpp`, no `x^5`).
static vector<string> build_unshortened_norms_277() {
  auto inv_i = [](const Word& w) {
    Word r(w.rbegin(), w.rend());
    for (int& x : r) x ^= 1;
    return r;
  };
  auto red_free = [](const Word& v, bool cyc) {
    Word w;
    w.reserve(v.size());
    for (int a : v) {
      if (!w.empty() && w.back() == (a ^ 1))
        w.pop_back();
      else
        w.push_back(a);
    }
    if (cyc) {
      size_t lo = 0, hi = w.size();
      while (hi - lo >= 2 && w[lo] == (w[hi - 1] ^ 1)) {
        ++lo;
        --hi;
      }
      return Word(w.begin() + static_cast<ptrdiff_t>(lo), w.begin() + static_cast<ptrdiff_t>(hi));
    }
    return w;
  };
  auto shift_i = [](const Word& w, int i) {
    int sh = ((i % 5) + 5) % 5;
    Word r;
    r.reserve(w.size());
    for (int l : w) r.push_back((l + 2 * sh) % 10);
    return r;
  };
  auto show = [](const Word& w) {
    string s;
    s.reserve(w.size());
    for (int x : w) s.push_back(kAlpha5[static_cast<size_t>(x)]);
    return s;
  };

  set<string> seen;
  vector<string> words;
  auto add = [&](const Word& v) {
    Word w = red_free(v, true);
    if (w.empty()) return;
    string best;
    for (const Word& z : {w, inv_i(w)}) {
      string s = show(z);
      for (size_t j = 0; j < s.size(); ++j) {
        string rot = s.substr(j) + s.substr(0, j);
        if (best.empty() || rot < best) best = rot;
      }
    }
    if (seen.insert(best).second) words.push_back(show(w));
  };

  function<void(Word)> build = [&](Word w) {
    if (!w.empty()) {
      for (int d = 0; d < 5; ++d) {
        for (int start = 0; start < 5; ++start) {
          Word seq;
          seq.reserve(w.size() * 5);
          for (int j = 0; j < 5; ++j) {
            Word sj = shift_i(w, start + d * j);
            seq.insert(seq.end(), sj.begin(), sj.end());
          }
          add(seq);
        }
      }
    }
    if (w.size() < 3) {
      int lim = w.empty() ? 2 : 10;
      for (int l = 0; l < lim; ++l) {
        if (w.empty() || w.back() != (l ^ 1)) {
          Word nxt = w;
          nxt.push_back(l);
          build(std::move(nxt));
        }
      }
    }
  };

  build({});
  assert(words.size() == 277);
  return words;
}

// ===========================================================================
// `PairedCover.cpp` Trie + Relators + Right-Coset Deduction & Table Verifier
// ===========================================================================

static Word inverse_word(Word w) {
  reverse(w.begin(), w.end());
  for (int& a : w) a ^= 1;
  return w;
}

struct Trie {
  struct T {
    vector<pair<int, int>> child;
    vector<Word> scans;
  };
  vector<T> t{1};

  void add(const Word& w) {
    int v = 0;
    int half = static_cast<int>(w.size() / 2);
    for (int i = 0; i < half; ++i) {
      int pos = -1;
      for (auto [x, j] : t[static_cast<size_t>(v)].child)
        if (x == w[static_cast<size_t>(i)]) pos = j;
      if (pos == -1) {
        pos = static_cast<int>(t.size());
        t[static_cast<size_t>(v)].child.emplace_back(w[static_cast<size_t>(i)], pos);
        t.push_back(T{});
      }
      v = pos;
    }
    t[static_cast<size_t>(v)].scans.emplace_back(w.begin() + half, w.end());
  }
};

struct Relators {
  Trie trie[10];
  vector<Word> rels;

  void add(const Word& w) {
    int n = static_cast<int>(w.size());
    assert(n >= 2);
    rels.push_back(w);
    for (Word v : {w, inverse_word(w)}) {
      for (int i = 0; i < n; ++i) {
        trie[v[0]].add(Word(v.begin() + 1, v.end()));
        rotate(v.begin(), v.begin() + 1, v.end());
      }
    }
  }
};

struct Scan {
  static constexpr int kLetters = 10;
  struct Node {
    int parent;
    int e[kLetters];
  };
  struct Edge {
    int a, x, b;
  };
  vector<Node> nodes;
  vector<Edge> pending;
  vector<pair<int, int>> merges;

  int find(int a) {
    while (a != nodes[static_cast<size_t>(a)].parent) {
      int p = nodes[static_cast<size_t>(a)].parent;
      a = nodes[static_cast<size_t>(a)].parent = nodes[static_cast<size_t>(p)].parent;
    }
    return a;
  }

  int step(int a, int x) { return find(nodes[static_cast<size_t>(find(a))].e[x]); }

  void connect(int a, int x, int b) {
    int f = step(a, x), r = step(b, x ^ 1);
    if (f) {
      if (f != b) merges.emplace_back(f, b);
      return;
    }
    if (r) {
      if (r != a) merges.emplace_back(r, a);
      return;
    }
    nodes[static_cast<size_t>(a)].e[x] = b;
    nodes[static_cast<size_t>(b)].e[x ^ 1] = a;
    pending.push_back({a, x, b});
  }

  void set_edge(int a, int x, int b) {
    int f = step(a, x);
    if (f) {
      if (f != b) merges.emplace_back(f, b);
      return;
    }
    nodes[static_cast<size_t>(a)].e[x] = b;
    pending.push_back({a, x, b});
  }

  void identify() {
    while (!merges.empty()) {
      auto [i, j] = merges.back();
      merges.pop_back();
      int a = find(i), b = find(j);
      if (a == b) continue;
      if (a > b) swap(a, b);
      nodes[static_cast<size_t>(b)].parent = a;
      for (int x = 0; x < kLetters; ++x) {
        int t = find(nodes[static_cast<size_t>(b)].e[x]);
        if (t) {
          set_edge(a, x, t);
          set_edge(t, x ^ 1, a);
        }
      }
    }
  }

  void scan(int a, int b, const Word& w) {
    int i = 0, j = static_cast<int>(w.size()) - 1, z = 0;
    while (i <= j && (z = step(b, w[static_cast<size_t>(i)]))) {
      b = z;
      ++i;
    }
    if (i > j) {
      if (a != b) merges.emplace_back(a, b);
      return;
    }
    while (i < j && (z = step(a, w[static_cast<size_t>(j)] ^ 1))) {
      a = z;
      --j;
    }
    if (i == j) connect(b, w[static_cast<size_t>(i)], a);
  }

  void visit(const Trie& t, int pos, int a, int b) {
    const auto& u = t.t[static_cast<size_t>(pos)];
    for (auto [x, id] : u.child) {
      int nxt = step(b, x);
      if (nxt) visit(t, id, a, nxt);
    }
    for (const auto& w : u.scans) {
      scan(find(a), find(b), w);
      if (!merges.empty()) identify();
    }
  }

  void propagate(const Relators& r) {
    while (!pending.empty()) {
      Edge e = pending.back();
      pending.pop_back();
      if (find(e.a) != e.a || find(e.b) != e.b) continue;
      visit(r.trie[e.x], 0, e.a, e.b);
      visit(r.trie[e.x ^ 1], 0, e.b, e.a);
    }
  }

  // Returns `survivors` (`> 0`) on certified closure, or `-1` if `limit` is reached.
  int run(const Relators& r, int limit, const vector<Word>& sub) {
    nodes.clear();
    nodes.reserve(static_cast<size_t>(limit) + 2);
    nodes.push_back({0, {}});
    nodes.push_back({1, {}});
    pending.clear();
    merges.clear();
    for (const auto& w : sub) {
      int a = 1;
      for (int x : w) {
        if (!step(a, x)) {
          int n = static_cast<int>(nodes.size());
          nodes.push_back({n, {}});
          connect(a, x, n);
        }
        a = step(a, x);
      }
      if (a != 1) {
        merges.emplace_back(a, 1);
        identify();
      }
      propagate(r);
    }
    for (int i = 1; i < static_cast<int>(nodes.size()); ++i) {
      if (i == find(i)) {
        for (int ii = 0; ii < kLetters; ++ii) {
          int x = (ii % 5) * 2 + (ii / 5);
          if (step(i, x)) continue;
          int n = static_cast<int>(nodes.size());
          if (n > limit) return -1;
          nodes.push_back({n, {}});
          connect(find(i), x, n);
          propagate(r);
        }
      }
    }
    // Complete independent post-closure audit of the surviving coset table:
    for (const auto& w : sub) {
      int v = 1;
      for (int x : w) v = step(v, x);
      assert(v == 1);
    }
    int count = 0;
    for (int i = 1; i < static_cast<int>(nodes.size()); ++i) {
      if (i == find(i)) {
        ++count;
        for (int x = 0; x < kLetters; ++x) {
          int nxt = step(i, x);
          assert(nxt > 0);
          assert(step(nxt, x ^ 1) == i);
        }
        for (const Word& w : r.rels) {
          int a = i;
          for (int x : w) a = step(a, x);
          assert(a == i);
        }
      }
    }
    return count;
  }
};

// ===========================================================================
// Matrix group `H <= GL_2(F_5)` (`|H| = 240`) and `Aut_B(m, n)` lifts
// ===========================================================================

using Mat2 = array<int, 4>;

static Mat2 mat_mul(const Mat2& m, const Mat2& n) {
  return {(m[0] * n[0] + m[1] * n[2]) % 5, (m[0] * n[1] + m[1] * n[3]) % 5,
          (m[2] * n[0] + m[3] * n[2]) % 5, (m[2] * n[1] + m[3] * n[3]) % 5};
}

static int mat_det(const Mat2& m) { return ((m[0] * m[3] - m[1] * m[2]) % 5 + 5) % 5; }

static Mat2 mat_inv(const Mat2& m) {
  int d = mat_det(m);
  assert(d == 1 || d == 4);  // d^{-1} == d mod 5 for d in {1, 4}
  auto mod5 = [](int x) { return ((x % 5) + 5) % 5; };
  return {mod5(d * m[3]), mod5(-d * m[1]), mod5(-d * m[2]), mod5(d * m[0])};
}

static constexpr Mat2 kMatId = {1, 0, 0, 1};
static constexpr Mat2 kMatZ = {4, 0, 0, 4};
static constexpr Mat2 kMatR = {4, 0, 0, 1};
static constexpr Mat2 kMatS = {1, 0, 0, 4};
static constexpr Mat2 kMatA = {1, 1, 0, 1};
static constexpr Mat2 kMatJ = {0, 1, 1, 0};
static constexpr Mat2 kMatT = {0, 4, 1, 4};

using AutMN = pair<string, string>;

static string apply_aut_mn(const AutMN& aut, const string& word) {
  string uM = inv_str(aut.first), uN = inv_str(aut.second);
  string out;
  for (char c : word) {
    if (c == 'm')
      out += aut.first;
    else if (c == 'M')
      out += uM;
    else if (c == 'n')
      out += aut.second;
    else if (c == 'N')
      out += uN;
    else
      assert(false);
  }
  return red_exp5(out);
}

static AutMN comp_aut_mn(const AutMN& phi1, const AutMN& phi2) {
  return {apply_aut_mn(phi1, phi2.first), apply_aut_mn(phi1, phi2.second)};
}

static const map<char, AutMN> kAutGens = {
    {'a', {"m", "mn"}}, {'A', {"m", "Mn"}}, {'j', {"n", "m"}},  {'r', {"M", "n"}},
    {'s', {"m", "N"}},  {'z', {"M", "N"}},  {'d', {"mm", "n"}}, {'D', {"MM", "n"}},
    {'e', {"m", "nn"}}, {'E', {"m", "NN"}},
};

static vector<Mat2> build_H_group() {
  vector<Mat2> H;
  for (int a = 0; a < 5; ++a)
    for (int b = 0; b < 5; ++b)
      for (int c = 0; c < 5; ++c)
        for (int d = 0; d < 5; ++d) {
          Mat2 m = {a, b, c, d};
          int dt = mat_det(m);
          if (dt == 1 || dt == 4) H.push_back(m);
        }
  assert(H.size() == 240);
  for (const auto& m : H) assert(mat_mul(m, mat_inv(m)) == kMatId);
  return H;
}

static map<Mat2, AutMN> build_H_lifts() {
  const vector<pair<char, Mat2>> gens = {
      {'a', kMatA}, {'A', mat_inv(kMatA)}, {'j', kMatJ}, {'r', kMatR}, {'s', kMatS}};
  map<Mat2, AutMN> lifts;
  lifts[kMatId] = {"m", "n"};
  deque<Mat2> q = {kMatId};
  while (!q.empty()) {
    Mat2 cur = q.front();
    q.pop_front();
    AutMN aut = lifts[cur];
    for (auto [ch, gm] : gens) {
      Mat2 nxt = mat_mul(gm, cur);
      if (lifts.find(nxt) == lifts.end()) {
        lifts[nxt] = comp_aut_mn(kAutGens.at(ch), aut);
        q.push_back(nxt);
      }
    }
  }
  assert(lifts.size() == 240);
  return lifts;
}

static set<Mat2> build_subgroup(const vector<Mat2>& gens) {
  set<Mat2> grp = {kMatId};
  bool changed = true;
  while (changed) {
    changed = false;
    vector<Mat2> cur(grp.begin(), grp.end());
    for (const auto& u : cur)
      for (const auto& g : gens)
        if (grp.insert(mat_mul(u, g)).second) changed = true;
  }
  return grp;
}

static vector<set<Mat2>> conjugate_subgroups(const vector<Mat2>& H, const set<Mat2>& base) {
  set<set<Mat2>> conjs;
  for (const auto& x : H) {
    Mat2 xi = mat_inv(x);
    set<Mat2> st;
    for (const auto& h : base) st.insert(mat_mul(mat_mul(x, h), xi));
    conjs.insert(std::move(st));
  }
  return vector<set<Mat2>>(conjs.begin(), conjs.end());
}

static string mn_to_ab_basis(const string& w, const string& m_img, const string& n_img) {
  string Mi = inv_str(m_img), Ni = inv_str(n_img);
  string out;
  for (char c : w) {
    if (c == 'm')
      out += m_img;
    else if (c == 'M')
      out += Mi;
    else if (c == 'n')
      out += n_img;
    else if (c == 'N')
      out += Ni;
    else
      assert(false);
  }
  return red_exp5(out);
}

// ===========================================================================
// Part 1: Exact Coset Collapses (`refl_k-2`, `refl_k+1`, `CentAll6_Q8`, `H_P6_C(MN)`)
// ===========================================================================

static pair<int, int> run_coset_case(const vector<string>& base_norms,
                                     const vector<string>& loop_strs,
                                     const vector<string>& extra_rel_strs, int limit) {
  Relators r;
  set<string> all_rels;
  for (const string& w : base_norms) {
    r.add(str_to_word(w));
    all_rels.insert(canonical_cyc(w));
  }
  for (const string& w : extra_rel_strs) {
    string c = canonical_cyc(w);
    if (all_rels.insert(c).second) r.add(str_to_word(w));
  }
  vector<Word> sub;
  sub.reserve(loop_strs.size());
  for (const string& l : loop_strs) sub.push_back(str_to_word(l));
  Scan s;
  int live = s.run(r, limit, sub);
  int names = static_cast<int>(s.nodes.size()) - 1;
  return {names, live};
}

static void run_part1_coset_collapses(bool run_deep_negatives) {
  cout << "=== PART 1: Exact Right-Coset Collapses (Full Edge/Loop/Relator Audit) ===" << endl;
  vector<string> shared47 = build_shared47();
  vector<string> norm277 = build_unshortened_norms_277();
  cout << "  Step-norm bases verified: shared47=" << shared47.size()
       << ", unshortened_norm277=" << norm277.size() << endl;

  vector<Mat2> H = build_H_group();
  map<Mat2, AutMN> H_lifts = build_H_lifts();
  vector<set<Mat2>> conjsP = conjugate_subgroups(H, build_subgroup({kMatT, kMatJ}));
  vector<set<Mat2>> conjsQ =
      conjugate_subgroups(H, build_subgroup({kMatT, mat_mul(kMatZ, kMatJ)}));
  assert(conjsP.size() == 10 && conjsQ.size() == 10);

  // 1A & 1B: Reflections `k = -2` and `k = +1` in `m = a^2, n = b`
  auto run_reflection_k = [&](int k, const vector<string>& norms, int limit) {
    string m = "aa", n = "b";
    string p = conj_exp5(m, n);
    string bracket = comm_exp5(m, power_exp5(p, 2));
    string g = inv_str(n) + inv_str(n) + m;
    string hk = conj_exp5(power_exp5(inv_str(n) + power_exp5(m, -k), 2) + inv_str(m), m + p + p);
    set<string> loop_set;
    for (const string& x : {bracket, inv_str(g) + hk}) {
      for (int i = -2; i <= 2; ++i) {
        string cw = collect_ab(conj_exp5(x, power_exp5(g, i)));
        assert(!cw.empty());
        loop_set.insert(cw);
      }
    }
    vector<string> loops(loop_set.begin(), loop_set.end());
    assert(loops.size() == 10);
    vector<string> base_rels;
    for (const string& u : {g, hk}) {
      string c = cyclic_exp5(collect_ab(comm_exp5(bracket, u)));
      assert(!c.empty());
      base_rels.push_back(c);
    }
    set<string> tr_set = translates_five(base_rels);
    assert(tr_set.size() == 10);
    vector<string> tr(tr_set.begin(), tr_set.end());
    return run_coset_case(norms, loops, tr, limit);
  };

  auto [names_km2_47, live_km2_47] = run_reflection_k(-2, shared47, 20000);
  assert(names_km2_47 == 4789 && live_km2_47 == 1);
  cout << "  [1a] refl_k-2 (47 norms):  names=" << names_km2_47 << ", survivors=" << live_km2_47
       << " [matches ShiftOrbits.md]" << endl;

  auto [names_km2_277, live_km2_277] = run_reflection_k(-2, norm277, 20000);
  assert(names_km2_277 == 412 && live_km2_277 == 1);
  cout << "  [1b] refl_k-2 (277 norms): names=" << names_km2_277 << ", survivors=" << live_km2_277
       << endl;

  auto [names_kp1_277, live_kp1_277] = run_reflection_k(1, norm277, 2500000);
  assert(names_kp1_277 == 2114415 && live_kp1_277 == 1);
  cout << "  [1c] refl_k+1 (277 norms): names=" << names_kp1_277 << ", survivors=" << live_kp1_277
       << " [NEW: eliminates (4,1,0,1) & P8]" << endl;

  // 1C: Order-6 stabilizer `Q8` (`(4, 2, 0, 1) in Q8`, `k = +2`)
  {
    const set<Mat2>& Q8 = conjsQ[8];
    assert(Q8.count(Mat2{4, 2, 0, 1}) == 1);
    string m = "aa", n = "b";
    string p = conj_exp5(m, n);
    string A = comm_exp5(m, power_exp5(p, 2));
    string g = inv_str(n) + inv_str(n) + m;
    string h2 = conj_exp5(power_exp5(inv_str(n) + power_exp5(m, -2), 2) + inv_str(m), m + p + p);
    // Every word below lies in `<A, g, h2>` (all commuting with `A` under `I(m,n)=1` and
    // `I(m^{-1}, m^2 n)=1`) and has net `(g, h2)`-exponent `0 (mod 5)`, hence net `b`-exponent `0
    // (mod 5)`, verified explicitly inside `collect_ab`:
    vector<pair<string, int>> raw_cent = {
        {A, 0},
        {red_exp5(inv_str(g) + h2), -1 + 1},
        {red_exp5(h2 + inv_str(g)), 1 - 1},
        {red_exp5(g + g + h2 + h2 + h2), 2 + 3},
        {red_exp5(h2 + h2 + g + g + g), 2 + 3},
        {red_exp5(g + h2 + g + h2 + g), 3 + 2},
        {comm_exp5(g, h2), 0},
    };
    set<string> loop_set;
    for (const auto& [x, gh_deg] : raw_cent) {
      assert(((gh_deg % 5) + 5) % 5 == 0);
      for (const string& c1 : {g, h2}) {
        for (int i = -2; i <= 2; ++i) {
          string cw = collect_ab(conj_exp5(x, power_exp5(c1, i)));
          if (!cw.empty()) loop_set.insert(cw);
        }
      }
    }
    vector<string> loops(loop_set.begin(), loop_set.end());
    sort(loops.begin(), loops.end(), [](const string& a, const string& b) {
      return a.size() != b.size() ? a.size() < b.size() : a < b;
    });
    assert(loops.size() == 55);

    vector<string> rel_seeds;
    rel_seeds.push_back(cyclic_exp5(collect_ab(comm_exp5(A, g))));
    rel_seeds.push_back(cyclic_exp5(collect_ab(comm_exp5(A, h2))));
    for (const auto& mat : Q8) {
      const AutMN& aut = H_lifts.at(mat);
      string fw = forward_exp5(mn_to_ab_basis(aut.first, "aa", "b"),
                               mn_to_ab_basis(aut.second, "aa", "b"));
      string cfw = cyclic_exp5(collect_ab(fw));
      if (!cfw.empty()) rel_seeds.push_back(cfw);
    }
    set<string> tr_set = translates_five(rel_seeds);
    vector<string> tr(tr_set.begin(), tr_set.end());
    sort(tr.begin(), tr.end(), [](const string& a, const string& b) {
      return a.size() != b.size() ? a.size() < b.size() : a < b;
    });
    auto [names_q8, live_q8] = run_coset_case(norm277, loops, tr, 1500000);
    cout << "  [1d] CentAll6_Q8 (277 norms, " << loops.size() << " C_R(A) loops, " << tr.size()
         << " rels): names=" << names_q8 << ", survivors=" << live_q8
         << " [NEW: eliminates Q8]" << endl;
    assert(names_q8 == 1337506 && live_q8 == 1);
  }

  // 1D: Order-6 stabilizer `P6` in basis `(m, n) = ("b", "AB")` (`m^{-1} n^{-1} -> "a"`)
  {
    const set<Mat2>& P6 = conjsP[6];
    assert(P6.count(Mat2{4, 1, 0, 1}) == 0);
    const string m_img = "b", n_img = "AB";
    assert(mn_to_ab_basis("MN", m_img, n_img) == "a");

    // Enumerate reduced words `w` in `mMnN` of length <= 4 to find equations in `P6` whose
    // second factor `g_{u,v} = u_n^{-2} u_m` satisfies `w^{-1} (g_{u,v})^c w == "MN"`:
    vector<string> short_mn = {""};
    vector<string> cur = {""};
    for (int len = 0; len < 4; ++len) {
      vector<string> nxt;
      for (const string& w : cur) {
        for (char ch : {'m', 'M', 'n', 'N'}) {
          string rw = red_exp5(w + string(1, ch));
          if (rw.size() == w.size() + 1) nxt.push_back(rw);
        }
      }
      short_mn.insert(short_mn.end(), nxt.begin(), nxt.end());
      cur = std::move(nxt);
    }

    set<string> cent_A;
    vector<string> rel_seeds;
    for (const auto& mat : P6) {
      const AutMN& aut = H_lifts.at(mat);
      const string& um = aut.first;
      const string& un = aut.second;
      string g_uv = red_exp5(inv_str(un) + inv_str(un) + um);
      for (int c : {1, 2, -2, -1}) {
        string gc = power_exp5(g_uv, c);
        bool hit = false;
        for (const string& w : short_mn) {
          if (red_exp5(inv_str(w) + gc + w) == "MN") {
            string p_uv = conj_exp5(um, un);
            string A_uv = comm_exp5(um, power_exp5(p_uv, 2));
            string B_mn = conj_exp5(A_uv, w);
            // Verify explicitly in `a, b` that `g_{u,v}` maps to `w_ab ("a")^{c^{-1}} w_ab^{-1}`
            // so `B_mn` commutes with `"a"` = `MN`:
            string cw = collect_ab(mn_to_ab_basis(B_mn, m_img, n_img));
            assert(!cw.empty());
            cent_A.insert(cw);
            hit = true;
            break;
          }
        }
        if (hit) break;
      }
      string fw = forward_exp5(mn_to_ab_basis(um, m_img, n_img), mn_to_ab_basis(un, m_img, n_img));
      string cfw = cyclic_exp5(collect_ab(fw));
      if (!cfw.empty()) rel_seeds.push_back(cfw);
    }
    assert(cent_A.size() == 2);
    vector<string> loops = {"a"};
    loops.insert(loops.end(), cent_A.begin(), cent_A.end());
    assert(loops.size() == 3 && loops[1].size() == 6 && loops[2].size() == 6);

    set<string> tr_set = translates_five(rel_seeds);
    vector<string> tr(tr_set.begin(), tr_set.end());
    sort(tr.begin(), tr.end(), [](const string& a, const string& b) {
      return a.size() != b.size() ? a.size() < b.size() : a < b;
    });
    auto [names_p6, live_p6] = run_coset_case(norm277, loops, tr, 1000000);
    cout << "  [1e] H_P6_C(MN) (277 norms, " << loops.size() << " loops [1,6,6], " << tr.size()
         << " P6 rels): names=" << names_p6 << ", survivors=" << live_p6
         << " -> [G : C_G(m^-1 n^-1)] <= 25 [NEW: eliminates P6]" << endl;
    assert(names_p6 == 868124 && live_p6 == 5);
  }

  if (run_deep_negatives) {
    cout << "  [1f] (--deep) Testing remaining 11 order-6 H-stabilizers in g-row at 4M cap..."
         << endl;
    const set<Mat2> forb = {mat_mul(kMatZ, kMatJ), {4, 4, 0, 1}, {4, 3, 0, 1}, {4, 1, 0, 1}};
    for (int kind = 0; kind < 2; ++kind) {
      const auto& conjs = (kind == 0) ? conjsP : conjsQ;
      char ch = (kind == 0) ? 'P' : 'Q';
      for (size_t idx = 0; idx < conjs.size(); ++idx) {
        if ((kind == 0 && idx == 6) || (kind == 1 && idx == 8)) continue;
        bool bad = false;
        for (const auto& f : forb)
          if (conjs[idx].count(f)) bad = true;
        if (bad) continue;
        vector<string> seeds;
        for (const auto& mat : conjs[idx]) {
          const AutMN& aut = H_lifts.at(mat);
          string fw = forward_exp5(mn_to_ab_basis(aut.first, "bba", "b"),
                                   mn_to_ab_basis(aut.second, "bba", "b"));
          string cfw = cyclic_exp5(collect_ab(fw));
          if (!cfw.empty()) seeds.push_back(cfw);
        }
        set<string> tr_set = translates_five(seeds);
        vector<string> tr(tr_set.begin(), tr_set.end());
        auto [nm, lv] = run_coset_case(norm277, {"a", "ADAedb"}, tr, 4000000);
        assert(lv == -1 && nm == 4000000);
        cout << "    " << ch << idx << ": open at 4,000,000 coset names" << endl;
      }
    }
  }
}

// ===========================================================================
// Part 2: `H`, `PQ-80`, Class-4 Quotient Ranks & `96 UU` Violation Witness
// ===========================================================================

// Exact universal class-4 exponent-5 quotient log_5 order inside `1 + I subset F_5<X,Y>/I^5`.
static int class4_exp5_quotient_log5(const vector<AutMN>& aut_list) {
  vector<vector<int>> mons = {{}};
  for (int d = 1; d <= 4; ++d) {
    vector<vector<int>> add_m;
    for (const auto& m : mons) {
      if (static_cast<int>(m.size()) == d - 1) {
        auto m0 = m;
        m0.push_back(0);
        auto m1 = m;
        m1.push_back(1);
        add_m.push_back(std::move(m0));
        add_m.push_back(std::move(m1));
      }
    }
    mons.insert(mons.end(), add_m.begin(), add_m.end());
  }
  const int dim = static_cast<int>(mons.size());
  assert(dim == 31);
  map<vector<int>, int> idx;
  for (int i = 0; i < dim; ++i) idx[mons[static_cast<size_t>(i)]] = i;
  vector<vector<int>> mul_tbl(static_cast<size_t>(dim), vector<int>(static_cast<size_t>(dim), -1));
  for (int i = 0; i < dim; ++i) {
    for (int j = 0; j < dim; ++j) {
      if (mons[static_cast<size_t>(i)].size() + mons[static_cast<size_t>(j)].size() <= 4) {
        auto m = mons[static_cast<size_t>(i)];
        m.insert(m.end(), mons[static_cast<size_t>(j)].begin(),
                 mons[static_cast<size_t>(j)].end());
        mul_tbl[static_cast<size_t>(i)][static_cast<size_t>(j)] = idx[m];
      }
    }
  }

  using Alg = array<int, 31>;
  auto mul = [&](const Alg& a, const Alg& b) {
    Alg res{};
    for (int i = 0; i < dim; ++i) {
      if (!a[static_cast<size_t>(i)]) continue;
      for (int j = 0; j < dim; ++j) {
        int t = mul_tbl[static_cast<size_t>(i)][static_cast<size_t>(j)];
        if (b[static_cast<size_t>(j)] && t != -1) {
          res[static_cast<size_t>(t)] =
              (res[static_cast<size_t>(t)] +
               a[static_cast<size_t>(i)] * b[static_cast<size_t>(j)]) %
              5;
        }
      }
    }
    return res;
  };
  Alg one{};
  one[0] = 1;
  auto pow5 = [&](const Alg& a, int k) {
    Alg r = one;
    int m = ((k % 5) + 5) % 5;
    for (int i = 0; i < m; ++i) r = mul(r, a);
    return r;
  };
  Alg gm = one, gn = one;
  gm[static_cast<size_t>(idx[{0}])] = 1;
  gn[static_cast<size_t>(idx[{1}])] = 1;
  Alg gM = pow5(gm, 4), gN = pow5(gn, 4);

  auto eval_mn = [&](const string& w) {
    Alg r = one;
    for (char c : w) {
      if (c == 'm')
        r = mul(r, gm);
      else if (c == 'M')
        r = mul(r, gM);
      else if (c == 'n')
        r = mul(r, gn);
      else if (c == 'N')
        r = mul(r, gN);
    }
    return r;
  };
  auto comm = [&](const Alg& a, const Alg& b) {
    return mul(mul(pow5(a, 4), pow5(b, 4)), mul(a, b));
  };
  auto conj = [&](const Alg& a, const Alg& b) { return mul(mul(pow5(b, 4), a), b); };

  map<int, Alg> pivots;
  vector<Alg> queue;
  auto lead_idx = [&](const Alg& g) {
    for (int i = 1; i < dim; ++i)
      if (g[static_cast<size_t>(i)] != 0) return i;
    return -1;
  };
  static const int kInv5[5] = {0, 1, 3, 2, 4};
  auto insert = [&](Alg g) {
    while (true) {
      int li = lead_idx(g);
      if (li == -1 || pivots.find(li) == pivots.end()) {
        if (li != -1) {
          pivots[li] = g;
          queue.push_back(g);
        }
        return;
      }
      const Alg& p = pivots[li];
      int c = ((5 - g[static_cast<size_t>(li)]) * kInv5[p[static_cast<size_t>(li)]]) % 5;
      g = mul(g, pow5(p, c));
    }
  };

  for (const auto& [um, un] : aut_list) {
    Alg em = eval_mn(um), en = eval_mn(un);
    Alg p2 = pow5(conj(em, en), 2);
    Alg A = comm(em, p2);
    Alg g = mul(pow5(en, 3), em);
    insert(comm(A, g));
  }
  const array<Alg, 4> gens_g = {gm, gM, gn, gN};
  for (size_t qi = 0; qi < queue.size(); ++qi) {
    Alg cur = queue[qi];
    for (const auto& x : gens_g) insert(conj(cur, x));
    vector<Alg> pvals;
    for (const auto& kv : pivots) pvals.push_back(kv.second);
    for (const auto& p : pvals) insert(comm(cur, p));
  }
  assert(pivots.size() <= 8);
  return 8 - static_cast<int>(pivots.size());
}

static vector<int> invert_perm(const vector<int>& p) {
  vector<int> inv(p.size(), 0);
  for (size_t i = 0; i < p.size(); ++i) inv[static_cast<size_t>(p[i])] = static_cast<int>(i);
  return inv;
}

static vector<int> compose_perm(const vector<int>& p, const vector<int>& q) {
  vector<int> r(p.size(), 0);
  for (size_t i = 0; i < p.size(); ++i) r[i] = p[static_cast<size_t>(q[i])];
  return r;
}

static void build_code_cosets(const vector<Mat2>& H, const set<Mat2>& base_stab,
                              vector<int>& a_out, vector<int>& j_out, vector<int>& r_out,
                              vector<int>& s_out, vector<set<Mat2>>& coset_stabs_out) {
  int offset = static_cast<int>(a_out.size());
  auto rep = [&](const Mat2& g) {
    Mat2 best = mat_mul(g, *base_stab.begin());
    for (const auto& u : base_stab) {
      Mat2 cand = mat_mul(g, u);
      if (cand < best) best = cand;
    }
    return best;
  };
  set<Mat2> label_set;
  for (const auto& g : H) label_set.insert(rep(g));
  vector<Mat2> labels(label_set.begin(), label_set.end());
  for (const auto& x : labels) {
    Mat2 xi = mat_inv(x);
    set<Mat2> st;
    for (const auto& h : base_stab) st.insert(mat_mul(mat_mul(x, h), xi));
    coset_stabs_out.push_back(std::move(st));
  }
  auto perm_for = [&](const Mat2& g, vector<int>& out) {
    for (const auto& x : labels) {
      Mat2 rx = rep(mat_mul(g, x));
      int pos = static_cast<int>(lower_bound(labels.begin(), labels.end(), rx) - labels.begin());
      out.push_back(pos + offset);
    }
  };
  perm_for(kMatA, a_out);
  perm_for(kMatJ, j_out);
  perm_for(kMatR, r_out);
  perm_for(kMatS, s_out);
}

static void run_part2_pq80_and_class4_audit() {
  cout << "\n=== PART 2: H, PQ-80 Extensions, Class-<=4 Quotients & 96 UU Witness ===" << endl;
  vector<Mat2> H = build_H_group();
  map<Mat2, AutMN> H_lifts = build_H_lifts();

  // Verify literal involutions (`theta^2 = id`) for all 10 upper involutions `(4,k,0,1)`, `(1,k,0,4)`:
  auto eval_word_aut = [&](const string& w) {
    AutMN aut = {"m", "n"};
    for (auto it = w.rbegin(); it != w.rend(); ++it) aut = comp_aut_mn(kAutGens.at(*it), aut);
    return aut;
  };
  map<Mat2, AutMN> lit_inv;
  for (int c = -2; c <= 2; ++c) {
    string ac = (c >= 0) ? string(static_cast<size_t>(c), 'a')
                         : string(static_cast<size_t>(-c), 'A');
    string amc = (c >= 0) ? string(static_cast<size_t>(c), 'A')
                          : string(static_cast<size_t>(-c), 'a');
    AutMN aut_r = comp_aut_mn(eval_word_aut(ac), comp_aut_mn(kAutGens.at('r'), eval_word_aut(amc)));
    AutMN aut_s = comp_aut_mn(eval_word_aut(amc), comp_aut_mn(kAutGens.at('s'), eval_word_aut(ac)));
    assert(comp_aut_mn(aut_r, aut_r) == AutMN("m", "n"));
    assert(comp_aut_mn(aut_s, aut_s) == AutMN("m", "n"));
    int k = ((2 * c) % 5 + 5) % 5;
    lit_inv[{4, k, 0, 1}] = aut_r;
    lit_inv[{1, k, 0, 4}] = aut_s;
  }
  assert(lit_inv.size() == 10);

  set<Mat2> baseP = build_subgroup({kMatT, kMatJ});
  set<Mat2> baseQ = build_subgroup({kMatT, mat_mul(kMatZ, kMatJ)});
  vector<set<Mat2>> conjsP = conjugate_subgroups(H, baseP);
  vector<set<Mat2>> conjsQ = conjugate_subgroups(H, baseQ);

  const set<Mat2> old_forb = {mat_mul(kMatZ, kMatJ), {4, 4, 0, 1}, {4, 3, 0, 1}};
  const set<Mat2> new_forb = {mat_mul(kMatZ, kMatJ), {4, 4, 0, 1}, {4, 3, 0, 1}, {4, 1, 0, 1}};
  const set<Mat2>& P6_stab = conjsP[6];
  const set<Mat2>& P8_stab = conjsP[8];
  const set<Mat2>& Q8_stab = conjsQ[8];
  assert(P8_stab.count(Mat2{4, 1, 0, 1}) == 1);

  auto is_disjoint = [](const set<Mat2>& a, const set<Mat2>& b) {
    for (const auto& x : b)
      if (a.count(x)) return false;
    return true;
  };

  int old_P = 0, old_Q = 0, surv_P = 0, surv_Q = 0;
  int rk5_count = 0, rk6_count = 0;
  assert(class4_exp5_quotient_log5({{"m", "n"}}) == 7);

  for (size_t i = 0; i < conjsP.size(); ++i) {
    if (is_disjoint(conjsP[i], old_forb)) ++old_P;
    if (is_disjoint(conjsP[i], new_forb) && conjsP[i] != P6_stab) {
      ++surv_P;
      vector<AutMN> auts;
      for (const auto& m : conjsP[i]) auts.push_back(H_lifts.at(m));
      int rk = class4_exp5_quotient_log5(auts);
      assert(rk == 5);
      ++rk5_count;
    }
  }
  for (size_t i = 0; i < conjsQ.size(); ++i) {
    if (is_disjoint(conjsQ[i], old_forb)) ++old_Q;
    if (is_disjoint(conjsQ[i], new_forb) && conjsQ[i] != Q8_stab) {
      ++surv_Q;
      vector<AutMN> auts;
      for (const auto& m : conjsQ[i]) auts.push_back(H_lifts.at(m));
      int rk = class4_exp5_quotient_log5(auts);
      if (i == 5) {
        assert(rk == 6);
        ++rk6_count;
      } else {
        assert(rk == 5);
        ++rk5_count;
      }
    }
  }
  assert(old_P == 7 && old_Q == 7);
  assert(surv_P == 5 && surv_Q == 6);
  assert(rk5_count == 10 && rk6_count == 1);
  cout << "  Order-6 H-stabilizers: " << old_P << " P + " << old_Q << " Q = 14 -> " << surv_P
       << " P (P0,P3,P4,P5,P9) + " << surv_Q << " Q (Q1,Q2,Q4,Q5,Q6,Q9) = 11 surviving" << endl;
  cout << "  Universal class-<=4 exponent-5 quotients: single I=1 -> 5^7; remaining 11 stabs -> "
       << rk5_count << " at 5^5 = 3,125 (class 3) and " << rk6_count
       << " (Q5) at 5^6 = 15,625 (class 4)" << endl;

  // Build `PQ-80` and enumerate all 16 valid `(d, e)` assignments:
  vector<int> a, j, r, s;
  vector<set<Mat2>> coset_stabs;
  build_code_cosets(H, baseP, a, j, r, s, coset_stabs);
  build_code_cosets(H, baseQ, a, j, r, s, coset_stabs);
  const int n = static_cast<int>(a.size());
  assert(n == 80);
  vector<int> z(80, 0);
  for (int i = 0; i < n; ++i) z[static_cast<size_t>(i)] = r[static_cast<size_t>(s[static_cast<size_t>(i)])];

  vector<int> valid_vertices;
  for (int i = 0; i < n; ++i)
    if (is_disjoint(coset_stabs[static_cast<size_t>(i)], old_forb)) valid_vertices.push_back(i);
  assert(valid_vertices.size() == 56);

  auto extend_d = [&](vector<int> d, int x0, int y0, const vector<int>& pa, const vector<int>& pj,
                      const vector<int>& pr, const vector<int>& ps,
                      const vector<int>& pz) -> pair<bool, vector<int>> {
    int sz = static_cast<int>(d.size());
    vector<pair<int, int>> todo = {{x0, y0}};
    while (!todo.empty()) {
      auto [x, y] = todo.back();
      todo.pop_back();
      if (d[static_cast<size_t>(x)] >= 0) {
        if (d[static_cast<size_t>(x)] != y) return {false, {}};
        continue;
      }
      d[static_cast<size_t>(x)] = y;
      todo.emplace_back(y, pr[static_cast<size_t>(x)]);
      todo.emplace_back(pa[static_cast<size_t>(x)],
                        pa[static_cast<size_t>(pa[static_cast<size_t>(y)])]);
      todo.emplace_back(ps[static_cast<size_t>(x)], ps[static_cast<size_t>(y)]);
    }
    for (int x = 0; x < sz; ++x) {
      int t = x;
      bool full = true;
      for (int step = 0; step < 4; ++step) {
        int jt = pj[static_cast<size_t>(t)];
        t = d[static_cast<size_t>(jt)];
        if (t < 0) {
          full = false;
          break;
        }
      }
      if (full && t != pz[static_cast<size_t>(x)]) return {false, {}};
    }
    return {true, std::move(d)};
  };

  vector<pair<vector<int>, vector<int>>> solutions;
  function<void(vector<int>)> solve_pq = [&](vector<int> d) {
    auto it = find(d.begin(), d.end(), -1);
    if (it == d.end()) {
      vector<int> e(80, 0);
      for (int x = 0; x < n; ++x)
        e[static_cast<size_t>(x)] =
            j[static_cast<size_t>(d[static_cast<size_t>(j[static_cast<size_t>(x)])])];
      for (int x = 0; x < n; ++x)
        assert(d[static_cast<size_t>(e[static_cast<size_t>(x)])] ==
               e[static_cast<size_t>(d[static_cast<size_t>(x)])]);
      for (int k = 1; k <= 4; ++k) {
        for (int i = 0; i < n; ++i) {
          int t = i;
          for (int st = 0; st < 2 * k; ++st) t = a[static_cast<size_t>(t)];
          for (int st = 0; st < 3; ++st) t = e[static_cast<size_t>(t)];
          for (int st = 0; st < k; ++st) t = a[static_cast<size_t>(t)];
          t = e[static_cast<size_t>(t)];
          assert(t == i || t == z[static_cast<size_t>(i)]);
        }
      }
      solutions.emplace_back(std::move(d), std::move(e));
      return;
    }
    int x = static_cast<int>(it - d.begin());
    vector<bool> used(80, false);
    for (int v : d)
      if (v >= 0) used[static_cast<size_t>(v)] = true;
    for (int y = 0; y < n; ++y) {
      if (used[static_cast<size_t>(y)]) continue;
      auto [ok, nxt] = extend_d(d, x, y, a, j, r, s, z);
      if (ok) solve_pq(std::move(nxt));
    }
  };
  solve_pq(vector<int>(80, -1));
  assert(solutions.size() == 16);

  // Build `F_2`-conjugate killer pairs (`|w| <= 4`, `|u_m| + |u_n| <= 9`) of the four 2-eq killers:
  set<AutMN> killer_pairs;
  {
    const vector<AutMN> base_killers = {{"N", "M"}, {"M", "Mn"}, {"M", "MMn"}, {"M", "mn"}};
    vector<string> words = {""};
    vector<string> cur = {""};
    for (int l = 0; l < 4; ++l) {
      vector<string> nxt;
      for (const string& w : cur) {
        for (char ch : {'m', 'M', 'n', 'N'}) {
          string rw = red_exp5(w + string(1, ch));
          if (rw.size() == w.size() + 1) nxt.push_back(rw);
        }
      }
      words.insert(words.end(), nxt.begin(), nxt.end());
      cur = std::move(nxt);
    }
    for (const auto& kp : base_killers) {
      for (const string& w : words) {
        string wi = inv_str(w);
        AutMN cp = {red_exp5(wi + kp.first + w), red_exp5(wi + kp.second + w)};
        if (cp.first.size() + cp.second.size() <= 9) killer_pairs.insert(std::move(cp));
      }
    }
  }

  // Build canonical z-pair index `0..39` on `PQ-80` to verify `G / N_z` order 240:
  vector<int> pair_id(80, -1);
  vector<int> pair_rep;
  for (int i = 0; i < 80; ++i) {
    if (pair_id[static_cast<size_t>(i)] == -1) {
      int id = static_cast<int>(pair_rep.size());
      pair_id[static_cast<size_t>(i)] = id;
      pair_id[static_cast<size_t>(z[static_cast<size_t>(i)])] = id;
      pair_rep.push_back(i);
    }
  }
  assert(pair_rep.size() == 40);

  vector<int> A_inv = invert_perm(a);
  map<int, int> order_hist;
  set<set<AutMN>> distinct_profiles_no_p6;
  set<set<AutMN>> distinct_profiles_with_p6;

  for (size_t s_idx = 0; s_idx < solutions.size(); ++s_idx) {
    const auto& [d, e] = solutions[s_idx];
    vector<int> D_inv = invert_perm(d);
    vector<int> E_inv = invert_perm(e);
    const vector<pair<char, vector<int>>> pgens = {
        {'a', a}, {'A', A_inv}, {'j', j}, {'r', r}, {'s', s},
        {'d', d}, {'D', D_inv}, {'e', e}, {'E', E_inv},
    };

    // 1. Exact BFS permutation group `G <= Sym(80)` and quotient `G / N_z <= Sym(40)`:
    vector<int> id80(80, 0);
    iota(id80.begin(), id80.end(), 0);
    set<vector<int>> grp = {id80};
    deque<vector<int>> gq = {id80};
    while (!gq.empty()) {
      vector<int> cur = std::move(gq.front());
      gq.pop_front();
      for (const auto& [ch, gp] : pgens) {
        (void)ch;
        vector<int> nxt = compose_perm(gp, cur);
        if (grp.insert(nxt).second) gq.push_back(std::move(nxt));
      }
    }
    order_hist[static_cast<int>(grp.size())]++;

    // Transitivity on all 80 points + induced action on the 40 z-pairs:
    set<int> orb0;
    set<array<uint8_t, 40>> quot_perms;
    for (const auto& p : grp) {
      orb0.insert(p[0]);
      array<uint8_t, 40> qp{};
      for (int pid = 0; pid < 40; ++pid) {
        int u = pair_rep[static_cast<size_t>(pid)];
        int ju = z[static_cast<size_t>(u)];
        int pu = pair_id[static_cast<size_t>(p[static_cast<size_t>(u)])];
        int pju = pair_id[static_cast<size_t>(p[static_cast<size_t>(ju)])];
        assert(pu == pju);
        qp[static_cast<size_t>(pid)] = static_cast<uint8_t>(pu);
      }
      quot_perms.insert(qp);
    }
    assert(orb0.size() == 80);
    assert(quot_perms.size() == 240);

    // 2. Short `(perm, u_m, u_n)` search (`|w| <= 7`, `|u_m| + |u_n| <= 8`) across the 56 vertices:
    using State = tuple<vector<int>, string, string>;
    map<State, int> seen;
    State init = {id80, "m", "n"};
    seen[init] = 0;
    deque<State> sq = {init};
    while (!sq.empty()) {
      State cur = std::move(sq.front());
      sq.pop_front();
      int len = seen[cur];
      if (len >= 7) continue;
      const auto& [perm, um, un] = cur;
      for (const auto& [ch, gp] : pgens) {
        AutMN naut = comp_aut_mn(kAutGens.at(ch), {um, un});
        if (naut.first.size() + naut.second.size() <= 8) {
          State nxt = {compose_perm(gp, perm), std::move(naut.first), std::move(naut.second)};
          if (seen.find(nxt) == seen.end()) {
            seen[nxt] = len + 1;
            sq.push_back(std::move(nxt));
          }
        }
      }
    }

    int surv_without_p6 = 0, surv_with_p6 = 0;
    for (int v : valid_vertices) {
      if (coset_stabs[static_cast<size_t>(v)] == Q8_stab) continue;
      bool killed_2eq = false;
      set<AutMN> prof;
      for (const auto& [st, len] : seen) {
        (void)len;
        const auto& [perm, um, un] = st;
        if (perm[static_cast<size_t>(v)] == v) {
          AutMN pair_mn = {um, un};
          if (killer_pairs.count(pair_mn)) {
            killed_2eq = true;
            break;
          }
          prof.insert(std::move(pair_mn));
        }
      }
      if (!killed_2eq) {
        ++surv_without_p6;
        distinct_profiles_no_p6.insert(prof);
        if (coset_stabs[static_cast<size_t>(v)] != P6_stab) {
          ++surv_with_p6;
          distinct_profiles_with_p6.insert(std::move(prof));
        }
      }
    }
    assert(surv_without_p6 == 48);
    assert(surv_with_p6 == 44);
  }

  assert(order_hist.size() == 3 && order_hist[480] == 4 && order_hist[7680] == 4 &&
         order_hist[15360] == 8);
  assert(distinct_profiles_no_p6.size() == 48);
  cout << "  PQ-80 (16 assignments): all 16 transitive on 80 pts with |G/N_z| = 240; |G| orders: "
       << "4 x 480 (|N_z|=2), 4 x 7,680 (|N_z|=32), 8 x 15,360 (|N_z|=64)" << endl;
  cout << "  PQ-80 valid vertices per assignment: 56 -> 48 (after k=+1/P8 + Q8 + inner 2-eq "
       << "killers, 48 profiles) -> 44 surviving (after P6 elimination, "
       << distinct_profiles_with_p6.size() << " distinct profiles)" << endl;

  // Size 96 (`AAU`, `ABU`, `BBU`, `UU`): enumerate all valid `(d, e)` assignments across all four
  // size-96 multisets containing an orbit `> 24`, verifying `0, 0, 0, 384` and exhibiting a
  // witness on `UU` violating `W_k(i) in {i, z(i)}`:
  {
    set<Mat2> baseA = build_subgroup({kMatA, kMatR});
    set<Mat2> baseB = build_subgroup({kMatA, kMatS});
    set<Mat2> baseU = build_subgroup({kMatA});
    auto count_96 = [&](const vector<set<Mat2>>& parts, int* out_viol_cnt, bool* out_viol, int* ok,
                        int* oi, int* ot, int* ozi) -> int {
      vector<int> a96, j96, r96, s96;
      vector<set<Mat2>> st96;
      for (const auto& p : parts) build_code_cosets(H, p, a96, j96, r96, s96, st96);
      assert(a96.size() == 96);
      vector<int> z96(96, 0);
      for (int i = 0; i < 96; ++i)
        z96[static_cast<size_t>(i)] = r96[static_cast<size_t>(s96[static_cast<size_t>(i)])];
      int cnt = 0;
      function<void(vector<int>)> go = [&](vector<int> d) {
        auto it = find(d.begin(), d.end(), -1);
        if (it == d.end()) {
          vector<int> e(96, 0);
          for (int x = 0; x < 96; ++x)
            e[static_cast<size_t>(x)] =
                j96[static_cast<size_t>(d[static_cast<size_t>(j96[static_cast<size_t>(x)])])];
          for (int x = 0; x < 96; ++x)
            if (d[static_cast<size_t>(e[static_cast<size_t>(x)])] !=
                e[static_cast<size_t>(d[static_cast<size_t>(x)])])
              return;
          ++cnt;
          if (out_viol_cnt) {
            bool this_viol = false;
            for (int k = 1; k <= 4 && !this_viol; ++k) {
              for (int i = 0; i < 96; ++i) {
                int t = i;
                for (int st = 0; st < 2 * k; ++st) t = a96[static_cast<size_t>(t)];
                for (int st = 0; st < 3; ++st) t = e[static_cast<size_t>(t)];
                for (int st = 0; st < k; ++st) t = a96[static_cast<size_t>(t)];
                t = e[static_cast<size_t>(t)];
                if (t != i && t != z96[static_cast<size_t>(i)]) {
                  this_viol = true;
                  if (out_viol && !*out_viol) {
                    *out_viol = true;
                    *ok = k;
                    *oi = i;
                    *ot = t;
                    *ozi = z96[static_cast<size_t>(i)];
                  }
                  break;
                }
              }
            }
            if (this_viol) ++(*out_viol_cnt);
          }
          return;
        }
        int x = static_cast<int>(it - d.begin());
        for (int y = 0; y < 96; ++y) {
          if (d[static_cast<size_t>(y)] >= 0) continue;
          auto [good, nxt] = extend_d(d, x, y, a96, j96, r96, s96, z96);
          if (good) go(std::move(nxt));
        }
      };
      go(vector<int>(96, -1));
      return cnt;
    };

    int aau_sols =
        count_96({baseA, baseA, baseU}, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr);
    int abu_sols =
        count_96({baseA, baseB, baseU}, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr);
    int bbu_sols =
        count_96({baseB, baseB, baseU}, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr);
    int uu_violating = 0;
    bool found_violation = false;
    int viol_k = -1, viol_i = -1, viol_t = -1, viol_zi = -1;
    int uu_solutions = count_96({baseU, baseU}, &uu_violating, &found_violation, &viol_k, &viol_i,
                                &viol_t, &viol_zi);
    assert(aau_sols == 0 && abu_sols == 0 && bbu_sols == 0 && uu_solutions == 384);
    assert(uu_violating == 352 && found_violation);
    cout << "  Size 96 (AAU=" << aau_sols << ", ABU=" << abu_sols << ", BBU=" << bbu_sols
         << ", UU=" << uu_solutions << " [" << uu_violating << " violating, "
         << (uu_solutions - uu_violating)
         << " preserving]): explicit UU witness violates W_k(i) in {i, z(i)} at k=" << viol_k
         << ", i=" << viol_i << ", W_k(i)=" << viol_t << " != z(i)=" << viol_zi << endl;
  }
}

// ===========================================================================
// Part 3: Finite Exponent-5 Spot Checks (`(a-1)^2 (b-1)^2 = 0` & `invFixProj`)
// ===========================================================================

using UT5 = array<array<int, 5>, 5>;

static UT5 ut5_id() {
  UT5 m{};
  for (size_t i = 0; i < 5; ++i) m[i][i] = 1;
  return m;
}

static UT5 ut5_mul(const UT5& a, const UT5& b) {
  UT5 c{};
  for (size_t i = 0; i < 5; ++i)
    for (size_t k = i; k < 5; ++k)
      if (a[i][k])
        for (size_t j = k; j < 5; ++j) c[i][j] = (c[i][j] + a[i][k] * b[k][j]) % 5;
  return c;
}

static UT5 ut5_pow(UT5 a, int e) {
  UT5 r = ut5_id();
  for (int i = 0; i < e; ++i) r = ut5_mul(r, a);
  return r;
}

// Involutive automorphism `theta` of `UT_5(F_5)`: conjugation by `diag(1, -1, 1, -1, 1)`.
static UT5 ut5_theta(UT5 a) {
  static const int sgn[5] = {1, 4, 1, 4, 1};
  for (size_t i = 0; i < 5; ++i)
    for (size_t j = i + 1; j < 5; ++j) a[i][j] = (a[i][j] * sgn[i] * sgn[j]) % 5;
  return a;
}

static void run_part3_algebraic_spot_checks() {
  cout << "\n=== PART 3: Finite Exponent-5 Spot Checks (Sections 1 & 4) ===" << endl;

  // 1. Universal check of `exponent_five_mixed_norm_sq_mul_sq` on `A = F_5[x, y] / (x^5, y^5)`
  //    (dim 25), where `alpha = mult by (1 + x)` and `beta = mult by (1 + y)` satisfy
  //    `alpha^5 = beta^5 = id`, `alpha beta = beta alpha`, and `(alpha - 1)^2 (beta - 1)^2 != 0`
  //    before imposing the 24 mixed 5-term norms `sum_{k=0}^4 (alpha^i beta^j)^k = 0`:
  {
    using Poly25 = array<int, 25>;  // index `5 * deg_x + deg_y`
    auto poly_mul = [](const Poly25& p, const Poly25& q) -> Poly25 {
      Poly25 r{};
      for (int ix = 0; ix < 5; ++ix)
        for (int iy = 0; iy < 5; ++iy) {
          int pv = p[static_cast<size_t>(5 * ix + iy)];
          if (!pv) continue;
          for (int jx = 0; ix + jx < 5; ++jx)
            for (int jy = 0; iy + jy < 5; ++jy) {
              size_t idx = static_cast<size_t>(5 * (ix + jx) + (iy + jy));
              r[idx] = (r[idx] + pv * q[static_cast<size_t>(5 * jx + jy)]) % 5;
            }
        }
      return r;
    };
    auto poly_add = [](const Poly25& p, const Poly25& q) -> Poly25 {
      Poly25 r{};
      for (size_t i = 0; i < 25; ++i) r[i] = (p[i] + q[i]) % 5;
      return r;
    };
    Poly25 one{}, one_plus_x{}, one_plus_y{};
    one[0] = 1;
    one_plus_x[0] = 1;
    one_plus_x[5] = 1;
    one_plus_y[0] = 1;
    one_plus_y[1] = 1;

    auto poly_pow = [&](Poly25 base, int e) -> Poly25 {
      Poly25 r = one;
      for (int k = 0; k < e; ++k) r = poly_mul(r, base);
      return r;
    };

    // Row-reduce the subspace `W <= A` spanned by `(sum_{k=0}^4 (alpha^i beta^j)^k)(e_m)`
    // for all `(i, j) != (0, 0)` and basis monomials `e_m`:
    array<Poly25, 25> basis{};
    array<bool, 25> has_piv{};
    int rank_w = 0;
    auto insert_vec = [&](Poly25 v, bool insert) -> bool {
      for (size_t col = 0; col < 25; ++col) {
        if (!v[col]) continue;
        if (has_piv[col]) {
          int f = v[col];
          for (size_t j = col; j < 25; ++j)
            v[j] = (v[j] + (5 - f) * basis[col][j]) % 5;
        } else {
          if (insert) {
            static const int inv5[5] = {0, 1, 3, 2, 4};
            int iv = inv5[v[col]];
            for (size_t j = col; j < 25; ++j) v[j] = (v[j] * iv) % 5;
            basis[col] = v;
            has_piv[col] = true;
            ++rank_w;
          }
          return false;  // not in span
        }
      }
      return true;  // reduced to 0
    };

    for (int i = 0; i < 5; ++i) {
      for (int j = 0; j < 5; ++j) {
        if (i == 0 && j == 0) continue;
        Poly25 op = poly_mul(poly_pow(one_plus_x, i), poly_pow(one_plus_y, j));
        Poly25 norm5{};
        Poly25 cur = one;
        for (int k = 0; k < 5; ++k) {
          norm5 = poly_add(norm5, cur);
          cur = poly_mul(cur, op);
        }
        assert(cur == one);
        for (size_t m = 0; m < 25; ++m) {
          Poly25 em{};
          em[m] = 1;
          insert_vec(poly_mul(norm5, em), true);
        }
      }
    }
    assert(rank_w == 15);  // universal quotient `V = A / W` has exact dimension `25 - 15 = 10`
    // Verify `(alpha - 1)^2 (beta - 1)^2 = x^2 y^2` vanishes identically on `V = A / W`,
    // while `(alpha - 1)^3 = x^3` and `(alpha - 1)^2 (beta - 1) = x^2 y` remain nonzero on `V`:
    Poly25 x2y2{}, x3{}, x2y{};
    x2y2[5 * 2 + 2] = 1;
    x3[5 * 3 + 0] = 1;
    x2y[5 * 2 + 1] = 1;
    for (size_t m = 0; m < 25; ++m) {
      Poly25 em{};
      em[m] = 1;
      assert(insert_vec(poly_mul(x2y2, em), false));
    }
    assert(!insert_vec(x3, false));
    assert(!insert_vec(x2y, false));
    cout << "  Verified universal mixed-norm quotient V = F_5[x,y]/(x^5,y^5,norms): dim(V)=10, "
         << "(alpha-1)^2(beta-1)^2 = 0 while (alpha-1)^3 != 0 and (alpha-1)^2(beta-1) != 0"
         << endl;
  }

  // 2. Deterministic verification of `exponent_five_involution_fix_proj` across 25,000 elements
  //    of `UT_5(F_5)` (`|UT_5(F_5)| = 5^{10}`, exponent 5, nilpotency class 4):
  uint64_t seed = 0x61350332ULL;
  auto next_mod5 = [&]() -> int {
    seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
    return static_cast<int>((seed >> 32) % 5);
  };
  const UT5 I5 = ut5_id();
  int nontrivial_fixed = 0;
  for (int t = 0; t < 25000; ++t) {
    UT5 g = I5;
    for (size_t i = 0; i < 5; ++i)
      for (size_t j = i + 1; j < 5; ++j) g[i][j] = next_mod5();
    assert(ut5_pow(g, 5) == I5);
    UT5 tg = ut5_theta(g);
    assert(ut5_theta(tg) == g);
    UT5 ginv = ut5_pow(g, 4);
    assert(ut5_mul(g, ginv) == I5);
    UT5 delta = ut5_mul(ginv, tg);
    UT5 proj = ut5_mul(g, ut5_pow(delta, 3));
    assert(ut5_theta(proj) == proj);
    if (proj != I5) ++nontrivial_fixed;
  }
  assert(nontrivial_fixed > 24000);
  cout << "  Verified theta(g (g^-1 theta(g))^3) = g (g^-1 theta(g))^3 on 25,000 UT_5(F_5) "
       << "matrices (" << nontrivial_fixed << " non-identity fixed projections)" << endl;
}

}  // namespace

int main(int argc, char** argv) {
  bool deep = (argc >= 2 && string(argv[1]) == "--deep");
  run_part1_coset_collapses(deep);
  run_part2_pq80_and_class4_audit();
  run_part3_algebraic_spot_checks();
  cout << "\nALL SHIFT-ORBITS & TWO-CENTRALIZATIONS AUDITS PASSED." << endl;
  return 0;
}
