// A small 5-quotient algorithm on top of R = R(2,5), for the groups
//     G_L = < a, b | k^5 for all words k of length at most L >      (B(2,5) is the union: all L)
// Each finite 5-quotient of G_L in which a test word is not 1 proves that the word is not a consequence of the
// fifth powers of the words of length at most L, whatever the length of the derivation.
//
// Level 0 is R (hww.txt, written by pq_input.py).  One step: add a central tail of order five to every relation of
// the power-commutator presentation that is not a definition (the 5-covering group), solve the consistency
// relations, divide by the fifth powers of the words of length at most L, and keep what survives as new
// generators.  The result is the next quotient of G_L along the lower exponent-5 central series, as long as
// G_L maps onto R, i.e. always.  (Level c here has 5-class at most 12 + c.)
//
// usage: pq <hww.txt> <L> <levels> [shear|plain] [star]
//         [roots=<file>] [report=<n>]
//   "shear": the relators are also closed under the shear;  "star": the star subgroup in the last quotient;
//   test=<name>:<word>: one more test word;  cand=<name>: the test word that probe= and probefile= aim at;
//   probefile=<file>: the test of probe= for the words of a file;
//   closure=<file>: for each root of the file, the test words in the normal closure of its fifth power in the
//   last quotient;  probe=n: at level 1, the words of length n whose fifth power is a multiple of a test word;
//   roots=: more roots, one word per line;  rel=<word or name of a test word>: one more relator;  report=n: list the words of length n whose fifth power is not 1 in
//   the last quotient
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef vector<int> W;                       // a word: generator indices (1-based), each letter one generator
struct Pres {
  int n = 0;
  vector<W> pw;                              // x_i^5 = pw[i]
  vector<vector<W>> cj;                      // x_j x_i = x_i x_j cj[j][i]   (j > i)
  vector<char> defp; vector<vector<char>> defc;   // the relation is the definition of a generator
};
static Pres G;
static int T;                                // number of tails at this level
static vector<int> PT; static vector<vector<int>> CT;   // tail index of each relation, or -1
struct El { W nf; vector<int> tv; };

static void app(W& nf, vector<int>& tv, int i) {
  int cut = nf.size();
  while (cut && nf[cut - 1] > i) cut--;
  W tail(nf.begin() + cut, nf.end());
  nf.resize(cut);
  if (cut >= 4 && nf[cut - 4] == i) {
    nf.resize(cut - 4);
    if (PT[i] >= 0) tv[PT[i]]++;
    for (int k : G.pw[i]) { if (nf.empty() || nf.back() < k) nf.push_back(k); else app(nf, tv, k); }
  } else nf.push_back(i);
  for (int j : tail) {
    if (nf.empty() || nf.back() < j) nf.push_back(j); else app(nf, tv, j);
    if (CT[j][i] >= 0) tv[CT[j][i]]++;
    for (int k : G.cj[j][i]) { if (nf.empty() || nf.back() < k) nf.push_back(k); else app(nf, tv, k); }
  }
}
static void mulw(El& x, const W& w) { for (int i : w) app(x.nf, x.tv, i); }
static void mulel(El& x, const El& y) { mulw(x, y.nf); for (int t = 0; t < T; t++) x.tv[t] += y.tv[t]; }
static El one() { El e; e.tv.assign(T, 0); return e; }
static El inverse(const El& e) {             // by cancelling the exponents from the left
  El cur = e, y = one();
  for (;;) {
    if (cur.nf.empty()) break;
    int i = cur.nf[0]; int c = 0; while (c < (int)cur.nf.size() && cur.nf[c] == i) c++;
    // multiply cur on the right by a word that cancels its first syllable: cur = x_i^c * rest;
    // instead build the inverse from the right: e^-1 = rest^-1 x_i^-c.  Simple way: e * z = 1 solved greedily:
    break;
  }
  // greedy from the left: at each step the smallest generator in cur gets exponent 0 by multiplying by a power
  cur = e; y = one();
  vector<int> done;
  for (int i = 1; i <= G.n; i++) {
    int c = 0; for (int g : cur.nf) if (g == i) c++;
    if (!c) continue;
    W w(5 - c, i);
    mulw(cur, w); mulw(y, w);
  }
  assert(cur.nf.empty());
  // e * y = (1, cur.tv + ...): tails of y so far are in y.tv; total tail of e*y is cur.tv (it includes e.tv)
  // but the tails made while building y itself were counted in y.tv too: y as an element is (y.nf, y.tv), and
  // e*y collected letter by letter is cur.  So e * (y.nf, 0) = (1, cur.tv); the inverse is (y.nf, -cur.tv).
  El r; r.nf = y.nf; r.tv.assign(T, 0);
  // y.nf was built by collecting the letters one after the other; as a normal word it is a different product.
  // Recompute: e * (normal word y.nf) directly.
  El chk = e; mulw(chk, r.nf); assert(chk.nf.empty());
  for (int t = 0; t < T; t++) r.tv[t] = ((-chk.tv[t]) % 5 + 5) % 5;
  return r;
}

// ---------------------------------------------------------------- linear algebra over F_5
struct Span {
  int dim; vector<vector<unsigned char>> row; vector<int> piv; vector<int> where;   // where[p] = row index or -1
  Span(int d) : dim(d), where(d, -1) {}
  void reduce(vector<int>& v) const {
    for (int p = 0; p < dim; p++) {
      v[p] %= 5; if (v[p] < 0) v[p] += 5;
      if (v[p] && where[p] >= 0) { int k = v[p]; const auto& r = row[where[p]];
        for (int q = p; q < dim; q++) v[q] = (v[q] - k * r[q]) % 5; v[p] = 0; }
    }
    for (int p = 0; p < dim; p++) if (v[p] < 0) v[p] += 5;
  }
  bool add(vector<int> v) {
    reduce(v);
    int p = 0; while (p < dim && !v[p]) p++;
    if (p == dim) return false;
    static const int invs[5] = {0, 1, 3, 2, 4};
    int k = invs[v[p]];
    vector<unsigned char> r(dim); for (int q = 0; q < dim; q++) r[q] = (v[q] * k) % 5;
    where[p] = row.size(); row.push_back(r); piv.push_back(p);
    return true;
  }
  int rank() const { return row.size(); }
};

static W parse(const string& s) { W w; stringstream ss(s); int x; while (ss >> x) w.push_back(x); return w; }
static void load(const char* fn) {
  ifstream f(fn); string line; getline(f, line); G.n = stoi(line);
  G.pw.assign(G.n + 1, W()); G.cj.assign(G.n + 1, vector<W>(G.n + 1));
  G.defp.assign(G.n + 1, 0); G.defc.assign(G.n + 1, vector<char>(G.n + 1, 0));
  while (getline(f, line)) {                 // "c j i d : letters"
    stringstream ss(line); char kind; int j, i, d; char colon; ss >> kind >> j >> i >> d >> colon;
    string rest; getline(ss, rest); W w = parse(rest);
    if (kind == 'c') { G.cj[j][i] = w; G.defc[j][i] = d; } else { G.pw[j] = w; G.defp[j] = d; }
  }
}
static void make_tails() {
  T = 0; PT.assign(G.n + 1, -1); CT.assign(G.n + 1, vector<int>(G.n + 1, -1));
  for (int i = 1; i <= G.n; i++) if (!G.defp[i]) PT[i] = T++;
  for (int j = 2; j <= G.n; j++) for (int i = 1; i < j; i++) if (!G.defc[j][i]) CT[j][i] = T++;
}
static void diff(Span& sp, const W& w1, const W& pre, const W& post) {
  El x = one(); mulw(x, w1);
  El y = one(); mulw(y, post);
  El z = one(); mulw(z, pre); mulw(z, y.nf);
  assert(x.nf == z.nf);
  vector<int> v(T); for (int t = 0; t < T; t++) v[t] = x.tv[t] - y.tv[t] - z.tv[t];
  sp.add(v);
}
static string red(const string& w) { string s; for (char c : w) { if (!s.empty() && (s.back() ^ 32) == c) s.pop_back(); else s.push_back(c); } return s; }
static string sigma(const string& w) { string r; for (char c : w) { if (c == 'a') r += "aB"; else if (c == 'A') r += "bA"; else r += c; } return red(r); }

int main(int argc, char** argv) {
  load(argv[1]); int L = atoi(argv[2]), levels = atoi(argv[3]); bool shear = argc > 4 && string(argv[4]) == "shear";
  string candName = "J2";     // cand=<name>: the test word whose line probe= and probefile= look for
  map<string, string> test = {
    {"J1", "aabAABaBBabAbbABababABABaBabAbABabbabABBAB"}, {"J2", "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"},
    {"E+", "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB"}, {"E-", "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB"},
    {"L47", "abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB"}};
  vector<string> roots;
  for (int len = 1; len <= L; len++) {
    string w(len, 'a'); const char* al = "abAB"; vector<int> d(len, 0);
    for (;;) {
      for (int i = 0; i < len; i++) w[i] = al[d[i]];
      if (red(w) == w && (len == 1 || (w[0] ^ 32) != w[len - 1])) roots.push_back(w);
      int i = len - 1; while (i >= 0 && ++d[i] == 4) d[i--] = 0; if (i < 0) break;
    }
  }
  if (shear) { size_t m = roots.size(); for (size_t r = 0; r < m; r++) { string w = roots[r]; for (int k = 1; k < 5; k++) { w = sigma(w); roots.push_back(w); } } }
  for (int i = 4; i < argc; i++) if (string(argv[i]).rfind("roots=", 0) == 0) {      // extra roots, one word per line
    ifstream f(argv[i] + 6); string w; size_t m = roots.size(); while (f >> w) roots.push_back(w);
    printf("%zu extra roots from %s\n", roots.size() - m, argv[i] + 6);
  }
  vector<string> relators;
  for (int i = 4; i < argc; i++) if (string(argv[i]).rfind("cand=", 0) == 0) candName = argv[i] + 5;
  for (int i = 4; i < argc; i++) if (string(argv[i]).rfind("test=", 0) == 0) {       // more test words: test=<name>:<word>
    string t = argv[i] + 5; size_t c = t.find(':'); test[t.substr(0, c)] = t.substr(c + 1);
  }
  for (int i = 4; i < argc; i++) if (string(argv[i]).rfind("rel=", 0) == 0) {        // extra relators (not fifth powers)
    string w = argv[i] + 4; if (test.count(w)) w = test[w]; relators.push_back(w);
    printf("extra relator %s\n", argv[i] + 4);
  }
  printf("L = %d%s: %zu roots\n", L, shear ? " (closed under the shear)" : "", roots.size());
  for (int level = 1; level <= levels; level++) {
    make_tails();
    Span sp(T);
    for (int i = 1; i <= G.n; i++) {
      diff(sp, W(6, i), W(1, i), W(5, i));
      for (int j = i + 1; j <= G.n; j++) {
        { W w1(5, j); w1.push_back(i); diff(sp, w1, W(4, j), W{j, i}); }
        { W w1(1, j); w1.insert(w1.end(), 5, i); diff(sp, w1, W(1, j), W(5, i)); }
        for (int k = j + 1; k <= G.n; k++) diff(sp, W{k, j, i}, W{k}, W{j, i});
      }
    }
    int cons = sp.rank();
    El a = one(), b = one(); a.nf = {1}; b.nf = {2};
    El ai = inverse(a), bi = inverse(b);
    auto ev = [&](const string& w) { El x = one(); for (char c : w) mulel(x, c == 'a' ? a : c == 'b' ? b : c == 'A' ? ai : bi); return x; };
    { El x = ev("aA"); sp.reduce(x.tv); assert(x.nf.empty()); for (int t : x.tv) assert(t == 0); }
    for (const string& w : relators) {
      El x = ev(w);
      if (!x.nf.empty()) { printf("relator %s: not trivial at the previous level\n", w.c_str()); return 1; }
      sp.add(x.tv);
    }
    for (const string& k : roots) {
      string w; for (int r = 0; r < 5; r++) w += k;
      El x = ev(w);
      if (!x.nf.empty()) { printf("root %s: fifth power not trivial at the previous level\n", k.c_str()); return 1; }
      sp.add(x.tv);
    }
    for (int i = 4; i < argc; i++) if (level == 1 && string(argv[i]).rfind("probefile=", 0) == 0) {
      // the same test as probe=, for the words of a file (any length)
      vector<int> v; for (auto& [name, w] : test) if (name == candName) { El x = ev(w); sp.reduce(x.tv); v = x.tv; }
      ifstream f(argv[i] + 10); string w; long tot = 0, hit = 0;
      while (f >> w) {
        El x1 = ev(w), x = x1; mulel(x, x1); { El x2 = x; mulel(x, x2); } mulel(x, x1); tot++;
        if (!x.nf.empty()) continue;
        sp.reduce(x.tv);
        for (int c = 1; c < 5; c++) { bool eq = true; for (int t = 0; t < T && eq; t++) if ((x.tv[t] - c * v[t]) % 5) eq = false;
          if (eq) { hit++; printf("CAND %s\n", w.c_str()); } }
      }
      printf("probefile: %ld words, fifth power on the line of J2 at level 1: %ld\n", tot, hit); fflush(stdout);
    }
    for (int i = 4; i < argc; i++) if (level == 1 && string(argv[i]).rfind("probe=", 0) == 0) {
      // which roots of the given length have a fifth power proportional, at this level, to each test word
      int len = atoi(argv[i] + 6);
      map<string, vector<int>> tv; for (auto& [name, w] : test) { El x = ev(w); sp.reduce(x.tv); tv[name] = x.tv; }
      string w(len, 'a'); const char* al = "abAB"; vector<int> d(len, 0); long tot = 0, nz = 0; map<string, long> cnt;
      for (;;) {
        for (int q = 0; q < len; q++) w[q] = al[d[q]];
        bool canon = red(w) == w && (w[0] ^ 32) != w[len - 1];
        if (canon) { string wi(w.rbegin(), w.rend()); for (char& c : wi) c ^= 32;
          for (int q = 0; q < len && canon; q++) { if (w.substr(q) + w.substr(0, q) < w || wi.substr(q) + wi.substr(0, q) < w) canon = false; } }
        if (canon) {
          El x1 = ev(w), x = x1; mulel(x, x1); { El x2 = x; mulel(x, x2); } mulel(x, x1); tot++;   // x1^5
          if (x.nf.empty()) {
            sp.reduce(x.tv); bool z = true; for (int t : x.tv) if (t) z = false;
            if (!z) { nz++;
              for (auto& [name, v] : tv) for (int c = 1; c < 5; c++) { bool eq = true; for (int t = 0; t < T && eq; t++) if ((x.tv[t] - c * v[t]) % 5) eq = false;
                if (eq) { cnt[name]++; if (name == candName) printf("CAND %s\n", w.c_str()); } }
            }
          } else nz++;
        }
        int q = len - 1; while (q >= 0 && ++d[q] == 4) d[q--] = 0; if (q < 0) break;
      }
      printf("probe: words of length %d up to rotation and inversion: %ld, fifth power not 1 at level 1: %ld;", len, tot, nz);
      for (auto& [name, c] : cnt) printf("  proportional to %s: %ld", name.c_str(), c);
      printf("\n"); fflush(stdout);
    }
    int r = T - sp.rank();
    printf("level %d: generators %d, tails %d, consistency rank %d, with the relators %d, new generators %d\n",
           level, G.n, T, cons, sp.rank(), r);
    for (auto& [name, w] : test) {
      El x = ev(w);
      if (!x.nf.empty()) { printf("   %s: not 1 already at the previous level\n", name.c_str()); continue; }
      sp.reduce(x.tv); bool nz = false; for (int t : x.tv) if (t) nz = true;
      printf("   %s: %s\n", name.c_str(), nz ? "NOT 1 at this level" : "1");
    }
    fflush(stdout);
    if (r == 0) break;
    // the next presentation: free coordinates become generators n+1 ..
    vector<int> newgen(T, 0); int n2 = G.n;
    for (int t = 0; t < T; t++) if (sp.where[t] < 0) newgen[t] = ++n2;
    auto tailword = [&](int t) { vector<int> v(T, 0); v[t] = 1; sp.reduce(v); W w; for (int q = 0; q < T; q++) for (int e = 0; e < v[q]; e++) { assert(newgen[q]); w.push_back(newgen[q]); } return w; };
    Pres H; H.n = n2; H.pw.assign(n2 + 1, W()); H.cj.assign(n2 + 1, vector<W>(n2 + 1));
    H.defp.assign(n2 + 1, 0); H.defc.assign(n2 + 1, vector<char>(n2 + 1, 0));
    for (int i = 1; i <= G.n; i++) {
      H.pw[i] = G.pw[i]; H.defp[i] = G.defp[i];
      if (PT[i] >= 0) { W w = tailword(PT[i]); H.pw[i].insert(H.pw[i].end(), w.begin(), w.end()); if (newgen[PT[i]]) { H.defp[i] = 1; if (r <= 12) printf("   new generator %d := x_%d^5\n", newgen[PT[i]], i); } }
      for (int j = i + 1; j <= G.n; j++) {
        H.cj[j][i] = G.cj[j][i]; H.defc[j][i] = G.defc[j][i];
        if (CT[j][i] >= 0) { W w = tailword(CT[j][i]); H.cj[j][i].insert(H.cj[j][i].end(), w.begin(), w.end()); if (newgen[CT[j][i]]) { H.defc[j][i] = 1; if (r <= 12) printf("   new generator %d := tail of [x_%d, x_%d]\n", newgen[CT[j][i]], j, i); } }
      }
    }
    G = H;
  }
  for (int i = 4; i < argc; i++) if (string(argv[i]).rfind("report=", 0) == 0) {
    int len = atoi(argv[i] + 7);
    T = 0; PT.assign(G.n + 1, -1); CT.assign(G.n + 1, vector<int>(G.n + 1, -1));
    El a = one(), b = one(); a.nf = {1}; b.nf = {2}; El ai = inverse(a), bi = inverse(b);
    string w(len, 'a'); const char* al = "abAB"; vector<int> d(len, 0); int tot = 0, bad = 0;
    for (;;) {
      for (int q = 0; q < len; q++) w[q] = al[d[q]];
      if (red(w) == w && (w[0] ^ 32) != w[len - 1]) {
        El x = one(); for (int r = 0; r < 5; r++) for (char c : w) mulel(x, c == 'a' ? a : c == 'b' ? b : c == 'A' ? ai : bi);
        tot++; if (!x.nf.empty()) { bad++; if (bad <= 100000) { printf("   %s^5 =", w.c_str()); for (int g : x.nf) printf(" %d", g); printf("\n"); } }
      }
      int q = len - 1; while (q >= 0 && ++d[q] == 4) d[q--] = 0; if (q < 0) break;
    }
    printf("words of length %d: %d, with a nontrivial fifth power in the last quotient: %d\n", len, tot, bad);
  }
  // ------------------------------------------------------------ the star subgroup in the last quotient
  for (int i = 4; i < argc; i++) if (string(argv[i]).rfind("closure=", 0) == 0) {
    // for each root r of the file: which test words lie in the normal closure of r^5 in the last quotient
    T = 0; PT.assign(G.n + 1, -1); CT.assign(G.n + 1, vector<int>(G.n + 1, -1));
    El a = one(), b = one(); a.nf = {1}; b.nf = {2}; El ai = inverse(a), bi = inverse(b);
    auto ev = [&](const string& w) { El x = one(); for (char c : w) mulel(x, c == 'a' ? a : c == 'b' ? b : c == 'A' ? ai : bi); return x; };
    auto mul = [&](const El& x, const El& y) { El z = x; mulel(z, y); return z; };
    auto pw = [&](const El& x, int k) { El z = one(); for (int q = 0; q < k; q++) mulel(z, x); return z; };
    auto comm = [&](const El& x, const El& y) { return mul(mul(inverse(x), inverse(y)), mul(x, y)); };
    auto lead = [&](const El& x) { int c = 0; while (c < (int)x.nf.size() && x.nf[c] == x.nf[0]) c++; return make_pair(x.nf[0], c); };
    ifstream f(argv[i] + 8); string r; map<string, El> tw; for (auto& [name, w] : test) tw[name] = ev(w);
    // the closures are sorted into classes of equal normal subgroups; the classes start with those of the test words
    vector<string> todo; for (auto& [name, w] : test) todo.push_back("=" + name);
    while (f >> r) todo.push_back(r);
    vector<pair<size_t, El>> classes; vector<string> cname; map<int, long> csize;
    for (const string& r : todo) {
      El gen = r[0] == '=' ? tw[r.substr(1)] : ev(r + r + r + r + r);
      map<int, El> basis; vector<El> q{gen};
      auto sift = [&](El x) { while (!x.nf.empty()) { auto [g, e] = lead(x); auto it = basis.find(g); if (it == basis.end()) break; x = mul(pw(it->second, 5 - e), x); } return x; };
      while (!q.empty()) {
        El x = sift(q.back()); q.pop_back(); if (x.nf.empty()) continue;
        auto [g, e] = lead(x); static const int invs[5] = {0, 1, 3, 2, 4}; x = pw(x, invs[e]);
        q.push_back(pw(x, 5)); q.push_back(comm(x, a)); q.push_back(comm(x, b));
        for (auto& [j, y] : basis) q.push_back(comm(x, y));
        basis[g] = x;
      }
      int cls = -1;
      for (size_t c = 0; c < classes.size(); c++) if (classes[c].first == basis.size() && sift(classes[c].second).nf.empty()) cls = c;
      if (cls < 0) { cls = classes.size(); classes.push_back({basis.size(), gen}); cname.push_back(r); }
      csize[cls]++;
      printf("closure of %s%s: order 5^%zu, class %d (%s); inside:", r.c_str(), r[0] == '=' ? "" : "^5", basis.size(), cls, cname[cls].c_str());
      for (auto& [name, x] : tw) if (sift(x).nf.empty()) {
        printf(" %s", name.c_str());
        if (r[0] != '=' && basis.size() <= 6) {   // is the test word conjugate to a power of the generator? (orbit inside the closure)
          for (int c = 1; c < 5; c++) {
            set<vector<int>> seen; vector<El> orb{pw(gen, c)}; seen.insert(orb[0].nf);
            for (size_t o = 0; o < orb.size(); o++) for (const El* g : {&a, &b}) {
              El y = mul(mul(inverse(*g), orb[o]), *g); if (seen.insert(y.nf).second) orb.push_back(y); }
            if (seen.count(x.nf)) printf(" (conjugate to the %d-th power, orbit %zu)", c, orb.size());
          }
        }
      }
      printf("\n"); fflush(stdout);
    }
    printf("classes of normal closures:");
    for (auto& [c, k] : csize) printf("  %d (%s, 5^%zu): %ld", c, cname[c].c_str(), classes[c].first, k);
    printf("\n");
  }
  bool star = false; for (int i = 4; i < argc; i++) if (string(argv[i]) == "star") star = true;
  if (star) {
    T = 0; PT.assign(G.n + 1, -1); CT.assign(G.n + 1, vector<int>(G.n + 1, -1));
    El a = one(), b = one(); a.nf = {1}; b.nf = {2};
    El ai = inverse(a), bi = inverse(b);
    auto ev = [&](const string& w) { El x = one(); for (char c : w) mulel(x, c == 'a' ? a : c == 'b' ? b : c == 'A' ? ai : bi); return x; };
    auto mul = [&](const El& x, const El& y) { El z = x; mulel(z, y); return z; };
    auto pw = [&](const El& x, int k) { El z = one(); for (int i = 0; i < k; i++) mulel(z, x); return z; };
    auto comm = [&](const El& x, const El& y) { return mul(mul(inverse(x), inverse(y)), mul(x, y)); };
    struct Sub {
      map<int, El> basis; vector<El> normal;      // basis by leading generator, leading exponent 1
    };
    auto lead = [&](const El& x) { int c = 0; while (c < (int)x.nf.size() && x.nf[c] == x.nf[0]) c++; return make_pair(x.nf[0], c); };
    auto sift = [&](const Sub& S, El x) {
      while (!x.nf.empty()) { auto [i, e] = lead(x); auto it = S.basis.find(i); if (it == S.basis.end()) break;
        x = mul(pw(it->second, 5 - e), x); }
      return x; };
    auto insert = [&](Sub& S, El x0) {
      vector<El> q{x0};
      while (!q.empty()) {
        El x = sift(S, q.back()); q.pop_back();
        if (x.nf.empty()) continue;
        auto [i, e] = lead(x); static const int invs[5] = {0, 1, 3, 2, 4};
        x = pw(x, invs[e]);
        q.push_back(pw(x, 5));
        for (auto& [j, y] : S.basis) q.push_back(comm(x, y));
        for (auto& y : S.normal) q.push_back(comm(x, y));
        S.basis[i] = x;
      } };
    // v_j = C^-j b^-j L b^(j-1) C^(j+1),  C = a^-1 b a,  L = a b a^-1
    El Cc = ev("Aba"), Ll = ev("abA"), Ci = inverse(Cc);
    vector<El> v;
    for (int j = 0; j < 5; j++) v.push_back(mul(mul(mul(pw(Ci, j), pw(bi, j)), mul(Ll, pw(b, (j + 4) % 5))), pw(Cc, (j + 1) % 5)));
    { El chk = ev("abABAba"); assert(chk.nf == v[0].nf); }
    Sub Hs; for (auto& x : v) insert(Hs, x);
    vector<Sub> gam(1); gam[0].normal = v;
    for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) insert(gam[0], comm(v[i], v[j]));
    printf("star subgroup H = <v_0..v_4> in the last quotient (order 5^%d): |H| = 5^%zu, lower central ranks: %zu",
           G.n, Hs.basis.size(), Hs.basis.size() - gam[0].basis.size());
    for (int c = 0; c < 8 && !gam[c].basis.empty(); c++) {
      Sub nx; nx.normal = v;
      for (auto& [i, x] : gam[c].basis) for (auto& y : v) insert(nx, comm(x, y));
      printf(" %zu", gam[c].basis.size() - nx.basis.size());
      gam.push_back(nx);
    }
    printf("\n");
    map<string, El> sw = {{"S_1", mul(mul(mul(v[0], v[1]), mul(v[2], v[3])), v[4])},
                          {"S_2 = J2^a", mul(mul(mul(v[0], v[2]), mul(v[4], v[1])), v[3])},
                          {"S_-2 ~ L47", mul(mul(mul(v[0], v[3]), mul(v[1], v[4])), v[2])},
                          {"S_-1", mul(mul(mul(v[0], v[4]), mul(v[3], v[2])), v[1])}};
    { El j2 = ev("A" + test["J2"] + "a"); assert(j2.nf == sw["S_2 = J2^a"].nf); }
    {   // the witness of the character lambda in burnside-star/notes/Characters.md:
        // (b_i, c_i, d_i) = v_0^i (v_1, v_2, v_3) v_0^-i,  delta = b_4^-1 d_0 c_1^-1 c_3 c_0 d_0^-1 b_0 c_4^-1
      auto sym = [&](int which, int i) { return mul(mul(pw(v[0], i), v[which]), inverse(pw(v[0], i))); };
      El d = inverse(sym(1, 4));
      d = mul(d, sym(3, 0)); d = mul(d, inverse(sym(2, 1))); d = mul(d, sym(2, 3)); d = mul(d, sym(2, 0));
      d = mul(d, inverse(sym(3, 0))); d = mul(d, sym(1, 0)); d = mul(d, inverse(sym(2, 4)));
      sw["delta (lambda = 1)"] = d;
      printf("   delta =");
      if (d.nf.empty()) printf(" 1"); for (int g : d.nf) printf(" %d", g);
      printf("\n");
    }
    for (auto& [name, x] : sw) {
      printf("   %s: ", name.c_str());
      if (x.nf.empty()) { printf("1\n"); continue; }
      int c = 0; while (c < (int)gam.size() && sift(gam[c], x).nf.empty()) c++;
      printf("not 1, in gamma_%d(H) and not in gamma_%d(H)\n", c + 1, c + 2);
    }
  }
}
