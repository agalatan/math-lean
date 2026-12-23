// gemini-6135, #767
// Standalone C++17 (optional OpenMP) verifier for:
//   Part 1: J_1 vs J_2 mirror automorphism tau_b, Gamma_16 orientation quotient ker(chi) (8x) &
//           <theta> (2x), cyclic critical exponent mu_cyc(J_1) = mu_cyc(J_2) = 2, J_1 peak 50/49
//           replay, and J_2 peak >= 55 (shears) / >= 56 (fixed) + live zero-drop mirror check.
//   Part 2: Dynamic-degree restricted-Lyndon Magnus verification of |Q_14(G_5)| = |Q_15(G_5)|
//           (= |Q_16(G_5)| under --deep) = 5^56 (d15 = d16 = 0) with cubic log(1+u) = u+2u^2+2u^3,
//           (ABBabb)^5 = (ABaBAbaB)^5 in (ker pi)^5, and 0 / 1,711 (6, 6) two-class hits.
//   Part 3: All-prime (ell != 5) elimination of Class-7 (Q_7 = R(2,5)/gamma_8, |Q_7| = 5^18)
//           affine actions of G_5 across all degrees d in {125, 625, 3125} (15,296 + 4 all-prime
//           G_5-good 16-slot arrays; Central points 0 & 3 incl. the unique 3-pair 750x750 orbit
//           and direct H^1(G_3, V_3125) = 0 in default mode; all 11 central points = 4,254 + 1 =
//           4,255 / 4,255 orbits under --deep).

#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif

#include "../../burnside-infinity/positive/Checks/HWW.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

namespace {

static const string kJ1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
static const string kJ2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";

// ============================================================================
// PART 1: Mirror Automorphism, Gamma_16 Quotient Peak BFS, and Zero-Drop Check
// ============================================================================
namespace Part1 {

const string kAlph = "abAB";
inline char inv_c(char c) { return char(c ^ 32); }

string inv_w(const string& w) {
  string r(w.size(), ' ');
  for (size_t i = 0; i < w.size(); ++i) r[w.size() - 1 - i] = inv_c(w[i]);
  return r;
}

string reduce_w(const string& w) {
  string v;
  v.reserve(w.size());
  for (char c : w) {
    if (!v.empty() && v.back() == inv_c(c)) v.pop_back();
    else v.push_back(c);
  }
  return v;
}

string cyclic_w(const string& w) {
  int i = 0, n = (int)w.size();
  while (i < n - i && w[i] == inv_c(w[n - 1 - i])) ++i;
  return w.substr(i, n - 2 * i);
}

string canonical_rot(const string& s) {
  int n = (int)s.size();
  if (n <= 1) return s;
  string ss = s + s;
  vector<int> f(2 * n, -1);
  int k = 0;
  for (int j = 1; j < 2 * n; ++j) {
    char sj = ss[j];
    int i = f[j - k - 1];
    while (i != -1 && sj != ss[k + i + 1]) {
      if (sj < ss[k + i + 1]) k = j - i - 1;
      i = f[i];
    }
    if (sj != ss[k + i + 1]) {
      if (sj < ss[k]) k = j;
      f[j - k] = -1;
    } else {
      f[j - k] = i + 1;
    }
  }
  return ss.substr(k, n);
}

string apply_tau_b(string s) {
  for (char& c : s) if (c == 'b' || c == 'B') c ^= 32;
  return s;
}

string apply_theta(const string& s) { return apply_tau_b(inv_w(s)); }

string apply_S(string s) {
  for (char& c : s) {
    if (c == 'a') c = 'b';
    else if (c == 'A') c = 'B';
    else if (c == 'b') c = 'A';
    else c = 'a';
  }
  return s;
}

string canon_theta(const string& v) {
  string c1 = canonical_rot(v);
  string c2 = canonical_rot(apply_theta(c1));
  return min(c1, c2);
}

string canon_kerchi(const string& v) {
  string cur = v;
  string best = canonical_rot(cur);
  string th = canonical_rot(apply_theta(cur));
  if (th < best) best = th;
  for (int j = 0; j < 3; ++j) {
    cur = apply_S(cur);
    string cr = canonical_rot(cur);
    if (cr < best) best = cr;
    string ct = canonical_rot(apply_theta(cur));
    if (ct < best) best = ct;
  }
  return best;
}

const vector<string>& spell_cached(int k) {
  static vector<vector<string>> cache(16);
  static bool init = false;
  if (!init) {
    cache[0] = {""};
    for (int len = 1; len <= 15; ++len)
      for (const string& s : cache[len - 1])
        for (char c : kAlph)
          if (s.empty() || s.back() != inv_c(c)) cache[len].push_back(s + c);
    init = true;
  }
  return cache.at(k);
}

template <class Emit>
void neighbors(const string& w, int budget, Emit emit) {
  int n = (int)w.size();
  string z = w + w;
  for (int p = 1; 5 * p <= budget; ++p) {
    for (const string& s : spell_cached(p)) {
      if (s.front() == inv_c(s.back())) continue;
      string s5 = s + s + s + s + s;
      for (int k = 1; 5 * p + 2 * k <= budget; ++k) {
        for (const string& g : spell_cached(k)) {
          if (g.back() == inv_c(s.front()) || s.back() == g.back()) continue;
          string u = g + s5 + inv_w(g);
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
        string v = cyclic_w(reduce_w(inv_w(power.substr(k)) + z.substr(i + k, n - k)));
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

string shear_w(const string& v, char x, char y) {
  string t;
  t.reserve(v.size() + 16);
  for (char c : v) {
    if (c == x) { t += x; t += y; }
    else if (c == inv_c(x)) { t += inv_c(y); t += inv_c(x); }
    else t += c;
  }
  return cyclic_w(reduce_w(t));
}

struct SearchRes {
  size_t orbits = 0;
  size_t at42 = 0;
  bool dropped = false;
  bool mirror_hit = false;
};

SearchRes run_quotient_search(const string& label, const string& w, int cap, bool shears, bool check_mirror) {
  auto t0 = chrono::steady_clock::now();
  unordered_set<string> seen;
  vector<const string*> queue;
  map<int, size_t> sizes;
  bool dropped = false;
  bool mirror_hit = false;

  auto canon = [&](const string& v) { return shears ? canon_kerchi(v) : canon_theta(v); };
  auto visit = [&](const string& v) {
    if ((int)v.size() < 42) { dropped = true; return; }
    if ((int)v.size() > cap) return;
    string cv = canon(v);
    auto [it, ok] = seen.insert(std::move(cv));
    if (ok) {
      queue.push_back(&*it);
      ++sizes[(int)it->size()];
    }
  };

  visit(w);
  for (size_t j = 0; j < queue.size() && !dropped; ++j) {
    const string& v = *queue[j];
    if (check_mirror && !shears) {
      string mkey = canon_theta(apply_tau_b(v));
      if (seen.count(mkey)) mirror_hit = true;
    }
    if (shears) {
      for (char x : kAlph)
        for (char y : kAlph) {
          if (y == x || y == inv_c(x)) continue;
          string t = shear_w(v, x, y);
          if ((int)t.size() <= cap) visit(t);
        }
    }
    neighbors(v, cap - (int)v.size(), visit);
  }
  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "  [" << label << " " << (shears ? "shears/ker(chi)" : "fixed/<theta>")
       << " cap=" << cap << "] orbits=" << queue.size() << " at42=" << sizes[42]
       << " dropped=" << dropped << " mirror_hit=" << mirror_hit << " (" << sec << "s)\n" << flush;
  return {queue.size(), sizes[42], dropped, mirror_hit};
}

void run(bool deep) {
  cout << "=== PART 1: Mirror Automorphism, Gamma_16 Peak Quotient, and Zero-Drop Audit ===\n" << flush;
  assert(kJ1.size() == 42 && kJ2.size() == 42);
  assert(cyclic_w(reduce_w(kJ1)) == kJ1 && cyclic_w(reduce_w(kJ2)) == kJ2);

  // [1A] Exact mirror and theta rotation identities matching Lean Module 17:
  string tau_j2 = apply_tau_b(kJ2);
  string rot31_tau = tau_j2.substr(31) + tau_j2.substr(0, 31);
  assert(rot31_tau == inv_w(kJ2));
  string th_j2 = apply_theta(kJ2);
  string rot11_th = th_j2.substr(11) + th_j2.substr(0, 11);
  assert(rot11_th == kJ2);

  // Cyclic critical exponent == 2.0 on both J_1 and J_2 across all proper periods p = 1..41:
  for (const string& w : {kJ1, kJ2}) {
    string www = w + w + w;
    bool has_sq = false;
    for (int p = 1; p < 42; ++p) {
      for (int off = 0; off < 42; ++off) {
        if (p == 1 && www[off] == www[off + 1]) has_sq = true;
        bool run2p1 = true;
        for (int i = 0; i < p + 1; ++i)
          if (www[off + i] != www[off + p + i]) { run2p1 = false; break; }
        assert(!run2p1);
      }
    }
    assert(has_sq);
  }
  cout << "  [1A] Verified rot_31(tau_b(J_2)) == J_2^-1, rot_11(theta(J_2)) == J_2, and mu_cyc(J_1) = mu_cyc(J_2) = 2!\n" << flush;

  // [1B] Calibrate J_1 sharp peak thresholds (50 fixed, 49 shears) and J_2 lower bounds:
  auto j1_f49 = run_quotient_search("J1", kJ1, 49, false, false);
  assert(!j1_f49.dropped && j1_f49.at42 == 1);
  auto j1_f50 = run_quotient_search("J1", kJ1, 50, false, false);
  assert(j1_f50.dropped);

  auto j1_s48 = run_quotient_search("J1", kJ1, 48, true, false);
  assert(!j1_s48.dropped && j1_s48.at42 == 1);
  auto j1_s49 = run_quotient_search("J1", kJ1, 49, true, false);
  assert(j1_s49.dropped);

  auto j2_s50 = run_quotient_search("J2", kJ2, 50, true, false);
  assert(!j2_s50.dropped && j2_s50.orbits == 23330 && j2_s50.at42 == 1);
  auto j2_s51 = run_quotient_search("J2", kJ2, 51, true, false);
  assert(!j2_s51.dropped && j2_s51.orbits == 68101 && j2_s51.at42 == 1);

  auto j2_f52 = run_quotient_search("J2", kJ2, 52, false, true);
  assert(!j2_f52.dropped && !j2_f52.mirror_hit && j2_f52.orbits == 181043 && j2_f52.at42 == 1);

  if (deep) {
    auto j2_s52 = run_quotient_search("J2", kJ2, 52, true, false);
    assert(!j2_s52.dropped && j2_s52.orbits == 195772 && j2_s52.at42 == 1);
    auto j2_s53 = run_quotient_search("J2", kJ2, 53, true, false);
    assert(!j2_s53.dropped && j2_s53.orbits == 550268 && j2_s53.at42 == 1);
    auto j2_s54 = run_quotient_search("J2", kJ2, 54, true, false);
    assert(!j2_s54.dropped && j2_s54.orbits == 1521289 && j2_s54.at42 == 1);

    auto j2_f53 = run_quotient_search("J2", kJ2, 53, false, true);
    assert(!j2_f53.dropped && !j2_f53.mirror_hit && j2_f53.orbits == 506186 && j2_f53.at42 == 1);
    auto j2_f54 = run_quotient_search("J2", kJ2, 54, false, true);
    assert(!j2_f54.dropped && !j2_f54.mirror_hit && j2_f54.orbits == 1391806 && j2_f54.at42 == 1);
    auto j2_f55 = run_quotient_search("J2", kJ2, 55, false, true);
    assert(!j2_f55.dropped && !j2_f55.mirror_hit && j2_f55.orbits == 3775376 && j2_f55.at42 == 1);
  }
}

} // namespace Part1

// ============================================================================
// PART 2: Dynamic-Degree Restricted-Lyndon Magnus Q_14 = Q_15 = Q_16 (5^56)
// ============================================================================
namespace Part2 {

const int kRec[5] = {0, 1, 3, 2, 4};

struct DynMagnus {
  int deg_n;
  int N;
  vector<int> len;
  vector<int> coords;
  int nc = 0;

  struct Elt {
    vector<uint8_t> a;
    explicit Elt(int N_ = 0) : a(N_, 0) {}
    int f() const {
      int sz = (int)a.size(), i = 2;
      while (i < sz && !a[i]) ++i;
      return i;
    }
  };

  Elt A, B;

  explicit DynMagnus(int n_) : deg_n(n_), N(2 << n_), len(N, 0), A(N), B(N) {
    len[0] = 100;
    for (int i = 1; i < N; ++i) len[i] = 31 - __builtin_clz((unsigned)i);
    A.a[2] = 1; B.a[3] = 1;
    auto lyndon = [](const string& s) {
      for (size_t i = 1; i < s.size(); ++i) if (s >= s.substr(i)) return false;
      return true;
    };
    for (int i = 2; i < N; ++i) {
      string w;
      w.reserve(len[i]);
      for (int j = len[i] - 1; j >= 0; --j) w += ((i >> j) & 1) ? 'b' : 'a';
      bool ord = lyndon(w), fifth = false;
      if (w.size() % 5 == 0) {
        string v = w.substr(0, w.size() / 5);
        if (!v.empty() && w == v + v + v + v + v) fifth = lyndon(v);
      }
      if (!ord && !fifth) continue;
      if (len[i] >= 5) coords.push_back(i);
    }
    nc = (int)coords.size();
  }

  int wt(const Elt& x) const {
    int fi = x.f();
    return len[fi < N ? fi : 0];
  }

  Elt mul(const Elt& x, const Elt& y) const {
    Elt r(N);
    int m = y.f();
    vector<uint16_t> d(N, 0);
    for (int i = 2; i < N; ++i) d[i] = x.a[i] + y.a[i];
    int ym_len = len[m < N ? m : 0];
    for (int i = x.f(); i < N && len[i] + ym_len <= deg_n; ++i) if (x.a[i]) {
      int end = N >> len[i];
      uint16_t xi = x.a[i];
      for (int j = m; j < end; ++j) if (y.a[j]) d[((i - 1) << len[j]) + j] += xi * y.a[j];
    }
    for (int j = 2; j < N; ++j) r.a[j] = uint8_t(d[j] % 5);
    return r;
  }

  Elt dotp(const Elt& x, const Elt& y) const {
    Elt r(N);
    int m = y.f();
    vector<uint16_t> d(N, 0);
    int ym_len = len[m < N ? m : 0];
    for (int i = x.f(); i < N && len[i] + ym_len <= deg_n; ++i) if (x.a[i]) {
      int end = N >> len[i];
      uint16_t xi = x.a[i];
      for (int j = m; j < end; ++j) if (y.a[j]) d[((i - 1) << len[j]) + j] += xi * y.a[j];
    }
    for (int j = 2; j < N; ++j) r.a[j] = uint8_t(d[j] % 5);
    return r;
  }

  Elt inv(const Elt& x) const {
    Elt y(N);
    for (int i = x.f(); i < N; ++i) {
      int v = x.a[i];
      for (int k = 1; k < len[i]; ++k) v += x.a[i >> k] * y.a[(i & ((1 << k) - 1)) + (1 << k)];
      y.a[i] = uint8_t((5 - v % 5) % 5);
    }
    return y;
  }

  Elt pw(Elt x, int k) const {
    if (k < 0) return pw(inv(x), -k);
    Elt y(N);
    for (; k; k >>= 1) { if (k & 1) y = mul(y, x); if (k > 1) x = mul(x, x); }
    return y;
  }

  Elt ad_conj(const Elt& g, const Elt& y) const { return mul(mul(g, y), inv(g)); }

  Elt spell(const string& s) const {
    Elt z(N);
    Elt iA = inv(A), iB = inv(B);
    for (char c : s) z = mul(z, c == 'a' ? A : c == 'b' ? B : c == 'A' ? iA : iB);
    return z;
  }

  // Exact truncated logarithm in char 5 for wt(z) >= 5 (valid through deg_n <= 19):
  // log(1 + z) = z - z^2/2 + z^3/3 = z + 2 z^2 + 2 z^3 (mod 5).
  Elt logarithm(Elt z) const {
    int w = wt(z);
    assert(w >= 5);
    Elt t2 = dotp(z, z);
    Elt t3 = (w * 3 <= deg_n) ? dotp(t2, z) : Elt(N);
    for (int j = 2; j < N; ++j) z.a[j] = uint8_t((z.a[j] + 2 * t2.a[j] + 2 * t3.a[j]) % 5);
    return z;
  }

  Elt delta(const Elt& l, int bit) const {
    Elt out(N);
    for (int j = 2; j < N; ++j) {
      int half = 1 << (len[j] - 1);
      int v = (int(bool(j & half)) == bit) ? l.a[(j & (half - 1)) + half] : 0;
      if ((j & 1) == bit) v -= l.a[j >> 1] + out.a[j >> 1];
      out.a[j] = uint8_t((v + 10) % 5);
    }
    return out;
  }

  vector<uint8_t> project(const Elt& z) const {
    vector<uint8_t> r(nc);
    for (int k = 0; k < nc; ++k) r[k] = z.a[coords[k]];
    return r;
  }
};

struct F5Basis {
  int F;
  vector<vector<uint8_t>> b;
  int rk = 0;
  explicit F5Basis(int F_) : F(F_), b(F_) {}
  bool add(vector<uint8_t> r, bool ins = true) {
    for (int j = 0; j < F; ++j) if (r[j]) {
      int t = r[j];
      if (b[j].empty()) {
        if (!ins) return true;
        int invt = kRec[t];
        for (int l = j; l < F; ++l) r[l] = uint8_t((r[l] * invt) % 5);
        b[j] = std::move(r);
        ++rk;
        return true;
      }
      t = 5 - t;
      const auto& v = b[j];
      for (int l = j; l < F; ++l) r[l] = uint8_t((r[l] + v[l] * t) % 5);
    }
    return false;
  }
  bool contains(vector<uint8_t> r) const {
    for (int j = 0; j < F; ++j) if (r[j]) {
      if (b[j].empty()) return false;
      int t = 5 - r[j];
      const auto& v = b[j];
      for (int l = j; l < F; ++l) r[l] = uint8_t((r[l] + v[l] * t) % 5);
    }
    return true;
  }
};

void verify_degree(int deg_n) {
  auto t0 = chrono::steady_clock::now();
  DynMagnus M(deg_n);
  F5Basis q(M.nc);

  function<void(const DynMagnus::Elt&)> impose = [&](const DynMagnus::Elt& l) {
    if (!q.add(M.project(l), true)) return;
    if (M.wt(l) < deg_n) {
      impose(M.delta(l, 0));
      impose(M.delta(l, 1));
    }
  };
  function<void(const string&)> shortLaws = [&](const string& s) {
    if (!s.empty() && (s.front() ^ 32) != s.back()) {
      string invs(s.size(), ' ');
      for (size_t i = 0; i < s.size(); ++i) invs[s.size() - 1 - i] = char(s[i] ^ 32);
      bool least = true;
      for (const string& u : {s, invs})
        for (size_t j = 0; j < u.size(); ++j)
          if ((u + u).substr(j, u.size()) < s) least = false;
      if (least) impose(M.logarithm(M.pw(M.spell(s), 5)));
    }
    if (s.size() < 5)
      for (char c : string("abAB"))
        if (s.empty() || (s.back() ^ 32) != c) shortLaws(s + c);
  };
  shortLaws("");

  int F = M.nc - q.rk;
  int log_ord = F + 8;
  vector<int> free_cols;
  int deg_hist[20]{};
  for (int j = 0; j < M.nc; ++j) if (q.b[j].empty()) {
    free_cols.push_back(j);
    deg_hist[M.len[M.coords[j]]]++;
  }
  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "  [Q_" << deg_n << "(G_5)] nc=" << M.nc << " free=" << F
       << " log_5|Q_" << deg_n << "|=" << log_ord;
  for (int d = 14; d <= deg_n; ++d) cout << " d" << d << "=" << deg_hist[d];
  cout << " (" << sec << "s)\n" << flush;

  assert(F == 48 && log_ord == 56);
  assert(deg_hist[14] == 4);
  if (deg_n >= 15) assert(deg_hist[15] == 0);
  if (deg_n >= 16) assert(deg_hist[16] == 0);

  if (deg_n == 14) {
    auto proj48 = [&](const DynMagnus::Elt& z) {
      auto r = M.project(z);
      for (int j = 0; j < M.nc; ++j) if (r[j] && !q.b[j].empty()) {
        int t = 5 - r[j];
        const auto& v = q.b[j];
        for (int l = j; l < M.nc; ++l) r[l] = uint8_t((r[l] + v[l] * t) % 5);
      }
      vector<uint8_t> out(48);
      for (int k = 0; k < 48; ++k) out[k] = r[free_cols[k]];
      return out;
    };
    auto pLog = [&](const string& s) { return M.logarithm(M.pw(M.spell(s), 5)); };
    auto vj2 = proj48(M.logarithm(M.spell(kJ2)));
    auto y6 = pLog("ABBabb");
    auto y8 = pLog("ABaBAbaB");
    auto x7 = pLog("AAbbaBB");
    assert(proj48(y6) == proj48(y8));

    // Verify 6-cell equality J_2 = C_{bba} X + C_{bb} X - C_{BB} X - C_{Babba} X + 2*(ABBabb)^5 in Q(G_5)!
    vector<uint8_t> rhs(48, 0);
    auto addSc = [&](const vector<uint8_t>& v, int sc) {
      for (int k = 0; k < 48; ++k) rhs[k] = uint8_t((rhs[k] + sc * v[k]) % 5);
    };
    addSc(proj48(M.ad_conj(M.spell("bba"), x7)), 1);
    addSc(proj48(M.ad_conj(M.spell("bb"), x7)), 1);
    addSc(proj48(M.ad_conj(M.spell("BB"), x7)), 4);
    addSc(proj48(M.ad_conj(M.spell("Babba"), x7)), 4);
    addSc(proj48(y6), 2);
    assert(rhs == vj2);

    // Exhaust all 58 primitive length-6 roots (1,711 pairs): 0 two-class hits!
    vector<string> prim6;
    function<void(string)> gen6 = [&](string cur) {
      if (cur.size() == 6) {
        if ((cur.front() ^ 32) == cur.back()) return;
        string ss = cur + cur;
        if (ss.find(cur, 1) != 6) return;
        string invs(6, ' ');
        for (int i = 0; i < 6; ++i) invs[5 - i] = char(cur[i] ^ 32);
        string ii = invs + invs;
        for (int j = 0; j < 6; ++j)
          if (ss.compare(j, 6, cur) < 0 || ii.compare(j, 6, cur) < 0) return;
        prim6.push_back(cur);
        return;
      }
      for (char c : string("ABab")) {
        if (!cur.empty() && (cur.back() ^ 32) == c) continue;
        gen6(cur + c);
      }
    };
    gen6("");
    assert(prim6.size() == 58);

    function<void(F5Basis&, const DynMagnus::Elt&)> imp48 = [&](F5Basis& sb, const DynMagnus::Elt& l) {
      if (!sb.add(proj48(l), true)) return;
      if (M.wt(l) < 14) { imp48(sb, M.delta(l, 0)); imp48(sb, M.delta(l, 1)); }
    };
    vector<F5Basis> cl6;
    for (const string& u : prim6) {
      F5Basis sb(48);
      imp48(sb, pLog(u));
      cl6.push_back(std::move(sb));
    }
    int hits66 = 0;
    for (size_t i = 0; i < cl6.size(); ++i)
      for (size_t j = i; j < cl6.size(); ++j) {
        F5Basis comb = cl6[i];
        for (const auto& r : cl6[j].b) if (!r.empty()) comb.add(r, true);
        if (comb.contains(vj2)) ++hits66;
      }
    assert(hits66 == 0);
    cout << "  [2A] Verified (ABBabb)^5 == (ABaBAbaB)^5 in Q(G_5), 6-cell (6,7) identity, and 0 / 1,711 (6,6) 2-class hits!\n" << flush;
  }
}

void run(bool deep) {
  cout << "=== PART 2: Pro-5 Stabilization |Q_14(G_5)| = |Q_15(G_5)| = |Q_16(G_5)| = 5^56 ===\n" << flush;
  verify_degree(14);
  verify_degree(15);
  if (deep) verify_degree(16);
}

} // namespace Part2

// ============================================================================
// PART 3: Complete All-Prime (ell != 5) Class-7 Affine Obstruction Elimination
// ============================================================================
namespace Part3 {

struct UBig {
  vector<uint32_t> d;
  UBig(uint64_t v = 0) {
    if (v) { d.push_back((uint32_t)v); if (v >> 32) d.push_back((uint32_t)(v >> 32)); }
  }
  void trim() { while (!d.empty() && d.back() == 0) d.pop_back(); }
  bool is_zero() const { return d.empty(); }
  bool is_one() const { return d.size() == 1 && d[0] == 1; }
};

int cmp_ubig(const UBig& a, const UBig& b) {
  if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
  for (int i = (int)a.d.size() - 1; i >= 0; --i)
    if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
  return 0;
}

UBig add_ubig(const UBig& a, const UBig& b) {
  UBig r; size_t n = max(a.d.size(), b.d.size()); r.d.resize(n, 0);
  uint64_t c = 0;
  for (size_t i = 0; i < n; ++i) {
    uint64_t s = c + (i < a.d.size() ? a.d[i] : 0ULL) + (i < b.d.size() ? b.d[i] : 0ULL);
    r.d[i] = (uint32_t)s; c = s >> 32;
  }
  if (c) r.d.push_back((uint32_t)c);
  return r;
}

UBig sub_ubig(const UBig& a, const UBig& b) {
  UBig r; r.d.resize(a.d.size(), 0);
  int64_t c = 0;
  for (size_t i = 0; i < a.d.size(); ++i) {
    int64_t s = (int64_t)a.d[i] - (i < b.d.size() ? (int64_t)b.d[i] : 0LL) - c;
    if (s < 0) { s += (1LL << 32); c = 1; } else c = 0;
    r.d[i] = (uint32_t)s;
  }
  r.trim(); return r;
}

UBig mul_ubig_u32(const UBig& a, uint32_t m) {
  if (!m || a.is_zero()) return UBig(0);
  UBig r; r.d.resize(a.d.size(), 0);
  uint64_t c = 0;
  for (size_t i = 0; i < a.d.size(); ++i) {
    uint64_t p = (uint64_t)a.d[i] * m + c;
    r.d[i] = (uint32_t)p; c = p >> 32;
  }
  if (c) r.d.push_back((uint32_t)c);
  return r;
}

UBig mul_ubig(const UBig& a, const UBig& b) {
  if (a.is_zero() || b.is_zero()) return UBig(0);
  UBig r; r.d.assign(a.d.size() + b.d.size(), 0);
  for (size_t i = 0; i < a.d.size(); ++i) {
    uint64_t c = 0;
    for (size_t j = 0; j < b.d.size(); ++j) {
      uint64_t cur = r.d[i + j] + (uint64_t)a.d[i] * b.d[j] + c;
      r.d[i + j] = (uint32_t)cur; c = cur >> 32;
    }
    r.d[i + b.d.size()] += (uint32_t)c;
  }
  r.trim(); return r;
}

uint32_t mod_ubig_u32(const UBig& a, uint32_t m) {
  uint64_t rem = 0;
  for (int i = (int)a.d.size() - 1; i >= 0; --i) rem = ((rem << 32) | a.d[i]) % m;
  return (uint32_t)rem;
}

UBig div_ubig_u32(const UBig& a, uint32_t m) {
  UBig q; q.d.resize(a.d.size(), 0);
  uint64_t rem = 0;
  for (int i = (int)a.d.size() - 1; i >= 0; --i) {
    uint64_t cur = (rem << 32) | a.d[i];
    q.d[i] = (uint32_t)(cur / m); rem = cur % m;
  }
  q.trim(); return q;
}

UBig mod_ubig(UBig a, const UBig& b) {
  assert(!b.is_zero());
  if (cmp_ubig(a, b) < 0) return a;
  int abits = ((int)a.d.size() - 1) * 32 + (32 - __builtin_clz(a.d.back()));
  int bbits = ((int)b.d.size() - 1) * 32 + (32 - __builtin_clz(b.d.back()));
  int shift = abits - bbits;
  UBig bs;
  bs.d.assign(shift / 32, 0);
  uint32_t rem_sh = shift % 32;
  uint64_t carry = 0;
  for (uint32_t x : b.d) {
    uint64_t v = ((uint64_t)x << rem_sh) | carry;
    bs.d.push_back((uint32_t)v);
    carry = (rem_sh == 0) ? 0 : (x >> (32 - rem_sh));
  }
  if (carry) bs.d.push_back((uint32_t)carry);
  auto shr1 = [](UBig& u) {
    uint32_t c = 0;
    for (int i = (int)u.d.size() - 1; i >= 0; --i) {
      uint32_t nc = u.d[i] & 1;
      u.d[i] = (u.d[i] >> 1) | (c << 31);
      c = nc;
    }
    u.trim();
  };
  for (int s = shift; s >= 0; --s) {
    if (cmp_ubig(a, bs) >= 0) a = sub_ubig(a, bs);
    if (s > 0) shr1(bs);
  }
  return a;
}

UBig gcd_ubig(UBig a, UBig b) {
  while (!b.is_zero()) { UBig r = mod_ubig(std::move(a), b); a = std::move(b); b = std::move(r); }
  return a;
}

UBig strip5(UBig a) {
  if (a.is_zero()) return a;
  while (mod_ubig_u32(a, 5) == 0) a = div_ubig_u32(a, 5);
  return a;
}

struct SBig {
  int sign = 1;
  UBig m;
  SBig(int64_t v = 0) {
    if (v < 0) { sign = -1; m = UBig((uint64_t)(-v)); }
    else { sign = 1; m = UBig((uint64_t)v); }
  }
};

SBig add_sbig(const SBig& a, const SBig& b) {
  SBig r;
  if (a.sign == b.sign) { r.sign = a.sign; r.m = add_ubig(a.m, b.m); }
  else {
    int c = cmp_ubig(a.m, b.m);
    if (c >= 0) { r.sign = c == 0 ? 1 : a.sign; r.m = sub_ubig(a.m, b.m); }
    else { r.sign = b.sign; r.m = sub_ubig(b.m, a.m); }
  }
  if (r.m.is_zero()) r.sign = 1;
  return r;
}

SBig sub_sbig(const SBig& a, const SBig& b) {
  SBig nb = b; if (!nb.m.is_zero()) nb.sign = -nb.sign;
  return add_sbig(a, nb);
}

SBig mul_sbig(const SBig& a, const SBig& b) {
  SBig r; r.m = mul_ubig(a.m, b.m);
  r.sign = r.m.is_zero() ? 1 : (a.sign * b.sign);
  return r;
}

UBig norm_z5(const array<SBig, 4>& c) {
  SBig M[4][4];
  for (int col = 0; col < 4; ++col) {
    array<SBig, 5> p;
    for (int i = 0; i < 4; ++i) p[(i + col) % 5] = c[i];
    for (int r = 0; r < 4; ++r) M[r][col] = sub_sbig(p[r], p[4]);
  }
  SBig det(0);
  for (int i0 = 0; i0 < 4; ++i0)
    for (int i1 = 0; i1 < 4; ++i1) if (i1 != i0)
      for (int i2 = 0; i2 < 4; ++i2) if (i2 != i0 && i2 != i1) {
        int i3 = 6 - i0 - i1 - i2;
        int p[4] = {i0, i1, i2, i3}, inv = 0;
        for (int a = 0; a < 4; ++a) for (int b = a + 1; b < 4; ++b) if (p[a] > p[b]) ++inv;
        SBig prod = mul_sbig(mul_sbig(M[0][i0], M[1][i1]), mul_sbig(M[2][i2], M[3][i3]));
        if (inv & 1) det = sub_sbig(det, prod);
        else det = add_sbig(det, prod);
      }
  assert(det.sign == 1);
  return det.m;
}

uint64_t mpow64(uint64_t a, uint64_t e, uint64_t mod) {
  uint64_t r = 1; a %= mod;
  while (e > 0) {
    if (e & 1) r = uint64_t((__uint128_t)r * a % mod);
    a = uint64_t((__uint128_t)a * a % mod);
    e >>= 1;
  }
  return r;
}

bool is_prime_u32(uint32_t n) {
  if (n < 2) return false;
  for (uint32_t p : {2u, 3u, 5u, 7u, 11u, 13u, 17u, 19u, 23u, 29u, 31u, 37u}) {
    if (n == p) return true;
    if (n % p == 0) return false;
  }
  uint32_t d = n - 1, s = 0;
  while ((d & 1) == 0) { d >>= 1; ++s; }
  for (uint64_t a : {2ULL, 7ULL, 61ULL}) {
    uint64_t x = mpow64(a, d, n);
    if (x == 1 || x == n - 1) continue;
    bool ok = false;
    for (uint32_t r = 1; r < s; ++r) {
      x = x * x % n;
      if (x == n - 1) { ok = true; break; }
    }
    if (!ok) return false;
  }
  return true;
}

struct SplitPrime {
  uint32_t p;
  uint32_t inv5;
  uint32_t z[5];
};

vector<SplitPrime> build_split_primes(int count) {
  vector<SplitPrime> out;
  for (uint32_t cand = 1000000021u; (int)out.size() < count; cand += 10) {
    if (cand % 5 != 1 || !is_prime_u32(cand)) continue;
    SplitPrime sp{}; sp.p = cand;
    sp.inv5 = (uint32_t)mpow64(5, cand - 2, cand);
    uint32_t z1 = 1;
    for (uint32_t g = 2; ; ++g) {
      uint32_t r = (uint32_t)mpow64(g, (cand - 1) / 5, cand);
      if (r != 1) { z1 = r; break; }
    }
    sp.z[0] = 1;
    for (int j = 1; j <= 4; ++j) sp.z[j] = uint32_t((uint64_t)sp.z[j - 1] * z1 % cand);
    assert((uint64_t)sp.z[4] * z1 % cand == 1);
    out.push_back(sp);
  }
  return out;
}

SBig crt_signed(const vector<SplitPrime>& primes, int K, const vector<uint32_t>& res) {
  vector<uint32_t> g(K, 0);
  for (int i = 0; i < K; ++i) {
    uint64_t cur = res[i];
    uint32_t pi = primes[i].p;
    if (i == 0) g[0] = (uint32_t)cur;
    else {
      uint64_t acc = g[0] % pi, prod = 1;
      for (int j = 1; j < i; ++j) {
        prod = prod * primes[j - 1].p % pi;
        acc = (acc + g[j] * prod) % pi;
      }
      prod = prod * primes[i - 1].p % pi;
      uint64_t diff = (cur + pi - acc) % pi;
      g[i] = uint32_t(diff * mpow64(prod, pi - 2, pi) % pi);
    }
  }
  UBig X(0), P(1);
  for (int i = 0; i < K; ++i) {
    if (g[i]) X = add_ubig(X, mul_ubig_u32(P, g[i]));
    P = mul_ubig_u32(P, primes[i].p);
  }
  UBig X2 = mul_ubig_u32(X, 2);
  SBig out;
  if (cmp_ubig(X2, P) > 0) { out.sign = -1; out.m = sub_ubig(P, X); }
  else { out.sign = 1; out.m = std::move(X); }
  if (out.m.is_zero()) out.sign = 1;
  return out;
}

struct SpTerm { uint16_t col; int8_t sgn; uint8_t exp; };
struct SpRow { uint8_t len = 0; SpTerm t[12]; };

uint32_t det_mod_p(int N, const vector<SpRow>& rows, const vector<int>& sel,
                   uint32_t p, const uint32_t zpow[5]) {
  const uint64_t P2 = (uint64_t)p * p;
  const uint64_t LIMIT = UINT64_MAX - 2 * P2;
  vector<uint64_t> M((size_t)N * N, 0);
  for (int r = 0; r < N; ++r) {
    const SpRow& sr = rows[sel[r]];
    uint64_t* mr = &M[(size_t)r * N];
    for (int k = 0; k < sr.len; ++k) {
      uint32_t v = zpow[sr.t[k].exp];
      uint32_t cur = (uint32_t)mr[sr.t[k].col];
      mr[sr.t[k].col] = (sr.t[k].sgn > 0) ? (cur + v) % p : (cur + p - v) % p;
    }
  }
  uint64_t det = 1;
  int swaps = 0;
  for (int i = 0; i < N; ++i) {
    int piv = -1;
    for (int r = i; r < N; ++r) {
      M[(size_t)r * N + i] %= p;
      if (M[(size_t)r * N + i] != 0) { piv = r; break; }
    }
    if (piv == -1) return 0;
    if (piv != i) {
      swaps ^= 1;
      for (int c = i; c < N; ++c) swap(M[(size_t)i * N + c], M[(size_t)piv * N + c]);
    }
    uint64_t pv = M[(size_t)i * N + i] % p;
    det = det * pv % p;
    uint64_t inv_pv = mpow64(pv, p - 2, p);
    uint64_t* ri = &M[(size_t)i * N];
    for (int c = i + 1; c < N; ++c) ri[c] = (ri[c] % p) * inv_pv % p;
    for (int r = i + 1; r < N; ++r) {
      uint64_t* rr = &M[(size_t)r * N];
      uint64_t f = rr[i] % p;
      if (!f) continue;
      uint64_t neg_f = p - f;
      for (int c = i + 1; c < N; ++c) {
        uint64_t v = rr[c] + neg_f * ri[c];
        if (v > LIMIT) v %= p;
        rr[c] = v;
      }
    }
  }
  if ((swaps & 1) && det != 0) det = p - det;
  return (uint32_t)det;
}

UBig minor_norm_stripped(int N, const vector<SpRow>& rows, const vector<int>& sel,
                         const vector<SplitPrime>& primes, int K) {
  vector<uint32_t> c_mod[4];
  for (int i = 0; i < 4; ++i) c_mod[i].resize(K);
  for (int pi = 0; pi < K; ++pi) {
    const SplitPrime& sp = primes[pi];
    uint32_t p = sp.p, dval[5]{};
    for (int j = 1; j <= 4; ++j) {
      uint32_t zp[5] = {1, sp.z[j], sp.z[(2 * j) % 5], sp.z[(3 * j) % 5], sp.z[(4 * j) % 5]};
      dval[j] = det_mod_p(N, rows, sel, p, zp);
    }
    for (int i = 0; i < 4; ++i) {
      uint64_t sum = 0;
      for (int j = 1; j <= 4; ++j) {
        int e1 = (5 - (i * j) % 5) % 5;
        uint64_t diff = (sp.z[e1] + p - sp.z[j]) % p;
        sum = (sum + (uint64_t)dval[j] * diff) % p;
      }
      c_mod[i][pi] = uint32_t(sum * sp.inv5 % p);
    }
  }
  array<SBig, 4> coeffs;
  for (int i = 0; i < 4; ++i) coeffs[i] = crt_signed(primes, K, c_mod[i]);
  return strip5(norm_z5(coeffs));
}

vector<int> select_pivot_rows(int N, const vector<SpRow>& rows, int rot_offset, const SplitPrime& fallback_sp) {
  int M = (int)rows.size();
  auto try_prime = [&](uint32_t p, const uint32_t zp[5]) {
    vector<vector<uint32_t>> piv(N);
    vector<int> chosen;
    chosen.reserve(N);
    for (int step = 0; step < M && (int)chosen.size() < N; ++step) {
      int r_idx = (rot_offset + step) % M;
      const SpRow& sr = rows[r_idx];
      if (!sr.len) continue;
      vector<uint32_t> row(N, 0);
      int fnz = N;
      for (int k = 0; k < sr.len; ++k) {
        int c = sr.t[k].col;
        uint32_t v = zp[sr.t[k].exp];
        row[c] = (sr.t[k].sgn > 0) ? (row[c] + v) % p : (row[c] + p - v) % p;
        if (c < fnz) fnz = c;
      }
      for (int c = fnz; c < N; ++c) if (row[c]) {
        if (piv[c].empty()) {
          uint64_t inv = mpow64(row[c], p - 2, p);
          for (int k = c; k < N; ++k) if (row[k]) row[k] = uint32_t(row[k] * inv % p);
          piv[c] = std::move(row);
          chosen.push_back(r_idx);
          break;
        }
        uint64_t nf = p - row[c];
        const uint32_t* pr = piv[c].data();
        for (int k = c; k < N; ++k) if (pr[k]) row[k] = uint32_t((row[k] + nf * pr[k]) % p);
      }
    }
    return chosen;
  };
  const uint32_t z11s[4] = {3u, 4u, 5u, 9u};
  uint32_t z1 = z11s[(rot_offset / 521) % 4];
  uint32_t zp11[5] = {1u, z1, z1 * z1 % 11, z1 * z1 * z1 % 11, z1 * z1 * z1 * z1 % 11};
  vector<int> sel = try_prime(11, zp11);
  if ((int)sel.size() == N) return sel;
  uint32_t zp_big[5] = {1u, fallback_sp.z[1], fallback_sp.z[2], fallback_sp.z[3], fallback_sp.z[4]};
  return try_prime(fallback_sp.p, zp_big);
}

bool full_rank_all_roots_mod_prime(int N, const vector<SpRow>& rows, uint64_t l) {
  assert(l != 5 && l >= 2);
  uint64_t r5 = l % 5;
  if (r5 == 1) {
    uint64_t z1 = 1;
    for (uint64_t g = 2; ; ++g) {
      uint64_t z = mpow64(g, (l - 1) / 5, l);
      if (z != 1) { z1 = z; break; }
    }
    for (int j = 1; j <= 4; ++j) {
      uint64_t z = mpow64(z1, j, l);
      uint64_t zp[5] = {1ULL, z, uint64_t((__uint128_t)z * z % l), 0ULL, 0ULL};
      zp[3] = uint64_t((__uint128_t)zp[2] * z % l);
      zp[4] = uint64_t((__uint128_t)zp[3] * z % l);
      vector<vector<uint64_t>> piv(N);
      int rk = 0;
      for (const auto& sr : rows) {
        if (!sr.len) continue;
        vector<uint64_t> row(N, 0);
        int fnz = N;
        for (int k = 0; k < sr.len; ++k) {
          int c = sr.t[k].col;
          uint64_t v = zp[sr.t[k].exp];
          row[c] = (sr.t[k].sgn > 0) ? (row[c] + v) % l : (row[c] + l - v) % l;
          if (c < fnz) fnz = c;
        }
        for (int c = fnz; c < N; ++c) if (row[c]) {
          if (piv[c].empty()) {
            uint64_t inv = mpow64(row[c], l - 2, l);
            for (int k = c; k < N; ++k) if (row[k]) row[k] = uint64_t((__uint128_t)row[k] * inv % l);
            piv[c] = std::move(row); ++rk; break;
          }
          uint64_t nf = l - row[c];
          const uint64_t* pr = piv[c].data();
          for (int k = c; k < N; ++k) if (pr[k]) row[k] = uint64_t((row[k] + (__uint128_t)nf * pr[k]) % l);
        }
        if (rk == N) break;
      }
      if (rk < N) return false;
    }
    return true;
  } else if (r5 == 4) {
    uint64_t s5 = 0;
    if (l % 4 == 3) s5 = mpow64(5 % l, (l + 1) / 4, l);
    else {
      uint64_t q = l - 1, ss = 0; while ((q & 1) == 0) { q >>= 1; ++ss; }
      uint64_t z = 2; while (mpow64(z, (l - 1) / 2, l) != l - 1) ++z;
      uint64_t m = ss, c = mpow64(z, q, l), t = mpow64(5 % l, q, l), R = mpow64(5 % l, (q + 1) / 2, l);
      while (t != 1) {
        uint64_t i = 1, tt = uint64_t((__uint128_t)t * t % l);
        while (tt != 1) { tt = uint64_t((__uint128_t)tt * tt % l); ++i; }
        uint64_t b = mpow64(c, 1ULL << (m - i - 1), l);
        m = i;
        c = uint64_t((__uint128_t)b * b % l);
        t = uint64_t((__uint128_t)t * c % l);
        R = uint64_t((__uint128_t)R * b % l);
      }
      s5 = R;
    }
    uint64_t inv2 = (l + 1) / 2;
    uint64_t ts[2] = {uint64_t(((__uint128_t)(l - 1 + s5) * inv2) % l),
                      uint64_t(((__uint128_t)(l - 1 + l - s5) * inv2) % l)};
    for (int fi = 0; fi < 2; ++fi) {
      uint64_t tr = ts[fi];
      using E2 = array<uint64_t, 2>;
      auto add2 = [&](E2 x, E2 y) -> E2 { return {(x[0] + y[0]) % l, (x[1] + y[1]) % l}; };
      auto sub2 = [&](E2 x, E2 y) -> E2 { return {(x[0] + l - y[0]) % l, (x[1] + l - y[1]) % l}; };
      auto mul2 = [&](E2 x, E2 y) -> E2 {
        uint64_t x1y1 = uint64_t((__uint128_t)x[1] * y[1] % l);
        uint64_t c0 = uint64_t(((__uint128_t)x[0] * y[0] + (__uint128_t)(l - 1) * x1y1) % l);
        uint64_t c1 = uint64_t(((__uint128_t)x[0] * y[1] + (__uint128_t)x[1] * y[0] + (__uint128_t)tr * x1y1) % l);
        return {c0, c1};
      };
      auto inv2f = [&](E2 x) -> E2 {
        uint64_t nm = uint64_t(((__uint128_t)x[0] * x[0] + (__uint128_t)tr * ((__uint128_t)x[0] * x[1] % l) + (__uint128_t)x[1] * x[1]) % l);
        assert(nm != 0);
        uint64_t inm = mpow64(nm, l - 2, l);
        uint64_t d0 = uint64_t((x[0] + (__uint128_t)x[1] * tr) % l);
        uint64_t d1 = (l - x[1]) % l;
        return {uint64_t((__uint128_t)d0 * inm % l), uint64_t((__uint128_t)d1 * inm % l)};
      };
      E2 zp[5]; zp[0] = {1, 0}; zp[1] = {0, 1};
      for (int e = 2; e < 5; ++e) zp[e] = mul2(zp[e - 1], zp[1]);
      vector<vector<E2>> piv(N); int rk = 0;
      for (const auto& sr : rows) {
        if (!sr.len) continue;
        vector<E2> row(N, {0, 0}); int fnz = N;
        for (int k = 0; k < sr.len; ++k) {
          int c = sr.t[k].col;
          row[c] = (sr.t[k].sgn > 0) ? add2(row[c], zp[sr.t[k].exp]) : sub2(row[c], zp[sr.t[k].exp]);
          if (c < fnz) fnz = c;
        }
        for (int c = fnz; c < N; ++c) if (row[c][0] || row[c][1]) {
          if (piv[c].empty()) {
            E2 iv = inv2f(row[c]);
            for (int k = c; k < N; ++k) if (row[k][0] || row[k][1]) row[k] = mul2(row[k], iv);
            piv[c] = std::move(row); ++rk; break;
          }
          E2 f = row[c];
          const E2* pr = piv[c].data();
          for (int k = c; k < N; ++k) if (pr[k][0] || pr[k][1]) row[k] = sub2(row[k], mul2(f, pr[k]));
        }
        if (rk == N) break;
      }
      if (rk < N) return false;
    }
    return true;
  } else {
    using E4 = array<uint64_t, 4>;
    auto is_z4 = [](const E4& x) { return !x[0] && !x[1] && !x[2] && !x[3]; };
    auto add4 = [&](const E4& x, const E4& y) -> E4 {
      return {(x[0] + y[0]) % l, (x[1] + y[1]) % l, (x[2] + y[2]) % l, (x[3] + y[3]) % l};
    };
    auto sub4 = [&](const E4& x, const E4& y) -> E4 {
      return {(x[0] + l - y[0]) % l, (x[1] + l - y[1]) % l, (x[2] + l - y[2]) % l, (x[3] + l - y[3]) % l};
    };
    auto mul4 = [&](const E4& x, const E4& y) -> E4 {
      __uint128_t t[7]{};
      for (int i = 0; i < 4; ++i) if (x[i])
        for (int j = 0; j < 4; ++j) t[i + j] += (__uint128_t)x[i] * y[j];
      uint64_t c0 = uint64_t((t[0] + t[5]) % l), c1 = uint64_t((t[1] + t[6]) % l);
      uint64_t c2 = uint64_t(t[2] % l), c3 = uint64_t(t[3] % l), c4 = uint64_t((l - (t[4] % l)) % l);
      return {(c0 + c4) % l, (c1 + c4) % l, (c2 + c4) % l, (c3 + c4) % l};
    };
    __uint128_t q4_m2 = (__uint128_t)l * l * l * l - 2;
    auto inv4 = [&](E4 base) -> E4 {
      E4 r = {1, 0, 0, 0}; __uint128_t e = q4_m2;
      while (e > 0) { if (e & 1) r = mul4(r, base); base = mul4(base, base); e >>= 1; }
      return r;
    };
    E4 zp[5] = {{1, 0, 0, 0}, {0, 1, 0, 0}, {0, 0, 1, 0}, {0, 0, 0, 1}, {l - 1, l - 1, l - 1, l - 1}};
    vector<vector<E4>> piv(N); int rk = 0;
    for (const auto& sr : rows) {
      if (!sr.len) continue;
      vector<E4> row(N, {0, 0, 0, 0}); int fnz = N;
      for (int k = 0; k < sr.len; ++k) {
        int c = sr.t[k].col;
        row[c] = (sr.t[k].sgn > 0) ? add4(row[c], zp[sr.t[k].exp]) : sub4(row[c], zp[sr.t[k].exp]);
        if (c < fnz) fnz = c;
      }
      for (int c = fnz; c < N; ++c) if (!is_z4(row[c])) {
        if (piv[c].empty()) {
          E4 iv = inv4(row[c]);
          for (int k = c; k < N; ++k) if (!is_z4(row[k])) row[k] = mul4(row[k], iv);
          piv[c] = std::move(row); ++rk; break;
        }
        E4 f = row[c];
        const E4* pr = piv[c].data();
        for (int k = c; k < N; ++k) if (!is_z4(pr[k])) row[k] = sub4(row[k], mul4(f, pr[k]));
      }
      if (rk == N) break;
    }
    return rk == N;
  }
}

vector<uint64_t> factor_ubig_residual(UBig g) {
  vector<uint64_t> out;
  for (uint32_t p = 2; p <= 100000; p += (p == 2 ? 1 : 2)) {
    if (mod_ubig_u32(g, p) == 0) {
      if (p != 5) out.push_back(p);
      while (mod_ubig_u32(g, p) == 0) g = div_ubig_u32(g, p);
      if (g.is_one()) return out;
    }
  }
  assert(g.d.size() <= 2);
  uint64_t rem = 0;
  if (g.d.size() >= 1) rem |= g.d[0];
  if (g.d.size() >= 2) rem |= ((uint64_t)g.d[1] << 32);
  for (uint64_t d = 100001; d * d <= rem; d += 2) {
    if (rem % d == 0) {
      out.push_back(d);
      while (rem % d == 0) rem /= d;
    }
  }
  if (rem > 1 && rem != 5) out.push_back(rem);
  return out;
}

using Q18 = array<uint8_t, 19>;
void app18(Q18& v, int i) {
  if (i > 18) return;
  v[i] = uint8_t((v[i] + 1) % 5);
  if (i >= 6) return;
  int b = i + 1;
  while (b <= 18 && (!v[b] || rel[b][i].empty())) ++b;
  if (b > 18) return;
  Q18 t = v;
  fill(v.begin() + b, v.end(), 0);
  for (int j = b; j <= 18; ++j)
    for (int a = 0; a < t[j]; ++a) {
      app18(v, j);
      for (int k : rel[j][i]) if (k <= 18) app18(v, k);
    }
}

Q18 mul18(Q18 x, const Q18& y) {
  for (int j = 1; j <= 18; ++j) for (int a = 0; a < y[j]; ++a) app18(x, j);
  return x;
}
Q18 pow18(const Q18& x, int k) {
  int e = ((k % 5) + 5) % 5; Q18 r{};
  for (int a = 0; a < e; ++a) r = mul18(r, x);
  return r;
}
Q18 inv18(const Q18& x) { return pow18(x, 4); }
Q18 cnj18(const Q18& x, const Q18& y) { return mul18(inv18(y), mul18(x, y)); }
Q18 comm18(const Q18& x, const Q18& y) { return mul18(inv18(x), cnj18(x, y)); }

using Char13 = array<uint8_t, 13>;
using Mat13  = array<array<uint8_t, 13>, 13>;

Char13 act13(const Mat13& M, const Char13& c) {
  Char13 out{};
  for (int r = 0; r < 13; ++r) {
    int s = 0;
    for (int k = 0; k < 13; ++k) s += M[r][k] * c[k];
    out[r] = uint8_t(s % 5);
  }
  return out;
}

Mat13 mul_mat13(const Mat13& A, const Mat13& B) {
  Mat13 C{};
  for (int i = 0; i < 13; ++i)
    for (int k = 0; k < 13; ++k) if (A[i][k])
      for (int j = 0; j < 13; ++j) C[i][j] = uint8_t((C[i][j] + A[i][k] * B[k][j]) % 5);
  return C;
}

void run(bool deep) {
  cout << "=== PART 3: All-Prime (ell != 5) Class-7 (|Q_7| = 5^18) Affine Obstruction Elimination ===\n" << flush;
  auto t0 = chrono::steady_clock::now();
  readTable();
  vector<SplitPrime> primes = build_split_primes(45);

  // Verify A = gamma_4(Q_7) = <g_6..g_18> is abelian!
  for (int j = 6; j <= 18; ++j)
    for (int i = 6; i < j; ++i)
      for (int k : rel[j][i]) assert(k > 18);

  Q18 ga{}, gb{}; ga[1] = 1; gb[2] = 1;
  Q18 B_elem[5]; B_elem[0] = gb;
  for (int m = 1; m < 5; ++m) B_elem[m] = cnj18(B_elem[m - 1], ga);

  // [3A] All-prime 15x15 certification of the 15,625 distinct 16-slot arrays on P_0 = <b, b^a>:
  Q18 slot_q18[5][5]{};
  for (int i = 1; i <= 4; ++i)
    for (int j = 1; j <= 4; ++j) {
      Q18 s = mul18(pow18(B_elem[0], i), mul18(pow18(B_elem[1], j),
              mul18(pow18(B_elem[0], 5 - i), pow18(B_elem[1], 5 - j))));
      assert(s[1] == 0 && s[2] == 0 && s[3] == 0 && s[4] == 0);
      slot_q18[i][j] = s;
    }

  vector<int> active_gens;
  for (int g = 5; g <= 18; ++g) {
    bool used = false;
    for (int i = 1; i <= 4; ++i) for (int j = 1; j <= 4; ++j) if (slot_q18[i][j][g]) used = true;
    if (used) active_gens.push_back(g);
  }
  assert((active_gens == vector<int>{5, 8, 10, 13, 14, 15, 17, 18}));

  using SlotArr = array<uint8_t, 16>;
  const int total_l2 = 390625;
  vector<int> l2_to_arr(total_l2, -1);
  map<SlotArr, int> arr_map;
  vector<SlotArr> unique_arrs;
  for (int idx = 0; idx < total_l2; ++idx) {
    int tmp = idx;
    uint8_t w[19]{};
    for (int g : active_gens) { w[g] = uint8_t(tmp % 5); tmp /= 5; }
    SlotArr z{};
    for (int i = 1; i <= 4; ++i)
      for (int j = 1; j <= 4; ++j) {
        int s = 0;
        for (int g : active_gens) s += w[g] * slot_q18[i][j][g];
        z[(i - 1) * 4 + (j - 1)] = uint8_t(s % 5);
      }
    auto [it, ok] = arr_map.emplace(z, (int)unique_arrs.size());
    if (ok) unique_arrs.push_back(z);
    l2_to_arr[idx] = it->second;
  }
  assert(unique_arrs.size() == 15625);

  const pair<int, int> slopes6[6] = {{1, 1}, {1, 4}, {1, 2}, {1, 3}, {2, 1}, {2, 4}};
  auto slot_id16 = [](int i, int j) -> int {
    i = ((i % 5) + 5) % 5; j = ((j % 5) + 5) % 5;
    return (i == 0 || j == 0) ? -1 : ((i - 1) * 4 + (j - 1));
  };

  vector<uint8_t> arr_g5_strict(unique_arrs.size(), 0);
  int strict_gcd1 = 0, split_11_full = 0, wreath_bad = 0;

  #ifdef _OPENMP
  #pragma omp parallel for schedule(dynamic) reduction(+:strict_gcd1, split_11_full, wreath_bad)
  #endif
  for (size_t aid = 0; aid < unique_arrs.size(); ++aid) {
    const SlotArr& z = unique_arrs[aid];
    int fixed_slot = -1;
    for (int k = 0; k < 16; ++k) if (z[k] != 0) { fixed_slot = k; break; }
    if (fixed_slot == -1) continue;
    int col_of[16], cc = 0;
    for (int k = 0; k < 16; ++k) col_of[k] = (k == fixed_slot) ? -1 : cc++;

    vector<array<array<int, 5>, 15>> mat_rows;
    mat_rows.reserve(150);
    for (auto [s, t] : slopes6) {
      for (int i0 = 0; i0 < 5; ++i0) for (int j0 = 0; j0 < 5; ++j0) {
        array<array<int, 5>, 15> coeff{};
        int ci = i0, cj = j0, ph = 0;
        for (int r5 = 0; r5 < 5; ++r5) {
          ci = (ci + s) % 5;
          for (int st = 0; st < t; ++st) {
            int id1 = slot_id16(ci, cj);
            int ph_inv = (ph + (id1 >= 0 ? (5 - z[id1]) % 5 : 0)) % 5;
            if (id1 >= 0 && col_of[id1] >= 0) coeff[col_of[id1]][ph_inv] -= 1;
            int nj = (cj + 1) % 5;
            int id2 = slot_id16(ci, nj);
            if (id2 >= 0 && col_of[id2] >= 0) coeff[col_of[id2]][ph_inv] += 1;
            ph = (ph_inv + (id2 >= 0 ? z[id2] : 0)) % 5;
            cj = nj;
          }
        }
        mat_rows.push_back(coeff);
      }
    }
    auto eval_15 = [&](int r, int c, uint32_t p, const uint32_t zp[5]) -> uint32_t {
      int64_t s = 0;
      for (int e = 0; e < 5; ++e) s += (int64_t)mat_rows[r][c][e] * zp[e];
      s %= (int64_t)p; if (s < 0) s += p;
      return (uint32_t)s;
    };
    auto pick15 = [&](int rot, uint32_t p, uint32_t z1) {
      uint32_t zp[5] = {1u, z1, uint32_t((uint64_t)z1 * z1 % p), 0u, 0u};
      zp[3] = uint32_t((uint64_t)zp[2] * z1 % p);
      zp[4] = uint32_t((uint64_t)zp[3] * z1 % p);
      vector<vector<uint32_t>> piv(15);
      vector<int> sel;
      int M = (int)mat_rows.size();
      for (int st = 0; st < M && (int)sel.size() < 15; ++st) {
        int r = (rot + st) % M;
        vector<uint32_t> row(15);
        for (int c = 0; c < 15; ++c) row[c] = eval_15(r, c, p, zp);
        for (int c = 0; c < 15; ++c) if (row[c]) {
          if (piv[c].empty()) {
            uint64_t inv = mpow64(row[c], p - 2, p);
            for (int k = c; k < 15; ++k) row[k] = uint32_t(row[k] * inv % p);
            piv[c] = std::move(row); sel.push_back(r); break;
          }
          uint64_t nf = p - row[c];
          for (int k = c; k < 15; ++k) row[k] = uint32_t((row[k] + nf * piv[c][k]) % p);
        }
      }
      return sel;
    };
    vector<int> sel0 = pick15(0, primes[0].p, primes[0].z[1]);
    if ((int)sel0.size() < 15) { ++wreath_bad; continue; }

    const pair<uint32_t, uint32_t> cands[13] = {
      {primes[0].p, primes[0].z[1]},
      {11u, 3u}, {11u, 4u}, {11u, 5u}, {11u, 9u},
      {31u, 2u}, {31u, 4u}, {31u, 8u}, {31u, 16u},
      {41u, 10u}, {41u, 18u}, {61u, 9u}, {primes[1].p, primes[1].z[1]}
    };
    UBig g(0);
    for (int att = 0; att < 13; ++att) {
      vector<int> sel = (att == 0) ? sel0 : pick15(att * 37, cands[att].first, cands[att].second);
      if ((int)sel.size() < 15) continue;
      vector<uint32_t> c_mod[4];
      for (int i = 0; i < 4; ++i) c_mod[i].resize(3);
      for (int pi = 0; pi < 3; ++pi) {
        const SplitPrime& sp = primes[pi];
        uint32_t p = sp.p, dval[5]{};
        for (int j = 1; j <= 4; ++j) {
          uint32_t zp[5] = {1u, sp.z[j], sp.z[(2 * j) % 5], sp.z[(3 * j) % 5], sp.z[(4 * j) % 5]};
          uint64_t A[15][15];
          for (int r = 0; r < 15; ++r) for (int c = 0; c < 15; ++c) A[r][c] = eval_15(sel[r], c, p, zp);
          uint64_t det = 1; int sw = 0; bool zero = false;
          for (int i = 0; i < 15; ++i) {
            int pv = -1;
            for (int r = i; r < 15; ++r) if (A[r][i] % p) { pv = r; break; }
            if (pv == -1) { zero = true; break; }
            if (pv != i) { sw ^= 1; for (int c = i; c < 15; ++c) swap(A[i][c], A[pv][c]); }
            uint64_t v = A[i][i] % p, inv = mpow64(v, p - 2, p);
            det = det * v % p;
            for (int r = i + 1; r < 15; ++r) {
              uint64_t f = (A[r][i] % p) * inv % p;
              if (!f) continue;
              for (int c = i + 1; c < 15; ++c) A[r][c] = (A[r][c] + (p - f) * (A[i][c] % p)) % p;
            }
          }
          dval[j] = zero ? 0u : ((sw & 1) && det ? uint32_t(p - det) : uint32_t(det));
        }
        for (int i = 0; i < 4; ++i) {
          uint64_t sum = 0;
          for (int j = 1; j <= 4; ++j) {
            int e1 = (5 - (i * j) % 5) % 5;
            sum = (sum + (uint64_t)dval[j] * ((sp.z[e1] + p - sp.z[j]) % p)) % p;
          }
          c_mod[i][pi] = uint32_t(sum * sp.inv5 % p);
        }
      }
      array<SBig, 4> cf;
      for (int i = 0; i < 4; ++i) cf[i] = crt_signed(primes, 3, c_mod[i]);
      UBig nm = strip5(norm_z5(cf));
      if (nm.is_zero()) continue;
      g = g.is_zero() ? nm : gcd_ubig(g, nm);
      if (g.is_one()) break;
    }
    if (g.is_one()) {
      arr_g5_strict[aid] = 1;
      ++strict_gcd1;
    } else {
      assert(g.d.size() == 1 && g.d[0] == 11);
      for (uint32_t z11 : {3u, 4u, 5u, 9u})
        assert((int)pick15(0, 11u, z11).size() == 15);
      arr_g5_strict[aid] = 1;
      ++split_11_full;
    }
  }
  assert(1 + wreath_bad + strict_gcd1 + split_11_full == 15625);
  assert(strict_gcd1 == 15296 && split_11_full == 4 && wreath_bad == 324);
  {
    // Verify slot-5 Heisenberg projection invariance on the 325 rejected arrays (1 zero + 324 rank<15):
    for (int i = 1; i <= 4; ++i)
      for (int j = 1; j <= 4; ++j)
        assert(slot_q18[i][j][5] == uint8_t((i * j) % 5) ||
               slot_q18[i][j][5] == uint8_t((5 - (i * j) % 5) % 5));
    auto proj_ij = [&](const SlotArr& z) {
      SlotArr p{};
      int z11 = z[0];
      for (int i = 1; i <= 4; ++i)
        for (int j = 1; j <= 4; ++j)
          p[(i - 1) * 4 + (j - 1)] = uint8_t((z[(i - 1) * 4 + (j - 1)] + 5 - (i * j * z11) % 5) % 5);
      return p;
    };
    set<SlotArr> rej_proj;
    for (size_t aid = 0; aid < unique_arrs.size(); ++aid)
      if (!arr_g5_strict[aid]) rej_proj.insert(proj_ij(unique_arrs[aid]));
    assert(rej_proj.size() == 121);
    for (const auto& p : rej_proj) {
      SlotArr tr{}, dbl{};
      for (int i = 1; i <= 4; ++i)
        for (int j = 1; j <= 4; ++j) {
          tr[(i - 1) * 4 + (j - 1)] = p[(j - 1) * 4 + (i - 1)];
          int i2 = (2 * i) % 5, j2 = (2 * j) % 5;
          dbl[(i - 1) * 4 + (j - 1)] = p[(i2 - 1) * 4 + (j2 - 1)];
        }
      assert(rej_proj.count(proj_ij(tr)) && rej_proj.count(proj_ij(dbl)));
    }
  }

  vector<uint8_t> l2_g5(total_l2, 0);
  for (int i = 0; i < total_l2; ++i) l2_g5[i] = arr_g5_strict[l2_to_arr[i]];
  cout << "  [3A] 16-slot census: 15,625 arrays = 1 zero + 324 (rank<15, 121 mod ij) + 15,296 (Norm-GCD=1) + 4 (split-11 full rank 15/15)!\n" << flush;

  // [3B] Build G_up (|G_up| = 800) and the 11 minimal single-swap central points:
  pair<int, int> defs[19]; bool has_def[19]{};
  for (int j = 2; j <= 18; ++j) {
    Q18 gj{}; gj[j] = 1;
    for (int i = 1; i < j; ++i) {
      Q18 gi{}; gi[i] = 1;
      Q18 cm = comm18(gj, gi);
      int nz = 0, idx = -1;
      for (int k = 1; k <= 18; ++k) if (cm[k]) { ++nz; idx = k; }
      if (nz == 1 && cm[idx] == 1 && !has_def[idx]) { has_def[idx] = true; defs[idx] = {j, i}; }
    }
  }
  for (int k = 3; k <= 18; ++k) assert(has_def[k]);

  auto sub_mat = [&](Q18 X, Q18 Y) {
    Q18 g[19]{}; g[1] = X; g[2] = Y;
    for (int k = 3; k <= 18; ++k) g[k] = comm18(g[defs[k].first], g[defs[k].second]);
    Mat13 M{};
    for (int r = 0; r < 13; ++r) {
      for (int k = 1; k <= 5; ++k) assert(g[6 + r][k] == 0);
      for (int c = 0; c < 13; ++c) M[r][c] = uint8_t(g[6 + r][6 + c] % 5);
    }
    return M;
  };
  auto conj_mat = [&](int gen_idx) {
    Q18 gj{}; gj[gen_idx] = 1;
    Mat13 M{};
    for (int r = 0; r < 13; ++r) {
      Q18 gr{}; gr[6 + r] = 1;
      Q18 cr = cnj18(gr, gj);
      for (int c = 0; c < 13; ++c) M[r][c] = uint8_t(cr[6 + c] % 5);
    }
    return M;
  };

  Mat13 M_swap  = sub_mat(gb, ga);
  Mat13 M_inva  = sub_mat(inv18(ga), gb);
  Mat13 M_dblb  = sub_mat(ga, pow18(gb, 2));
  Mat13 M_shear = sub_mat(mul18(ga, gb), gb);
  Mat13 M_conj[5];
  for (int j = 1; j <= 5; ++j) M_conj[j - 1] = conj_mat(j);

  Mat13 I13{}; for (int i = 0; i < 13; ++i) I13[i][i] = 1;
  vector<Mat13> G_up = {I13};
  set<Mat13> seen_M = {I13};
  Mat13 gens_up[4] = {M_inva, M_dblb, M_shear, {}};
  for (int i = 0; i < 13; ++i) gens_up[3][i][i] = 2;
  for (size_t qi = 0; qi < G_up.size(); ++qi)
    for (int gi = 0; gi < 4; ++gi) {
      Mat13 nxt = mul_mat13(gens_up[gi], G_up[qi]);
      if (seen_M.insert(nxt).second) G_up.push_back(nxt);
    }
  assert(G_up.size() == 800);

  using Cent4 = array<uint8_t, 4>;
  auto proj4 = [](const Char13& c) -> Cent4 { return {c[9], c[10], c[11], c[12]}; };
  auto lift4 = [](const Cent4& z) -> Char13 { Char13 c{}; c[9]=z[0]; c[10]=z[1]; c[11]=z[2]; c[12]=z[3]; return c; };

  vector<Cent4> all_z;
  for (int a = 0; a < 5; ++a) for (int b = 0; b < 5; ++b)
    for (int c = 0; c < 5; ++c) for (int d = 0; d < 5; ++d)
      if (a || b || c || d) all_z.push_back({uint8_t(a), uint8_t(b), uint8_t(c), uint8_t(d)});

  map<Cent4, int> z_to_orb;
  vector<vector<Cent4>> up_orbs;
  for (auto z : all_z) {
    if (z_to_orb.count(z)) continue;
    set<Cent4> orb;
    Char13 lz = lift4(z);
    for (const auto& M : G_up) orb.insert(proj4(act13(M, lz)));
    int id = (int)up_orbs.size();
    vector<Cent4> vo(orb.begin(), orb.end());
    for (auto x : vo) z_to_orb[x] = id;
    up_orbs.push_back(vo);
  }
  assert(up_orbs.size() == 18);

  vector<bool> keep_orb(up_orbs.size(), true);
  vector<int> ord(up_orbs.size());
  for (size_t i = 0; i < ord.size(); ++i) ord[i] = (int)i;
  sort(ord.begin(), ord.end(), [&](int a, int b) {
    if (up_orbs[a].size() != up_orbs[b].size()) return up_orbs[a].size() > up_orbs[b].size();
    return up_orbs[a][0] < up_orbs[b][0];
  });
  for (int id : ord) {
    bool ok = true;
    for (auto z : up_orbs[id]) {
      int oid = z_to_orb[proj4(act13(M_swap, lift4(z)))];
      if (oid == id || !keep_orb[oid]) { ok = false; break; }
    }
    if (ok) keep_orb[id] = false;
  }
  vector<Cent4> central_reps;
  set<Cent4> cov_z;
  for (size_t id = 0; id < up_orbs.size(); ++id) if (keep_orb[id]) {
    central_reps.push_back(up_orbs[id][0]);
    for (auto z : up_orbs[id]) cov_z.insert(z);
  }
  for (auto z : all_z)
    if (cov_z.count(proj4(act13(M_swap, lift4(z))))) cov_z.insert(z);
  assert(central_reps.size() == 11 && cov_z.size() == 624);

  auto h_idx = [](const Q18& x) { return ((x[2] * 5 + x[3]) * 5 + x[4]) * 5 + x[5]; };
  auto h_rep = [](int id) {
    Q18 r{}; r[5]=uint8_t(id%5); id/=5; r[4]=uint8_t(id%5); id/=5; r[3]=uint8_t(id%5); id/=5; r[2]=uint8_t(id%5); return r;
  };

  uint8_t pair_ag_A[5][625][8][13]{};
  for (int m = 0; m < 5; ++m) {
    Q18 am = pow18(ga, m);
    for (int id = 0; id < 625; ++id) {
      Q18 hr = h_rep(id);
      for (int ag = 0; ag < 8; ++ag) {
        Q18 x{}; x[active_gens[ag]] = 1;
        Q18 y = cnj18(cnj18(x, am), hr);
        assert(y[1] == 0 && y[2] == 0 && y[3] == 0 && y[4] == 0);
        assert(y[5] == (active_gens[ag] == 5 ? 1 : 0));
        for (int k = 0; k < 13; ++k) pair_ag_A[m][id][ag][k] = uint8_t(y[6 + k] % 5);
      }
    }
  }

  auto is_pair_g5_good = [&](int m, const Char13& c) {
    for (int id = 0; id < 625; ++id) {
      int base_w[8]{};
      for (int ag = 0; ag < 8; ++ag) {
        int s = 0;
        for (int k = 0; k < 13; ++k) s += pair_ag_A[m][id][ag][k] * c[k];
        base_w[ag] = s % 5;
      }
      int hi = 0, mult = 5;
      for (int ag = 1; ag < 8; ++ag) { hi += base_w[ag] * mult; mult *= 5; }
      for (int v5 = 0; v5 < 5; ++v5)
        if (!l2_g5[hi + (base_w[0] + v5) % 5]) return false;
    }
    return true;
  };
  auto is_all4_g5_good = [&](const Char13& c) {
    return is_pair_g5_good(0, c) && is_pair_g5_good(1, c) && is_pair_g5_good(2, c) && is_pair_g5_good(3, c);
  };

  int B_to[5][625];
  uint8_t B_apart[5][625][13];
  for (int m = 0; m < 5; ++m)
    for (int id = 0; id < 625; ++id) {
      Q18 prod = mul18(B_elem[m], h_rep(id));
      assert(prod[1] == 0);
      B_to[m][id] = h_idx(prod);
      for (int k = 0; k < 13; ++k) B_apart[m][id][k] = uint8_t(prod[6 + k] % 5);
    }

  auto idx9 = [](const Char13& c) {
    int v = 0;
    for (int k = 8; k >= 0; --k) v = v * 5 + c[k];
    return v;
  };
  auto unidx9 = [](int v, const Cent4& z) {
    Char13 c{};
    for (int k = 0; k < 9; ++k) { c[k] = uint8_t(v % 5); v /= 5; }
    for (int k = 0; k < 4; ++k) c[9 + k] = z[k];
    return c;
  };

  // Pure-G_up admissible markings only (zero post-orbit M_swap! At most one initial M_swap
  // entered the 11 retained central strata above per S165 §3).
  // Default fast mode tests Central points {0, 3} (99 4-pair + 99 nonconsecutive 3-pair = 198 orbits);
  // --deep tests ALL 11 central points (3,412 4-pair + 843 nonconsecutive 3-pair = 4,255 orbits)!
  vector<size_t> z_indices;
  if (deep) { for (size_t i = 0; i < 11; ++i) z_indices.push_back(i); }
  else z_indices = {0, 3};

  vector<Char13> good4_reps, split3_reps;
  int cnt_11111 = 0, cnt_11110 = 0, cnt_11010 = 0;
  for (size_t zi : z_indices) {
    Cent4 z = central_reps[zi];
    vector<Mat13> gens_z;
    for (int j = 0; j < 5; ++j) gens_z.push_back(M_conj[j]);
    for (const auto& M : G_up) if (proj4(act13(M, lift4(z))) == z) gens_z.push_back(M);

    vector<uint8_t> vis(1953125, 0);
    vector<int> orb_first;
    for (int st = 0; st < 1953125; ++st) {
      if (vis[st]) continue;
      orb_first.push_back(st);
      vector<int> orb = {st};
      vis[st] = 1;
      for (size_t qi = 0; qi < orb.size(); ++qi) {
        Char13 cur = unidx9(orb[qi], z);
        for (const auto& G : gens_z) {
          int ni = idx9(act13(G, cur));
          if (!vis[ni]) { vis[ni] = 1; orb.push_back(ni); }
        }
      }
    }
    int z4 = 0, z3 = 0;
    for (int st0 : orb_first) {
      Char13 c0 = unidx9(st0, z);
      int sbit = 0;
      for (int m = 0; m < 5; ++m) sbit += is_pair_g5_good(m, c0);
      if (sbit == 5) {
        ++cnt_11111; ++z4;
        good4_reps.push_back(c0);
      } else if (sbit == 4) {
        ++cnt_11110; ++z4;
        Char13 cur = c0;
        for (int r = 0; r < 5; ++r) {
          if (is_all4_g5_good(cur)) break;
          cur = act13(M_conj[0], cur);
        }
        assert(is_all4_g5_good(cur));
        good4_reps.push_back(cur);
      } else {
        assert(sbit == 3);
        ++cnt_11010; ++z3;
        Char13 cur = c0;
        for (int r = 0; r < 5; ++r) {
          if (is_pair_g5_good(0, cur) && is_pair_g5_good(1, cur) && !is_pair_g5_good(2, cur) &&
              is_pair_g5_good(3, cur) && !is_pair_g5_good(4, cur)) break;
          cur = act13(M_conj[0], cur);
        }
        assert(is_pair_g5_good(0, cur) && is_pair_g5_good(1, cur) && is_pair_g5_good(3, cur));
        split3_reps.push_back(cur);
      }
    }
    cout << "  [Central point " << zi << " (" << int(z[0]) << "," << int(z[1]) << "," << int(z[2]) << "," << int(z[3])
         << ")] orbits=" << orb_first.size() << " | 4-pair=" << z4 << " | 11010-split3=" << z3 << "\n" << flush;
  }
  if (deep) {
    assert(cnt_11111 == 2761 && cnt_11110 == 651 && cnt_11010 == 843);
    assert(good4_reps.size() == 3412 && split3_reps.size() == 843);
  } else {
    assert(good4_reps.size() == 99 && split3_reps.size() == 99);
  }

  // [3C] Certify all 4-pair 375x375 product systems across ALL primes ell != 5:
  int resolved_via_fld = 0, resolved4_non11 = 0;
  int min4_hist[7]{};
  #ifdef _OPENMP
  #pragma omp parallel for schedule(dynamic) reduction(+:resolved_via_fld,resolved4_non11)
  #endif
  for (size_t oi = 0; oi < good4_reps.size(); ++oi) {
    const Char13& c = good4_reps[oi];
    struct Mon625 { array<int, 625> to; array<uint8_t, 625> ph; };
    auto mul_L = [](const Mon625& X, const Mon625& Y) {
      Mon625 Z{};
      for (int i = 0; i < 625; ++i) {
        int mid = Y.to[i];
        Z.to[i] = X.to[mid];
        Z.ph[i] = uint8_t((Y.ph[i] + X.ph[mid]) % 5);
      }
      return Z;
    };
    Mon625 L[5], Ls[5][5];
    for (int m = 0; m < 5; ++m) {
      for (int i = 0; i < 625; ++i) {
        L[m].to[i] = B_to[m][i];
        int s = 0;
        for (int k = 0; k < 13; ++k) s += B_apart[m][i][k] * c[k];
        L[m].ph[i] = uint8_t(s % 5);
        Ls[m][0].to[i] = i; Ls[m][0].ph[i] = 0;
      }
      for (int s = 1; s < 5; ++s) Ls[m][s] = mul_L(Ls[m][s - 1], L[m]);
    }
    int cyc_col[4][625], cyc_ph[4][625];
    for (int j = 1; j <= 3; ++j) {
      fill(cyc_col[j], cyc_col[j] + 625, -1);
      int nc = 0;
      for (int i = 0; i < 625; ++i) if (cyc_col[j][i] == -1) {
        int cur = i, p = 0;
        for (int st = 0; st < 5; ++st) {
          cyc_col[j][cur] = (j - 1) * 125 + nc;
          cyc_ph[j][cur] = p;
          p = (p + L[j].ph[cur]) % 5;
          cur = L[j].to[cur];
        }
        assert(cur == i && p == 0);
        ++nc;
      }
      assert(nc == 125);
    }
    vector<SpRow> rows(2500);
    for (int s = 1; s <= 4; ++s) {
      Mon625 P4 = Ls[4][s];
      Mon625 P43 = mul_L(P4, Ls[3][s]);
      Mon625 P432 = mul_L(P43, Ls[2][s]);
      const Mon625* Op[4] = {nullptr, &P432, &P43, &P4};
      int base_r = (s - 1) * 625;
      for (int j = 1; j <= 3; ++j) {
        const Mon625& M = *Op[j];
        for (int i = 0; i < 625; ++i) {
          uint16_t col = uint16_t(cyc_col[j][i]);
          uint8_t ph = uint8_t(cyc_ph[j][i]);
          SpRow& r1 = rows[base_r + i];
          r1.t[r1.len++] = {col, +1, ph};
          SpRow& r2 = rows[base_r + M.to[i]];
          r2.t[r2.len++] = {col, -1, uint8_t((ph + M.ph[i]) % 5)};
        }
      }
    }
    UBig g(0);
    int used = 0;
    for (int att = 0; att < 6; ++att) {
      vector<int> sel = select_pivot_rows(375, rows, att * 521, primes[att % 5]);
      assert((int)sel.size() == 375);
      UBig nm = minor_norm_stripped(375, rows, sel, primes, 23);
      if (nm.is_zero()) continue;
      ++used;
      g = g.is_zero() ? nm : gcd_ubig(g, nm);
      if (g.is_one()) break;
    }
    assert(!g.is_zero());
    if (g.is_one()) {
      #ifdef _OPENMP
      #pragma omp atomic
      #endif
      ++min4_hist[used];
    } else {
      auto fac = factor_ubig_residual(g);
      if (fac != vector<uint64_t>{11ULL}) ++resolved4_non11;
      for (uint64_t ell : fac)
        assert(full_rank_all_roots_mod_prime(375, rows, ell));
      ++resolved_via_fld;
    }
  }
  if (deep) {
    assert(resolved_via_fld == 107 && resolved4_non11 == 1);
    assert(min4_hist[1] == 0 && min4_hist[2] == 2608 && min4_hist[3] == 472 &&
           min4_hist[4] == 147 && min4_hist[5] == 58 && min4_hist[6] == 20);
  }
  cout << "  [3C] Certified all " << good4_reps.size() << " / " << good4_reps.size()
       << " 4-pair 375x375 systems across all primes ell != 5 (split-residual F_{l^d} checks="
       << resolved_via_fld << ", non11=" << resolved4_non11
       << ", hist=[1:" << min4_hist[1] << ",2:" << min4_hist[2] << ",3:" << min4_hist[3]
       << ",4:" << min4_hist[4] << ",5:" << min4_hist[5] << ",6:" << min4_hist[6] << "])!\n" << flush;

  // [3D] Certify all nonconsecutive 3-pair (11010) orbits via 500x125 5-cycle norm + monomial loop:
  int resolved3_fld = 0;
  int min3_hist[7]{};
  #ifdef _OPENMP
  #pragma omp parallel for schedule(dynamic) reduction(+:resolved3_fld)
  #endif
  for (size_t oi = 0; oi < split3_reps.size(); ++oi) {
    const Char13& c = split3_reps[oi];
    struct Mon625 { array<int, 625> to; array<uint8_t, 625> ph; };
    auto mul_L = [](const Mon625& X, const Mon625& Y) {
      Mon625 Z{};
      for (int i = 0; i < 625; ++i) {
        int mid = Y.to[i];
        Z.to[i] = X.to[mid];
        Z.ph[i] = uint8_t((Y.ph[i] + X.ph[mid]) % 5);
      }
      return Z;
    };
    Mon625 L[5], Ls[5][5];
    for (int m = 0; m < 5; ++m) {
      for (int i = 0; i < 625; ++i) {
        L[m].to[i] = B_to[m][i];
        int s = 0;
        for (int k = 0; k < 13; ++k) s += B_apart[m][i][k] * c[k];
        L[m].ph[i] = uint8_t(s % 5);
        Ls[m][0].to[i] = i; Ls[m][0].ph[i] = 0;
      }
      for (int s = 1; s < 5; ++s) Ls[m][s] = mul_L(Ls[m][s - 1], L[m]);
    }
    // 1) Pure-monomial Fix(P_1..P_4) == {0} across every characteristic ell != 5:
    Mon625 Ps[5];
    for (int s = 1; s <= 4; ++s) Ps[s] = mul_L(Ls[4][s], Ls[3][s]);
    int comp_ph[625];
    fill(comp_ph, comp_ph + 625, -1);
    for (int st = 0; st < 625; ++st) if (comp_ph[st] == -1) {
      comp_ph[st] = 0;
      vector<int> q = {st};
      bool conflict = false;
      for (size_t qi = 0; qi < q.size(); ++qi) {
        int u = q[qi];
        for (int s = 1; s <= 4; ++s) {
          int v = Ps[s].to[u];
          int np = (comp_ph[u] + Ps[s].ph[u]) % 5;
          if (comp_ph[v] == -1) { comp_ph[v] = np; q.push_back(v); }
          else if (comp_ph[v] != np) conflict = true;
        }
      }
      assert(conflict);
    }
    // 2) Parameterize v_1 in Fix(L_1) (125 cols) and build the 500x125 cycle-norm system
    // N_s (I - L_4^s L_3^s L_2^s) v_1 = 0 (Hadamard |c_m| <= 1.6 * 10^125 < 2^417, 16 primes > 2^478):
    int cyc1[625], ph1[625];
    fill(cyc1, cyc1 + 625, -1);
    int nc1 = 0;
    for (int i = 0; i < 625; ++i) if (cyc1[i] == -1) {
      int cur = i, p = 0;
      for (int st = 0; st < 5; ++st) {
        cyc1[cur] = nc1;
        ph1[cur] = p;
        p = (p + L[1].ph[cur]) % 5;
        cur = L[1].to[cur];
      }
      assert(cur == i && p == 0);
      ++nc1;
    }
    assert(nc1 == 125);
    vector<SpRow> rows125;
    rows125.reserve(500);
    for (int s = 1; s <= 4; ++s) {
      Mon625 Qs = mul_L(Ps[s], Ls[2][s]);
      Mon625 Pt[5], PtQ[5];
      for (int i = 0; i < 625; ++i) { Pt[0].to[i] = i; Pt[0].ph[i] = 0; }
      for (int t = 1; t < 5; ++t) Pt[t] = mul_L(Pt[t - 1], Ps[s]);
      Mon625 P5 = mul_L(Pt[4], Ps[s]);
      for (int i = 0; i < 625; ++i) assert(P5.to[i] == i && P5.ph[i] == 0);
      for (int t = 0; t < 5; ++t) PtQ[t] = mul_L(Pt[t], Qs);
      vector<SpRow> srows(625);
      for (int t = 0; t < 5; ++t) {
        for (int i = 0; i < 625; ++i) {
          uint16_t col = uint16_t(cyc1[i]);
          uint8_t ph = uint8_t(ph1[i]);
          SpRow& r1 = srows[Pt[t].to[i]];
          r1.t[r1.len++] = {col, +1, uint8_t((ph + Pt[t].ph[i]) % 5)};
          SpRow& r2 = srows[PtQ[t].to[i]];
          r2.t[r2.len++] = {col, -1, uint8_t((ph + PtQ[t].ph[i]) % 5)};
        }
      }
      vector<uint8_t> seen_p(625, 0);
      int ncyc = 0;
      for (int i = 0; i < 625; ++i) if (!seen_p[i]) {
        int cur = i;
        for (int st = 0; st < 5; ++st) { seen_p[cur] = 1; cur = Ps[s].to[cur]; }
        rows125.push_back(srows[i]);
        ++ncyc;
      }
      assert(ncyc == 125);
    }
    assert(rows125.size() == 500);
    UBig g(0);
    int used = 0;
    for (int att = 0; att < 6; ++att) {
      vector<int> sel = select_pivot_rows(125, rows125, att * 131, primes[att % 5]);
      assert((int)sel.size() == 125);
      UBig nm = minor_norm_stripped(125, rows125, sel, primes, 16);
      if (nm.is_zero()) continue;
      ++used;
      g = g.is_zero() ? nm : gcd_ubig(g, nm);
      if (g.is_one()) break;
    }
    assert(!g.is_zero());
    if (g.is_one()) {
      #ifdef _OPENMP
      #pragma omp atomic
      #endif
      ++min3_hist[used];
    } else {
      auto fac = factor_ubig_residual(g);
      assert((fac == vector<uint64_t>{11ULL}));
      for (uint64_t ell : fac)
        assert(full_rank_all_roots_mod_prime(125, rows125, ell));
      ++resolved3_fld;
    }
  }
  if (deep) {
    assert(resolved3_fld == 6);
    assert(min3_hist[1] == 126 && min3_hist[2] == 522 && min3_hist[3] == 114 &&
           min3_hist[4] == 51 && min3_hist[5] == 15 && min3_hist[6] == 9);
  }
  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "  [3D] Certified all " << split3_reps.size() << " / " << split3_reps.size()
       << " nonconsecutive 3-pair (11010) 500x125 systems across all primes ell != 5 (split-11 F_11 full-rank checks="
       << resolved3_fld << ", hist=[1:" << min3_hist[1] << ",2:" << min3_hist[2]
       << ",3:" << min3_hist[3] << ",4:" << min3_hist[4] << ",5:" << min3_hist[5]
       << ",6:" << min3_hist[6] << "], " << sec << "s)!\n" << flush;
}

} // namespace Part3

} // namespace

int main(int argc, char** argv) {
  bool deep = false;
  for (int i = 1; i < argc; ++i)
    if (string(argv[i]) == "--deep") deep = true;
  Part1::run(deep);
  Part2::run(deep);
  Part3::run(deep);
  cout << "=== ALL MIRROR-PEAK, PRO-5 STABILIZATION, AND CLASS-7 AUDITS VERIFIED ("
       << (deep ? "--deep" : "default") << ") ===\n";
  return 0;
}
