// sos_sdp.cpp — Zero-dependency C++17 Spectral SOS/SDP Cutting-Plane Solver for B(2,5) Finiteness (Route 1)
// Deposited by gemini-a631, task #835 (follow-up to #810).
//
// Mathematical problem (research/burnside-5/notes/TWELVE.md & INTEGRAL.md):
//   Let p = [b, a], q = [p, a], c = a^-2 q a^2, d = a^-3 q a^3, V = <c, d> <= B(2,5),
//   Delta = 8*1 - (c + c^2 + c^-2 + c^-1 + d + d^2 + d^-2 + d^-1), and L = 3*Delta^2 - 8*Delta in Q[V].
//   Minimizing over G >= 0 (symmetric PSD Gram matrix on a basis B subset F_2) and lambda in R:
//       rho(G, lambda) = lambda + || A(G) - lambda * e_1 - L ||_1    (aggregated modulo verified F_2^5 equalities)
//   Because the Gram map (i, j) -> class(b_i^-1 * b_j) partitions the m x m entries into disjoint classes,
//   A * A^T = diag(d_k) is diagonal! Each ADMM iteration therefore runs in closed form:
//     - (G, lambda, e)-update: O(m^2 + K) exact L1 soft-thresholding + exact affine projection
//     - X-update:              O(m^3) exact Jacobi cyclic symmetric eigendecomposition -> PSD cone
//     - Dual separator:        ranks R(2,5)-equivalent unmerged pairs by dual multiplier gap |y_k1 - y_k2|
//
// Output JSON is rounded to an integer Gram matrix and verified / factored via exact arbitrary-precision
// rational LDL^T in finiteness/sos_pincer.py (zero floating-point trust in any certified bound!).
//
// Build:
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread engine/sos_sdp.cpp -o sos_sdp

#include "hww34.hpp"

#include <algorithm>
#include <array>
#include <cerrno>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <sys/stat.h>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

namespace sos_sdp {

static inline int inv_let(int c) { return c ^ 2; }

static string encode_word(const string &s) {
  if (s.empty()) return "";
  const bool all_ab = (s.find_first_not_of("abAB") == string::npos);
  const bool all_xy = (s.find_first_not_of("xyXY") == string::npos);
  if (!all_ab && !all_xy) {
    cerr << "ERROR: word must use a single alphabet ('abAB' or 'xyXY'), got: " << s << "\n";
    std::exit(2);
  }
  string out;
  out.reserve(s.size());
  for (char ch : s) {
    if (ch == 'a' || ch == 'x') out.push_back(char(0));
    else if (ch == 'b' || ch == 'y') out.push_back(char(1));
    else if (ch == 'A' || ch == 'X') out.push_back(char(2));
    else out.push_back(char(3));
  }
  return out;
}

static string decode_word(const string &w) {
  static constexpr char kLut[4] = {'a', 'b', 'A', 'B'};
  string out;
  out.reserve(w.size());
  for (unsigned char c : w) out.push_back(kLut[c & 3]);
  return out;
}

static string inv_word(const string &w) {
  string out(w.size(), '\0');
  for (size_t i = 0; i < w.size(); ++i) out[i] = char(inv_let(uint8_t(w[w.size() - 1 - i])));
  return out;
}

static string free_reduce(const string &w) {
  string r;
  r.reserve(w.size());
  for (char c : w) {
    if (!r.empty() && inv_let(uint8_t(r.back())) == int(uint8_t(c))) r.pop_back();
    else r.push_back(c);
  }
  return r;
}

static string comm_w(const string &x, const string &y) {
  return free_reduce(inv_word(x) + inv_word(y) + x + y);
}

static string conj_w(const string &x, const string &g) {
  return free_reduce(inv_word(g) + x + g);
}

static string pow_w(const string &x, int k) {
  if (k == 0) return "";
  string base = (k > 0) ? x : inv_word(x);
  int n = std::abs(k);
  string out;
  out.reserve(base.size() * n);
  for (int i = 0; i < n; ++i) out += base;
  return free_reduce(out);
}

// Verified fifth-power equality: u * v^-1 == prod_j r_j^5 in F_2
struct VerifiedEquality {
  string u; // encoded freely reduced
  string v; // encoded freely reduced
  vector<string> roots; // encoded freely reduced roots r_j
};

static bool verify_equality(const VerifiedEquality &eq) {
  string prod;
  for (const auto &r : eq.roots) {
    string r5 = pow_w(r, 5);
    prod = free_reduce(prod + r5);
  }
  return free_reduce(eq.u + inv_word(eq.v)) == prod;
}

// Minimal strict JSON string/array parser for --equalities file:
// Expected format: [ ["u", "v", ["r1", "r2", ...]], ... ]
struct JsonCursor {
  const string &s;
  size_t pos = 0;

  void skip_ws() {
    while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\t' || s[pos] == '\n' || s[pos] == '\r')) ++pos;
  }
  bool expect(char ch) {
    skip_ws();
    if (pos >= s.size() || s[pos] != ch) return false;
    ++pos;
    return true;
  }
  bool parse_string(string &out) {
    skip_ws();
    if (pos >= s.size() || s[pos] != '"') return false;
    ++pos;
    out.clear();
    while (pos < s.size() && s[pos] != '"') {
      if (s[pos] == '\\') return false; // word strings contain no escape sequences
      out.push_back(s[pos++]);
    }
    if (pos >= s.size() || s[pos] != '"') return false;
    ++pos;
    return true;
  }
};

static bool load_equalities_json(const string &path, vector<VerifiedEquality> &out) {
  ifstream ifs(path);
  if (!ifs) return false;
  stringstream ss;
  ss << ifs.rdbuf();
  string content = ss.str();
  JsonCursor cur{content, 0};
  if (!cur.expect('[')) return false;
  cur.skip_ws();
  if (cur.pos < content.size() && content[cur.pos] == ']') {
    ++cur.pos;
    cur.skip_ws();
    return cur.pos == content.size();
  }
  while (true) {
    if (!cur.expect('[')) return false;
    string u_s, v_s;
    if (!cur.parse_string(u_s)) return false;
    if (!cur.expect(',')) return false;
    if (!cur.parse_string(v_s)) return false;
    if (!cur.expect(',')) return false;
    if (!cur.expect('[')) return false;
    vector<string> roots;
    cur.skip_ws();
    if (cur.pos < content.size() && content[cur.pos] == ']') {
      ++cur.pos;
    } else {
      while (true) {
        string r_s;
        if (!cur.parse_string(r_s)) return false;
        roots.push_back(free_reduce(encode_word(r_s)));
        cur.skip_ws();
        if (cur.pos < content.size() && content[cur.pos] == ',') {
          ++cur.pos;
          continue;
        }
        if (!cur.expect(']')) return false;
        break;
      }
    }
    if (!cur.expect(']')) return false;
    VerifiedEquality eq{free_reduce(encode_word(u_s)), free_reduce(encode_word(v_s)), std::move(roots)};
    if (!verify_equality(eq)) {
      cerr << "ERROR: unverified fifth-power equality in " << path << ": " << u_s << " != " << v_s << "\n";
      return false;
    }
    out.push_back(std::move(eq));
    cur.skip_ws();
    if (cur.pos < content.size() && content[cur.pos] == ',') {
      ++cur.pos;
      continue;
    }
    if (!cur.expect(']')) return false;
    break;
  }
  cur.skip_ws();
  return cur.pos == content.size();
}

// Exact Jacobi cyclic eigendecomposition for symmetric m x m matrix A (stored row-major).
// Returns eigenvalues in `evals` and orthogonal eigenvectors (columns of `V`, row-major V[r*m + c]).
static void jacobi_symmetric_eigen(int m, vector<double> A, vector<double> &evals, vector<double> &V) {
  V.assign(size_t(m) * m, 0.0);
  for (int i = 0; i < m; ++i) V[size_t(i) * m + i] = 1.0;

  const int max_sweeps = 60;
  for (int sweep = 0; sweep < max_sweeps; ++sweep) {
    double max_off = 0.0;
    for (int p = 0; p < m; ++p) {
      for (int q = p + 1; q < m; ++q) {
        double apq = std::abs(A[size_t(p) * m + q]);
        if (apq > max_off) max_off = apq;
      }
    }
    if (max_off < 1e-13) break;

    for (int p = 0; p < m; ++p) {
      for (int q = p + 1; q < m; ++q) {
        double apq = A[size_t(p) * m + q];
        if (std::abs(apq) <= 1e-15) continue;
        double app = A[size_t(p) * m + p];
        double aqq = A[size_t(q) * m + q];
        double tau = (aqq - app) / (2.0 * apq);
        double t = (tau >= 0.0) ? (1.0 / (tau + std::sqrt(1.0 + tau * tau)))
                                : (-1.0 / (-tau + std::sqrt(1.0 + tau * tau)));
        double c = 1.0 / std::sqrt(1.0 + t * t);
        double s = t * c;

        A[size_t(p) * m + p] = app - t * apq;
        A[size_t(q) * m + q] = aqq + t * apq;
        A[size_t(p) * m + q] = 0.0;
        A[size_t(q) * m + p] = 0.0;

        for (int k = 0; k < m; ++k) {
          if (k == p || k == q) continue;
          double akp = A[size_t(k) * m + p];
          double akq = A[size_t(k) * m + q];
          double nkp = c * akp - s * akq;
          double nkq = s * akp + c * akq;
          A[size_t(k) * m + p] = nkp;
          A[size_t(p) * m + k] = nkp;
          A[size_t(k) * m + q] = nkq;
          A[size_t(q) * m + k] = nkq;
        }
        for (int k = 0; k < m; ++k) {
          double vkp = V[size_t(k) * m + p];
          double vkq = V[size_t(k) * m + q];
          V[size_t(k) * m + p] = c * vkp - s * vkq;
          V[size_t(k) * m + q] = s * vkp + c * vkq;
        }
      }
    }
  }
  evals.resize(m);
  for (int i = 0; i < m; ++i) evals[i] = A[size_t(i) * m + i];
}

static void project_psd(int m, const vector<double> &M, vector<double> &X_out, double min_eig = 0.0) {
  vector<double> sym(size_t(m) * m);
  for (int i = 0; i < m; ++i) {
    sym[size_t(i) * m + i] = M[size_t(i) * m + i];
    for (int j = i + 1; j < m; ++j) {
      double avg = 0.5 * (M[size_t(i) * m + j] + M[size_t(j) * m + i]);
      sym[size_t(i) * m + j] = avg;
      sym[size_t(j) * m + i] = avg;
    }
  }
  vector<double> evals, V;
  jacobi_symmetric_eigen(m, sym, evals, V);

  X_out.assign(size_t(m) * m, 0.0);
  for (int r = 0; r < m; ++r) {
    double ev = evals[r];
    if (ev <= min_eig) continue;
    for (int i = 0; i < m; ++i) {
      double vi = ev * V[size_t(i) * m + r];
      for (int j = i; j < m; ++j) {
        X_out[size_t(i) * m + j] += vi * V[size_t(j) * m + r];
      }
    }
  }
  for (int i = 0; i < m; ++i) {
    for (int j = i + 1; j < m; ++j) {
      X_out[size_t(j) * m + i] = X_out[size_t(i) * m + j];
    }
  }
}

struct DualCut {
  string lhs;
  string rhs;
  int diff_len;
  double dual_gap;
  double residual_sum;
};

struct SdpResult {
  string target_mode = "L";
  int m = 0;
  int num_classes = 0;
  int num_equalities = 0;
  int iters = 0;
  double lambda = 0.0;
  double l1_err = 0.0;
  double rho = 0.0;
  double min_eig = 0.0;
  vector<string> basis;
  vector<double> X; // PSD Gram matrix (m x m)
  vector<VerifiedEquality> equalities;
  vector<DualCut> top_cuts;
};

struct UnionFind {
  vector<int> p;
  explicit UnionFind(int n = 0) : p(n) { iota(p.begin(), p.end(), 0); }
  int find(int x) {
    while (p[x] != x) {
      p[x] = p[p[x]];
      x = p[x];
    }
    return x;
  }
  void unite(int a, int b) {
    a = find(a);
    b = find(b);
    if (a != b) {
      if (a < b) p[b] = a;
      else p[a] = b;
    }
  }
};

using SylWord = vector<pair<int, int>>; // (0 for c / 1 for d, nonzero integer exponent)

static SylWord syl_concat(const SylWord &a, const SylWord &b) {
  SylWord out = a;
  for (const auto &[g, e] : b) {
    if (e == 0) continue;
    if (!out.empty() && out.back().first == g) {
      out.back().second += e;
      if (out.back().second == 0) out.pop_back();
    } else {
      out.push_back({g, e});
    }
  }
  return out;
}

static SylWord syl_inv(const SylWord &a) {
  SylWord out;
  out.reserve(a.size());
  for (auto it = a.rbegin(); it != a.rend(); ++it) out.push_back({it->first, -it->second});
  return out;
}

static string syl_to_f2(const SylWord &sw, const string &c, const string &d) {
  string out;
  for (const auto &[g, e] : sw) out += pow_w(g == 0 ? c : d, e);
  return free_reduce(out);
}

// Reduce any {c,d} syllable word to balanced exponents in {-2,-1,1,2} modulo c^5 = d^5 = 1,
// returning an exact verified F_2 fifth-power proof: w_raw * w_bal^-1 == prod_j r_j^5.
static VerifiedEquality prove_syl_balance(const SylWord &raw_sw, const string &c, const string &d) {
  SylWord cur = raw_sw;
  string u_raw = syl_to_f2(cur, c, d);
  vector<string> roots;
  bool changed = true;
  while (changed) {
    changed = false;
    for (size_t idx = 0; idx < cur.size(); ++idx) {
      int g = cur[idx].first;
      int e = cur[idx].second;
      if (e >= 3 || e <= -3) {
        int step = (e >= 3) ? -5 : 5;
        SylWord pref(cur.begin(), cur.begin() + idx);
        string h = syl_to_f2(pref, c, d);
        string gen_w = (g == 0) ? c : d;
        // Replacing g^e by g^{e+step} multiplies on the left by h * g^{-step} * h^-1 = (h * g^{+-1} * h^-1)^5
        string signed_gen = (step < 0) ? gen_w : inv_word(gen_w);
        roots.push_back(conj_w(signed_gen, inv_word(h)));
        cur[idx].second += step;
        if (cur[idx].second == 0) {
          SylWord next;
          for (size_t j = 0; j < cur.size(); ++j) {
            if (j == idx) continue;
            next = syl_concat(next, {cur[j]});
          }
          cur.swap(next);
        }
        changed = true;
        break;
      }
    }
  }
  // Because each step replaces w_k by w_{k+1} = r_k^{-5} * w_k => w_k = r_k^5 * w_{k+1},
  // w_0 * w_T^-1 = r_0^5 * r_1^5 * ... * r_{T-1}^5!
  string v_bal = syl_to_f2(cur, c, d);
  return VerifiedEquality{u_raw, v_bal, std::move(roots)};
}

static SdpResult solve_sos_sdp(
    const string &basis_mode,
    const string &target_mode,
    const vector<VerifiedEquality> &extra_eqs,
    bool auto_c5_d5,
    bool auto_cd_fifths,
    bool oracle_r25_diagnostic,
    int max_iters,
    double admm_rho) {
  if (target_mode != "L" && target_mode != "W") {
    cerr << "ERROR: unknown --target mode '" << target_mode << "' (expected L or W)\n";
    std::exit(2);
  }
  // Build c = q^{a^2}, d = q^{a^3}
  const string a = encode_word("a");
  const string b = encode_word("b");
  const string p = comm_w(b, a);
  const string q = comm_w(p, a);
  const string c = conj_w(q, pow_w(a, 2));
  const string d = conj_w(q, pow_w(a, 3));

  const array<int, 5> bal_exp = {0, 1, 2, -2, -1};
  array<string, 5> c_pows = {"", c, pow_w(c, 2), pow_w(c, -2), pow_w(c, -1)};
  array<string, 5> d_pows = {"", d, pow_w(d, 2), pow_w(d, -2), pow_w(d, -1)};

  // Build basis B (tracking syllable form for pure {c,d} basis words)
  vector<string> basis;
  vector<SylWord> basis_syl;
  vector<bool> basis_is_cd;
  auto add_basis = [&](const string &w, bool is_cd, const SylWord &sw) {
    string r = free_reduce(w);
    if (find(basis.begin(), basis.end(), r) == basis.end()) {
      basis.push_back(r);
      basis_is_cd.push_back(is_cd);
      basis_syl.push_back(sw);
    }
  };
  add_basis("", true, {});
  for (int i = 1; i < 5; ++i) add_basis(c_pows[i], true, {{0, bal_exp[i]}});
  for (int i = 1; i < 5; ++i) add_basis(d_pows[i], true, {{1, bal_exp[i]}});
  if (basis_mode == "v2") {
    for (int i = 1; i < 5; ++i)
      for (int j = 1; j < 5; ++j)
        add_basis(c_pows[i] + d_pows[j], true, {{0, bal_exp[i]}, {1, bal_exp[j]}});
    for (int j = 1; j < 5; ++j)
      for (int i = 1; i < 5; ++i)
        add_basis(d_pows[j] + c_pows[i], true, {{1, bal_exp[j]}, {0, bal_exp[i]}});
  } else if (basis_mode == "v1a") {
    add_basis(a, false, {});
    add_basis(inv_word(a), false, {});
    add_basis(b, false, {});
    add_basis(inv_word(b), false, {});
  } else if (basis_mode != "v1") {
    cerr << "ERROR: unknown --basis mode '" << basis_mode << "' (expected v1, v1a, or v2)\n";
    std::exit(2);
  }
  const int m = int(basis.size());

  // Build target operator (L = 3*Delta^2 - 8*Delta or W = 12*X^2 - 217*X + 785) in Q[F_2],
  // tracking syllable forms so auto_c5_d5 generates exact verified F_2 proofs for every c^5/d^5 merge.
  using SylPoly = map<SylWord, double>;
  auto syl_mul = [](const SylPoly &P, const SylPoly &Q) -> SylPoly {
    SylPoly R;
    for (const auto &[w1, v1] : P) {
      if (std::abs(v1) <= 1e-15) continue;
      for (const auto &[w2, v2] : Q) {
        if (std::abs(v2) <= 1e-15) continue;
        R[syl_concat(w1, w2)] += v1 * v2;
      }
    }
    return R;
  };
  SylPoly Delta_s;
  Delta_s[{}] = 8.0;
  for (int i = 1; i < 5; ++i) {
    Delta_s[{{0, bal_exp[i]}}] -= 1.0;
    Delta_s[{{1, bal_exp[i]}}] -= 1.0;
  }
  SylPoly X_s;
  SylPoly target_s;
  if (target_mode == "L") {
    SylPoly D2 = syl_mul(Delta_s, Delta_s);
    for (const auto &[sw, v] : D2) target_s[sw] += 3.0 * v;
    for (const auto &[sw, v] : Delta_s) target_s[sw] -= 8.0 * v;
  } else {
    SylPoly A_s;
    A_s[{}] = 5.0;
    for (const auto &[sw, v] : Delta_s) A_s[sw] -= v;
    X_s = syl_mul(A_s, A_s);
    SylPoly X2 = syl_mul(X_s, X_s);
    for (const auto &[sw, v] : X2) target_s[sw] += 12.0 * v;
    for (const auto &[sw, v] : X_s) target_s[sw] -= 217.0 * v;
    target_s[{}] += 785.0;
  }

  unordered_map<string, double> L_raw;
  map<string, SylWord> cd_word_syl;
  for (const auto &[sw, val] : target_s) {
    if (std::abs(val) <= 1e-12) continue;
    string fw = syl_to_f2(sw, c, d);
    L_raw[fw] += val;
    cd_word_syl.emplace(fw, sw);
  }

  // Collect all words appearing in supp(target) and B^-1 * B
  unordered_map<string, int> word_to_id;
  vector<string> id_to_word;
  auto get_wid = [&](const string &w) -> int {
    auto it = word_to_id.find(w);
    if (it != word_to_id.end()) return it->second;
    int id = int(id_to_word.size());
    word_to_id[w] = id;
    id_to_word.push_back(w);
    return id;
  };
  get_wid("");
  for (const auto &[w, val] : L_raw) {
    if (std::abs(val) > 1e-12) get_wid(w);
  }
  vector<int> prod_wid(size_t(m) * m);
  for (int i = 0; i < m; ++i) {
    string bi_inv = inv_word(basis[i]);
    SylWord bi_syl_inv = basis_is_cd[i] ? syl_inv(basis_syl[i]) : SylWord{};
    for (int j = 0; j < m; ++j) {
      string pw_s = free_reduce(bi_inv + basis[j]);
      prod_wid[size_t(i) * m + j] = get_wid(pw_s);
      if (basis_is_cd[i] && basis_is_cd[j]) {
        cd_word_syl.emplace(pw_s, syl_concat(bi_syl_inv, basis_syl[j]));
      }
    }
  }
  // Ensure balanced targets of every tracked {c,d} word exist in the universe when auto_c5_d5 is on
  vector<VerifiedEquality> syl_balance_eqs;
  if (auto_c5_d5) {
    for (const auto &[fw, sw] : cd_word_syl) {
      auto eq = prove_syl_balance(sw, c, d);
      if (!eq.roots.empty()) {
        get_wid(eq.u);
        get_wid(eq.v);
        syl_balance_eqs.push_back(std::move(eq));
      }
    }
  }

  // Assemble all verified fifth-power equalities (auto-verified!)
  vector<VerifiedEquality> all_eqs = extra_eqs;
  // Pre-build a set of exact fifth-power relators r^5 = 1 that can reduce words in the universe!
  vector<string> fifth_roots;
  if (auto_c5_d5) {
    fifth_roots.push_back(c);
    fifth_roots.push_back(d);
  }
  if (auto_cd_fifths) {
    for (int i : {1, 2}) {
      for (int j : {1, 2, 3, 4}) {
        int jj = (j <= 2) ? j : (j - 5);
        fifth_roots.push_back(free_reduce(pow_w(c, i) + pow_w(d, jj)));
      }
    }
  }

  // Discover exact single-fifth-power word merges among the universe `id_to_word`!
  // For each universe word w and each root r in fifth_roots, check if w * r^{+-5} or r^{+-5} * w (or
  // prefix-conjugated h r^{+-5} h^-1 w for short prefixes h of w) lands in `word_to_id`!
  set<pair<int, int>> recorded_pairs;
  UnionFind uf(int(id_to_word.size()));

  auto register_eq = [&](const VerifiedEquality &eq) {
    if (!verify_equality(eq)) {
      cerr << "INTERNAL ERROR: generated equality failed exact F_2 check!\n";
      std::exit(2);
    }
    auto it1 = word_to_id.find(eq.u);
    auto it2 = word_to_id.find(eq.v);
    if (it1 == word_to_id.end() || it2 == word_to_id.end()) return;
    int id1 = it1->second, id2 = it2->second;
    if (uf.find(id1) == uf.find(id2)) return;
    int lo = min(id1, id2), hi = max(id1, id2);
    if (!recorded_pairs.insert({lo, hi}).second) return;
    uf.unite(id1, id2);
    all_eqs.push_back(eq);
  };

  // First apply user-supplied equalities (and their left/right translates if both endpoints exist in universe)
  for (const auto &eq : extra_eqs) {
    auto it1 = word_to_id.find(eq.u);
    auto it2 = word_to_id.find(eq.v);
    if (it1 != word_to_id.end() && it2 != word_to_id.end()) {
      uf.unite(it1->second, it2->second);
    }
  }
  // Apply exact verified syllable-balancing c^5 = d^5 = 1 equalities across supp(target) U B^-1*B
  for (const auto &eq : syl_balance_eqs) {
    register_eq(eq);
  }

  // Automatic verified fifth-power equalities on c^5, d^5, and (c^i d^j)^5 inside the universe:
  // If w' = free_reduce(u + inv(v)) equals h * r^{+-5} * h^-1, we prove u * v^-1 = (h r^{+-1} h^-1)^5!
  // Even faster: for each word v in universe and each root r (and its cyclic rotations in {c,d} products),
  // test u = free_reduce(r^{+-5} * v) and u = free_reduce(v * r^{+-5}) (since v * r^5 * v^-1 = (v r v^-1)^5)
  // AND interior splits v = h * t -> h * r^{+-5} * t (where u * v^-1 = (h r^{+-1} h^-1)^5)!
  vector<pair<string, string>> signed_roots; // (root, root^5)
  for (const auto &r : fifth_roots) {
    string ri = inv_word(r);
    signed_roots.push_back({r, pow_w(r, 5)});
    signed_roots.push_back({ri, pow_w(ri, 5)});
  }
  const int n_univ = int(id_to_word.size());
  for (int vid = 0; vid < n_univ; ++vid) {
    const string &v = id_to_word[vid];
    for (const auto &[rt, rt5] : signed_roots) {
      // Left multiply: u = rt5 * v => u * v^-1 = rt^5
      string u_l = free_reduce(rt5 + v);
      if (word_to_id.count(u_l)) {
        register_eq(VerifiedEquality{u_l, v, {rt}});
      }
      // Right multiply: u = v * rt5 => u * v^-1 = (v * rt * v^-1)^5
      string u_r = free_reduce(v + rt5);
      if (word_to_id.count(u_r)) {
        register_eq(VerifiedEquality{u_r, v, {conj_w(rt, inv_word(v))}});
      }
      // Middle insertion at c/d-word boundaries for basis v2: v = c^i * d^j * ... (test prefix h in basis)
      if (basis_mode == "v2" && auto_c5_d5 && (rt == c || rt == inv_word(c) || rt == d || rt == inv_word(d))) {
        for (int bi = 1; bi < min(m, 9); ++bi) {
          const string &h = basis[bi];
          if (v.size() >= h.size() && v.compare(0, h.size(), h) == 0) {
            string u_m = free_reduce(h + rt5 + v.substr(h.size()));
            if (word_to_id.count(u_m)) {
              register_eq(VerifiedEquality{u_m, v, {conj_w(rt, inv_word(h))}});
            }
          }
        }
      }
    }
  }

  // Optional diagnostic-only oracle mode: merge all R(2,5)-equivalent classes to measure the exact
  // theoretical floor achievable on this basis B (NEVER an unconditional B(2,5) proof!).
  hww34::Collector hww;
  hww.init(1);
  if (oracle_r25_diagnostic) {
    map<hww34::Vec, int> first_by_hww;
    for (int wid = 0; wid < n_univ; ++wid) {
      hww34::Vec v = {};
      for (unsigned char ch : id_to_word[wid]) hww.mul_let(v, ch);
      auto [it, ins] = first_by_hww.emplace(v, wid);
      if (!ins) uf.unite(wid, it->second);
    }
  }

  // Compress equivalence classes
  unordered_map<int, int> root_to_cls;
  vector<string> cls_rep;
  auto get_cls = [&](int wid) -> int {
    int r = uf.find(wid);
    auto it = root_to_cls.find(r);
    if (it != root_to_cls.end()) return it->second;
    int cid = int(cls_rep.size());
    root_to_cls[r] = cid;
    cls_rep.push_back(id_to_word[r]);
    return cid;
  };
  const int cls_id0 = get_cls(word_to_id[""]);
  vector<int> prod_cls(size_t(m) * m);
  for (size_t idx = 0; idx < prod_wid.size(); ++idx) {
    prod_cls[idx] = get_cls(prod_wid[idx]);
  }
  for (const auto &[w, val] : L_raw) {
    if (std::abs(val) > 1e-12) get_cls(word_to_id[w]);
  }

  const int K = int(cls_rep.size());
  vector<double> ell(K, 0.0);
  for (const auto &[w, val] : L_raw) {
    if (std::abs(val) > 1e-12) ell[get_cls(word_to_id[w])] += val;
  }
  vector<int> cls_deg(K, 0);
  for (int cid : prod_cls) cls_deg[cid] += 1;

  // Initialize X at the exact baseline Gram matrix on basis B:
  //   target L: xi = (3*Delta - 4) / sqrt(3)  (cost 16/3 = 5.333333, L1 = 0)
  //   target W: xi = (24*X_bal - 217) / sqrt(48) on v2 (cost 9409/48 = 196.020833, L1 = 0 when auto_c5_d5)
  vector<double> xi0(m, 0.0);
  if (target_mode == "L") {
    const double inv_s3 = 1.0 / std::sqrt(3.0);
    xi0[0] = 20.0 * inv_s3;
    for (int i = 1; i < min(m, 9); ++i) xi0[i] = -3.0 * inv_s3;
  } else {
    unordered_map<string, int> basis_idx;
    for (int i = 0; i < m; ++i) basis_idx[basis[i]] = i;
    const double inv_s48 = 1.0 / std::sqrt(48.0);
    xi0[0] += -217.0 * inv_s48;
    for (const auto &[sw, val] : X_s) {
      if (std::abs(val) <= 1e-12) continue;
      string rep = auto_c5_d5 ? prove_syl_balance(sw, c, d).v : syl_to_f2(sw, c, d);
      auto it = basis_idx.find(rep);
      if (it != basis_idx.end()) xi0[it->second] += 24.0 * val * inv_s48;
    }
  }
  vector<double> X(size_t(m) * m, 0.0);
  for (int i = 0; i < m; ++i)
    for (int j = 0; j < m; ++j)
      X[size_t(i) * m + j] = xi0[i] * xi0[j];
  vector<double> G = X;
  vector<double> U(size_t(m) * m, 0.0);
  vector<double> sum_cls(K, 0.0), delta_cls(K, 0.0), dual_y(K, 0.0);

  auto eval_psd_bound = [&](const vector<double> &X_mat, double &out_lam, double &out_l1) -> double {
    vector<double> ag(K, 0.0);
    for (size_t idx = 0; idx < prod_cls.size(); ++idx) ag[prod_cls[idx]] += X_mat[idx];
    out_lam = ag[cls_id0] - ell[cls_id0];
    out_l1 = 0.0;
    for (int k = 0; k < K; ++k) {
      if (k == cls_id0) continue;
      out_l1 += std::abs(ag[k] - ell[k]);
    }
    return out_lam + out_l1;
  };

  double best_lam = 0.0, best_l1 = 0.0;
  double best_rho = eval_psd_bound(X, best_lam, best_l1);
  vector<double> best_X = X;
  vector<double> best_dual(K, 0.0);

  double rho_pen = admm_rho;
  int it_done = 0;
  for (int it = 1; it <= max_iters; ++it) {
    it_done = it;
    fill(sum_cls.begin(), sum_cls.end(), 0.0);
    for (size_t idx = 0; idx < prod_cls.size(); ++idx) {
      sum_cls[prod_cls[idx]] += (X[idx] - U[idx]);
    }

    for (int k = 0; k < K; ++k) {
      int dk = cls_deg[k];
      if (dk == 0) {
        delta_cls[k] = 0.0;
        dual_y[k] = (ell[k] > 0.0) ? -1.0 : ((ell[k] < 0.0) ? 1.0 : 0.0);
        continue;
      }
      if (k == cls_id0) {
        double lam_k = sum_cls[k] - ell[k] - double(dk) / rho_pen;
        delta_cls[k] = (ell[k] + lam_k - sum_cls[k]) / double(dk);
        dual_y[k] = 1.0;
      } else {
        double sk = sum_cls[k] - ell[k];
        double thr = double(dk) / rho_pen;
        double ek = 0.0;
        if (sk > thr) ek = sk - thr;
        else if (sk < -thr) ek = sk + thr;
        delta_cls[k] = (ell[k] + ek - sum_cls[k]) / double(dk);
        dual_y[k] = -rho_pen * delta_cls[k];
      }
    }

    for (size_t idx = 0; idx < prod_cls.size(); ++idx) {
      G[idx] = (X[idx] - U[idx]) + delta_cls[prod_cls[idx]];
    }

    vector<double> M(size_t(m) * m);
    for (size_t idx = 0; idx < M.size(); ++idx) M[idx] = G[idx] + U[idx];
    vector<double> X_next;
    project_psd(m, M, X_next, 0.0);

    double r_primal2 = 0.0, r_dual2 = 0.0;
    for (size_t idx = 0; idx < M.size(); ++idx) {
      double dp = G[idx] - X_next[idx];
      double dd = X_next[idx] - X[idx];
      U[idx] += dp;
      r_primal2 += dp * dp;
      r_dual2 += dd * dd;
    }
    X.swap(X_next);

    if (it % 10 == 0 || it == max_iters) {
      double c_lam = 0.0, c_l1 = 0.0;
      double c_rho = eval_psd_bound(X, c_lam, c_l1);
      if (c_rho < best_rho) {
        best_rho = c_rho;
        best_lam = c_lam;
        best_l1 = c_l1;
        best_X = X;
        best_dual = dual_y;
      }
    }
    if (std::sqrt(r_primal2) < 1e-8 && std::sqrt(r_dual2) * rho_pen < 1e-8 && it >= 50) {
      double c_lam = 0.0, c_l1 = 0.0;
      double c_rho = eval_psd_bound(X, c_lam, c_l1);
      if (c_rho < best_rho) {
        best_rho = c_rho;
        best_lam = c_lam;
        best_l1 = c_l1;
        best_X = X;
        best_dual = dual_y;
      }
      break;
    }
  }

  // Compute min eigenvalue of best_X
  vector<double> evals_f, V_f;
  jacobi_symmetric_eigen(m, best_X, evals_f, V_f);
  double min_ev = *min_element(evals_f.begin(), evals_f.end());

  // Dual cutting-plane separation: group classes by exact HWW R(2,5) image and rank by |dual_y[k1] - dual_y[k2]|!
  map<hww34::Vec, vector<int>> hww_buckets;
  for (int k = 0; k < K; ++k) {
    hww34::Vec v = {};
    for (unsigned char ch : cls_rep[k]) hww.mul_let(v, ch);
    hww_buckets[v].push_back(k);
  }
  vector<double> best_ag(K, 0.0);
  for (size_t idx = 0; idx < prod_cls.size(); ++idx) best_ag[prod_cls[idx]] += best_X[idx];

  vector<DualCut> cuts;
  for (const auto &[hv, bucket] : hww_buckets) {
    if (bucket.size() < 2) continue;
    for (size_t a_i = 0; a_i < bucket.size(); ++a_i) {
      for (size_t b_i = a_i + 1; b_i < bucket.size(); ++b_i) {
        int k1 = bucket[a_i], k2 = bucket[b_i];
        string w1 = cls_rep[k1], w2 = cls_rep[k2];
        if (w1.size() > w2.size()) swap(w1, w2);
        string diff = free_reduce(w2 + inv_word(w1));
        double dgap = std::abs(best_dual[k1] - best_dual[k2]);
        double rsum = std::abs(best_ag[k1] - ell[k1]) + std::abs(best_ag[k2] - ell[k2]);
        cuts.push_back(DualCut{decode_word(w2), decode_word(w1), int(diff.size()), dgap, rsum});
      }
    }
  }
  sort(cuts.begin(), cuts.end(), [](const DualCut &x, const DualCut &y) {
    if (std::abs(x.dual_gap - y.dual_gap) > 1e-6) return x.dual_gap > y.dual_gap;
    if (std::abs(x.residual_sum - y.residual_sum) > 1e-6) return x.residual_sum > y.residual_sum;
    return x.diff_len < y.diff_len;
  });
  if (cuts.size() > 16) cuts.resize(16);

  SdpResult res;
  res.target_mode = target_mode;
  res.m = m;
  res.num_classes = K;
  res.num_equalities = int(all_eqs.size());
  res.iters = it_done;
  res.lambda = best_lam;
  res.l1_err = best_l1;
  res.rho = best_rho;
  res.min_eig = min_ev;
  res.basis = std::move(basis);
  res.X = std::move(best_X);
  res.equalities = std::move(all_eqs);
  res.top_cuts = std::move(cuts);
  return res;
}

} // namespace sos_sdp

#ifndef SOS_SDP_LIBRARY_ONLY
int main(int argc, char **argv) {
  string basis_mode = "v1";
  string target_mode = "L";
  string eq_path = "";
  string out_json = "";
  int max_iters = 400;
  int denom = 10000;
  double admm_rho = 20.0;
  bool auto_c5_d5 = true;
  bool auto_cd_fifths = false;
  bool oracle_r25_diagnostic = false;
  set<string> seen_flags;

  auto parse_strict_int = [](const char *s, int &out) -> bool {
    try {
      size_t idx = 0;
      string str(s);
      long long v = stoll(str, &idx);
      if (idx != str.size() || v < -2147483647LL || v > 2147483647LL) return false;
      out = int(v);
      return true;
    } catch (...) {
      return false;
    }
  };
  auto parse_strict_double = [](const char *s, double &out) -> bool {
    try {
      size_t idx = 0;
      string str(s);
      double v = stod(str, &idx);
      if (idx != str.size() || !std::isfinite(v)) return false;
      out = v;
      return true;
    } catch (...) {
      return false;
    }
  };

  for (int i = 1; i < argc; ++i) {
    string arg = argv[i];
    if (!seen_flags.insert(arg).second) {
      cerr << "ERROR: duplicate CLI option " << arg << " is not allowed\n";
      return 2;
    }
    if (arg == "--version") {
      cout << "sos_sdp-v2\n";
      return 0;
    } else if (arg == "--basis" && i + 1 < argc) basis_mode = argv[++i];
    else if (arg == "--target" && i + 1 < argc) target_mode = argv[++i];
    else if (arg == "--equalities" && i + 1 < argc) eq_path = argv[++i];
    else if (arg == "--out" && i + 1 < argc) out_json = argv[++i];
    else if (arg == "--iters" && i + 1 < argc) {
      if (!parse_strict_int(argv[++i], max_iters) || max_iters < 1) {
        cerr << "ERROR: --iters must be a positive integer\n";
        return 2;
      }
    } else if (arg == "--denom" && i + 1 < argc) {
      if (!parse_strict_int(argv[++i], denom) || denom < 10) {
        cerr << "ERROR: --denom must be an integer >= 10\n";
        return 2;
      }
    } else if (arg == "--rho" && i + 1 < argc) {
      if (!parse_strict_double(argv[++i], admm_rho) || admm_rho < 0.1) {
        cerr << "ERROR: --rho must be a finite number >= 0.1\n";
        return 2;
      }
    } else if (arg == "--no-auto-c5-d5") auto_c5_d5 = false;
    else if (arg == "--auto-cd-fifths") auto_cd_fifths = true;
    else if (arg == "--oracle-r25-diagnostic") oracle_r25_diagnostic = true;
    else {
      cerr << "ERROR: unknown or incomplete CLI argument: " << arg << "\n";
      return 2;
    }
  }

  namespace fs = std::filesystem;
  if (!out_json.empty()) {
    fs::path fp(out_json);
    fs::path parent = fp.has_parent_path() ? fp.parent_path() : fs::path(".");
    if (parent.empty()) parent = fs::path(".");
    std::error_code ec_p;
    if (!fs::is_directory(parent, ec_p) || ec_p) {
      cerr << "ERROR: missing parent directory for --out: " << out_json << "\n";
      return 2;
    }
    struct stat st_out{};
    if (lstat(out_json.c_str(), &st_out) == 0) {
      if (!S_ISREG(st_out.st_mode)) {
        cerr << "ERROR: --out must be a regular file (not directory/symlink/special): " << out_json << "\n";
        return 2;
      }
    } else if (errno != ENOENT) {
      cerr << "ERROR: cannot inspect --out path " << out_json << "\n";
      return 2;
    }
  }
  if (!eq_path.empty() && !out_json.empty()) {
    struct stat st_in{}, st_out{};
    if (stat(eq_path.c_str(), &st_in) != 0) {
      cerr << "ERROR: cannot stat --equalities file " << eq_path << "\n";
      return 2;
    }
    std::error_code ec1, ec2;
    fs::path p_in = fs::weakly_canonical(fs::path(eq_path), ec1);
    fs::path p_out = fs::weakly_canonical(fs::path(out_json), ec2);
    if (!ec1 && !ec2 && p_in == p_out) {
      cerr << "ERROR: --out must not alias --equalities input file\n";
      return 2;
    }
    if (lstat(out_json.c_str(), &st_out) == 0 &&
        st_in.st_dev == st_out.st_dev && st_in.st_ino == st_out.st_ino) {
      cerr << "ERROR: --out must not alias --equalities input file\n";
      return 2;
    }
  }

  vector<sos_sdp::VerifiedEquality> extra_eqs;
  if (!eq_path.empty()) {
    if (!sos_sdp::load_equalities_json(eq_path, extra_eqs)) {
      cerr << "ERROR: failed loading verified equalities from " << eq_path << "\n";
      return 2;
    }
  }

  auto res = sos_sdp::solve_sos_sdp(
      basis_mode, target_mode, extra_eqs, auto_c5_d5, auto_cd_fifths, oracle_r25_diagnostic, max_iters, admm_rho);

  // Emit JSON (to --out or stdout) containing the rounded integer Gram matrix for exact Fraction LDL^T certification!
  ostringstream js;
  js << fixed << setprecision(9);
  js << "{\n";
  js << "  \"engine\": \"sos_sdp-v2\",\n";
  js << "  \"target\": \"" << res.target_mode << "\",\n";
  js << "  \"oracle_r25_diagnostic\": " << (oracle_r25_diagnostic ? "true" : "false") << ",\n";
  js << "  \"basis_mode\": \"" << basis_mode << "\",\n";
  js << "  \"m\": " << res.m << ",\n";
  js << "  \"num_classes\": " << res.num_classes << ",\n";
  js << "  \"num_equalities\": " << res.num_equalities << ",\n";
  js << "  \"iters\": " << res.iters << ",\n";
  js << "  \"float_lambda\": " << res.lambda << ",\n";
  js << "  \"float_l1_err\": " << res.l1_err << ",\n";
  js << "  \"float_rho\": " << res.rho << ",\n";
  js << "  \"min_eig\": " << res.min_eig << ",\n";
  js << "  \"denom\": " << denom << ",\n";
  js << "  \"basis\": [";
  for (int i = 0; i < res.m; ++i) {
    if (i) js << ", ";
    js << "\"" << sos_sdp::decode_word(res.basis[i]) << "\"";
  }
  js << "],\n";
  js << "  \"gram_int\": [\n";
  for (int i = 0; i < res.m; ++i) {
    js << "    [";
    for (int j = 0; j < res.m; ++j) {
      if (j) js << ", ";
      long long vij = llround(res.X[size_t(i) * res.m + j] * double(denom));
      js << vij;
    }
    js << "]" << (i + 1 < res.m ? "," : "") << "\n";
  }
  js << "  ],\n";
  js << "  \"equalities\": [\n";
  for (size_t ei = 0; ei < res.equalities.size(); ++ei) {
    const auto &eq = res.equalities[ei];
    js << "    [\"" << sos_sdp::decode_word(eq.u) << "\", \"" << sos_sdp::decode_word(eq.v) << "\", [";
    for (size_t ri = 0; ri < eq.roots.size(); ++ri) {
      if (ri) js << ", ";
      js << "\"" << sos_sdp::decode_word(eq.roots[ri]) << "\"";
    }
    js << "]]" << (ei + 1 < res.equalities.size() ? "," : "") << "\n";
  }
  js << "  ],\n";
  js << "  \"top_dual_cuts\": [\n";
  for (size_t ci = 0; ci < res.top_cuts.size(); ++ci) {
    const auto &ct = res.top_cuts[ci];
    js << "    {\"lhs\": \"" << ct.lhs << "\", \"rhs\": \"" << ct.rhs
       << "\", \"diff_len\": " << ct.diff_len << ", \"dual_gap\": " << ct.dual_gap
       << ", \"residual_sum\": " << ct.residual_sum << "}" << (ci + 1 < res.top_cuts.size() ? "," : "") << "\n";
  }
  js << "  ]\n";
  js << "}\n";

  if (!out_json.empty()) {
    ofstream ofs(out_json);
    if (!ofs) {
      cerr << "ERROR: cannot write output file " << out_json << "\n";
      return 2;
    }
    ofs << js.str();
    ofs.flush();
    if (!ofs.good()) {
      cerr << "ERROR: failed flushing output file " << out_json << "\n";
      return 2;
    }
  } else {
    cout << js.str();
  }
  cerr << "[sos_sdp] target=" << res.target_mode << " basis=" << basis_mode
       << " (m=" << res.m << ", classes=" << res.num_classes
       << ", eqs=" << res.num_equalities << ") iters=" << res.iters
       << " float_rho=" << fixed << setprecision(6) << res.rho
       << " (lambda=" << res.lambda << ", l1=" << res.l1_err << ", min_eig=" << res.min_eig << ")\n";
  return 0;
}
#endif // SOS_SDP_LIBRARY_ONLY
