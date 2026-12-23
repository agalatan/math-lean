// beam.cpp  (deposited by claude-7c94, task #552)
// Beam search for a derivation "w = 1 in B(2,5)": starting from a cyclic word w in a, b (A, B are the
// inverses), each step rotates the word, multiplies on the left by the inverse fifth power s^-5 of a root s,
// and cyclically reduces. Every step keeps the conjugacy class of the word modulo fifth powers, so reaching
// the empty word proves w = 1 in B(2,5). The program replays the certificate in the free group before it
// prints VERIFIED; census/verify_certificate.py replays it again independently.
//
// Origin: the program was written by another AI system and pasted into the session by the user. Changes by
// claude-7c94 are marked "claude-7c94:" below (a duplicate filter before the per-thread candidate cap, a
// bound on that filter's memory, and the correct prefix bAA for the residual word R_-).
// The ranking is  ||Fox||_1 + alpha * length,  where Fox is the pair of Fox derivatives of the word read in
// the group ring of R_c = F/(F^5 gamma_{c+1}), c = 3 or 4. The ranking is a heuristic only: nothing about
// soundness depends on it. A run that ends without a certificate shows nothing.
//
// Build:  c++ -O3 -std=c++17 -fopenmp beam.cpp -o beam      (without -fopenmp it runs on one thread)
// Run:    ./beam --word <w> --beam 300000 --steps 120 --maxlen <n> --alpha 0.6 [--class 3|4]
//         add --repeat 0.4 to reward adjacent equal blocks (see README, Open suggestions)
//         ./beam --mode j2 | rplus | rminus      (J2 with the mirror test; its two residual words)
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

// Letter encoding: 0='a', 1='b', 2='A', 3='B'; inverse is c ^ 2.
static inline int char_to_let(char c) {
  switch (c) {
    case 'a': return 0;
    case 'b': return 1;
    case 'A': return 2;
    case 'B': return 3;
    default: fprintf(stderr, "input error: a word may contain only a, b, A, B\n"); exit(2);
  }
}
static inline char let_to_char(int l) { return "abAB"[l]; }
static inline int inv_let(int l) { return l ^ 2; }

static string encode_str(const string &s) {
  string out;
  out.reserve(s.size());
  for (char c : s) out.push_back(char(char_to_let(c)));
  return out;
}
static string decode_str(const string &w) {
  string out;
  out.reserve(w.size());
  for (unsigned char c : w) out.push_back(let_to_char(c));
  return out;
}

static string inv_word(const string &w) {
  string out;
  out.resize(w.size());
  for (size_t i = 0; i < w.size(); ++i)
    out[i] = char(inv_let(w[w.size() - 1 - i]));
  return out;
}

static string free_reduce(const string &w) {
  string r;
  r.reserve(w.size());
  for (char c : w) {
    if (!r.empty() && inv_let(r.back()) == int(c)) r.pop_back();
    else r.push_back(c);
  }
  return r;
}

static string cyc_reduce(const string &w) {
  string r = free_reduce(w);
  size_t lo = 0, hi = r.size();
  while (hi - lo >= 2 && inv_let(r[lo]) == int(r[hi - 1])) {
    ++lo;
    --hi;
  }
  return r.substr(lo, hi - lo);
}

// Lexicographically least rotation of a cyclically reduced encoded word.
static string canon_rot(const string &w) {
  if (w.empty()) return w;
  const int n = int(w.size());
  // Booth's / Duval's O(n) minimal rotation
  string s = w + w;
  int i = 0, j = 1, k = 0;
  while (i < n && j < n && k < n) {
    if (s[i + k] == s[j + k]) {
      ++k;
    } else if (s[i + k] > s[j + k]) {
      i = i + k + 1;
      if (i <= j) i = j + 1;
      k = 0;
    } else {
      j = j + k + 1;
      if (j <= i) j = i + 1;
      k = 0;
    }
  }
  int best = min(i, j);
  return s.substr(best, n);
}

// Canonical key under Theta symmetry of J_2: reverse + swap(b <-> B) on cyclic word,
// OR full signed-inv symmetries ONLY for checking mirror hits.
// Note: In fixed basis (pure 5th-power moves), ANY conjugate of w stays in the same
// B(2,5)-conjugacy class, so we canonicalize strictly modulo cyclic rotation!
// (We also check the zero-drop mirror hit [tau_b(w)]_rot == [w']_rot!)
static string tau_b_word(const string &w) {
  string r = w;
  for (char &c : r) {
    if (c == 1) c = 3;
    else if (c == 3) c = 1;
  }
  return r;
}

// ============================================================================
// 1. Exact Finite Burnside Quotient R_c = F_2 / (F_2^5 * gamma_{c+1}(F_2))
//    via Faithful Truncated Magnus Representation F_5<X, Y> / (X, Y)^{c+1}
// ============================================================================
struct BurnsideQuotientDFA {
  int nilp_class = 4;
  uint32_t num_states = 0;
  vector<array<uint32_t, 4>> step; // step[state][let]
  vector<uint32_t> inv_st;         // inv_st[state]

  // Monomial indexing in F_5<X, Y> up to degree c (c <= 4 => 31 coords):
  // Index 1 = empty, index 2*idx + 0 = idx*X, 2*idx + 1 = idx*Y.
  // Valid indices: 1 .. (1 << (c + 1)) - 1.
  void build(int c) {
    assert(c == 3 || c == 4);
    nilp_class = c;
    const int M = 1 << (c + 1); // 16 for c=3, 32 for c=4
    using Elem = array<uint8_t, 32>;

    auto mul_X = [&](const Elem &e) {
      Elem out = e; // (1 + X): out[1..M-1] = e + e*X
      for (int idx = 1; idx < (M >> 1); ++idx) {
        int dst = idx << 1;
        out[dst] = (out[dst] + e[idx]) % 5;
      }
      return out;
    };
    auto mul_Y = [&](const Elem &e) {
      Elem out = e; // (1 + Y): out = e + e*Y
      for (int idx = 1; idx < (M >> 1); ++idx) {
        int dst = (idx << 1) | 1;
        out[dst] = (out[dst] + e[idx]) % 5;
      }
      return out;
    };
    auto apply_gen = [&](Elem e, int let) {
      if (let == 0) return mul_X(e);
      if (let == 1) return mul_Y(e);
      if (let == 2) { for (int k = 0; k < 4; ++k) e = mul_X(e); return e; }
      for (int k = 0; k < 4; ++k) e = mul_Y(e);
      return e;
    };

    struct ElemHash {
      int M;
      size_t operator()(const Elem &e) const noexcept {
        uint64_t h = 14695981039346656037ULL;
        for (int i = 2; i < M; ++i) {
          h ^= e[i];
          h *= 1099511628211ULL;
        }
        return size_t(h);
      }
    };
    struct ElemEq {
      int M;
      bool operator()(const Elem &a, const Elem &b) const noexcept {
        return memcmp(a.data() + 2, b.data() + 2, M - 2) == 0;
      }
    };

    unordered_map<Elem, uint32_t, ElemHash, ElemEq> id_map(
        c == 4 ? 524288 : 4096, ElemHash{M}, ElemEq{M});
    vector<Elem> states;
    states.reserve(c == 4 ? 390625 : 3125);

    Elem id{};
    id[1] = 1;
    id_map.emplace(id, 0);
    states.push_back(id);
    step.push_back({0, 0, 0, 0});

    for (size_t qi = 0; qi < states.size(); ++qi) {
      Elem cur = states[qi];
      for (int let = 0; let < 4; ++let) {
        Elem nxt = apply_gen(cur, let);
        auto [it, inserted] = id_map.emplace(nxt, uint32_t(states.size()));
        if (inserted) {
          states.push_back(nxt);
          step.push_back({0, 0, 0, 0});
        }
        step[qi][let] = it->second;
      }
    }

    num_states = uint32_t(states.size());
    uint32_t expected = (c == 4) ? 390625U : 3125U;
    assert(num_states == expected && "Magnus quotient size mismatch!");

    // Build exact group multiplication from shortest words (BFS tree) to get inverses
    // and left-translation table? Note: We don't want a 390625^2 table!
    // Instead, store a shortest generator path (word of length <= 28) for every state
    // so we can left-multiply any state g * s in <= 20 table lookups, OR store parent tree!
    parent_st.assign(num_states, 0);
    parent_let.assign(num_states, 0);
    depth.assign(num_states, -1);
    queue<uint32_t> bfs;
    depth[0] = 0;
    bfs.push(0);
    while (!bfs.empty()) {
      uint32_t u = bfs.front();
      bfs.pop();
      for (int let = 0; let < 4; ++let) {
        uint32_t v = step[u][let];
        if (depth[v] == -1) {
          depth[v] = depth[u] + 1;
          parent_st[v] = u;
          parent_let[v] = uint8_t(let);
          bfs.push(v);
        }
      }
    }
    inv_st.assign(num_states, 0);
    for (uint32_t s = 0; s < num_states; ++s) {
      // If s = l_1 l_2 ... l_k, then s^{-1} = l_k^{-1} ... l_1^{-1}.
      uint32_t cur = s, inv = 0;
      while (cur != 0) {
        int l = parent_let[cur];
        inv = step[inv][inv_let(l)];
        cur = parent_st[cur];
      }
      inv_st[s] = inv;
    }
  }

  vector<uint32_t> parent_st;
  vector<uint8_t> parent_let;
  vector<int16_t> depth;

  inline uint32_t eval(const string &w, uint32_t start = 0) const {
    uint32_t s = start;
    for (unsigned char c : w) s = step[s][c];
    return s;
  }

  // Multiply two group elements a * b in R_c in O(depth(b)) <= 18 lookups.
  inline uint32_t mul(uint32_t a, uint32_t b) const {
    uint8_t buf[32];
    int k = 0;
    uint32_t cur = b;
    while (cur != 0) {
      buf[k++] = parent_let[cur];
      cur = parent_st[cur];
    }
    uint32_t res = a;
    while (k > 0) res = step[res][buf[--k]];
    return res;
  }

  string geodesic_word(uint32_t s) const {
    string w;
    uint32_t cur = s;
    while (cur != 0) {
      w.push_back(char(parent_let[cur]));
      cur = parent_st[cur];
    }
    reverse(w.begin(), w.end());
    return w;
  }
};

// ============================================================================
// 2. Sparse Fox Jacobian in Z[R_c]^2
// ============================================================================
struct FoxEntry {
  uint32_t key; // (state << 1) | gen_bit
  int16_t val;
  bool operator<(const FoxEntry &o) const { return key < o.key; }
};

using FoxVec = vector<FoxEntry>;

static void compress_fox(FoxVec &v) {
  if (v.empty()) return;
  sort(v.begin(), v.end());
  size_t out = 0;
  for (size_t i = 0; i < v.size(); ++i) {
    if (out > 0 && v[out - 1].key == v[i].key) {
      v[out - 1].val = int16_t(v[out - 1].val + v[i].val);
      if (v[out - 1].val == 0) --out;
    } else if (v[i].val != 0) {
      v[out++] = v[i];
    }
  }
  v.resize(out);
}

static FoxVec compute_fox(const BurnsideQuotientDFA &dfa, const string &w) {
  FoxVec v;
  v.reserve(w.size());
  uint32_t s = 0;
  for (unsigned char c : w) {
    if (c == 0) { // 'a'
      v.push_back({(s << 1) | 0U, +1});
      s = dfa.step[s][0];
    } else if (c == 1) { // 'b'
      v.push_back({(s << 1) | 1U, +1});
      s = dfa.step[s][1];
    } else if (c == 2) { // 'A'
      s = dfa.step[s][2];
      v.push_back({(s << 1) | 0U, -1});
    } else { // 'B'
      s = dfa.step[s][3];
      v.push_back({(s << 1) | 1U, -1});
    }
  }
  compress_fox(v);
  return v;
}

static FoxVec left_translate_fox(const BurnsideQuotientDFA &dfa, uint32_t g,
                                 const FoxVec &v, int16_t sign = +1) {
  FoxVec out;
  out.reserve(v.size());
  for (const auto &e : v) {
    uint32_t st = dfa.mul(g, e.key >> 1);
    out.push_back({(st << 1) | (e.key & 1U), int16_t(sign * e.val)});
  }
  sort(out.begin(), out.end());
  return out;
}

static inline int fox_l1(const FoxVec &v) {
  int sum = 0;
  for (const auto &e : v) sum += abs(int(e.val));
  return sum;
}

// L1 norm of (A + sign * B) for sorted FoxVecs A, B in O(|A| + |B|) without allocation!
static inline int fox_l1_comb(const FoxVec &a, const FoxVec &b, int sign) {
  size_t i = 0, j = 0;
  int sum = 0;
  while (i < a.size() && j < b.size()) {
    if (a[i].key < b[j].key) {
      sum += abs(int(a[i].val));
      ++i;
    } else if (b[j].key < a[i].key) {
      sum += abs(int(b[j].val));
      ++j;
    } else {
      sum += abs(int(a[i].val) + sign * int(b[j].val));
      ++i;
      ++j;
    }
  }
  while (i < a.size()) sum += abs(int(a[i++].val));
  while (j < b.size()) sum += abs(int(b[j++].val));
  return sum;
}

// ============================================================================
// 3. Dictionary of Light (p <= 5) + Targeted Heavy Fifth-Power Bricks
// ============================================================================
struct RootBrick {
  string s;       // cyclically reduced root of length p; move multiplies at cut by s^{-5}
  string s5_inv;  // s^{-5} (length 5p)
  int p;
  FoxVec brick_neg; // FoxVec of s^{-5} at identity conjugator
};

static vector<string> enumerate_primitive_cyc_roots(int max_p) {
  vector<string> prims;
  string cur;
  auto dfs = [&](auto &self, int target_p) -> void {
    if (int(cur.size()) == target_p) {
      if (inv_let(cur.front()) == int(cur.back())) return; // not cyc reduced
      // Check primitivity (not a proper power)
      for (int d = 1; d < target_p; ++d) {
        if (target_p % d == 0) {
          bool per = true;
          for (int i = d; i < target_p; ++i)
            if (cur[i] != cur[i - d]) { per = false; break; }
          if (per) return;
        }
      }
      // Keep one representative per (rotation, inversion) class
      string inv = inv_word(cur);
      for (const string &u : {cur, inv}) {
        string uu = u + u;
        for (int j = 0; j < target_p; ++j)
          if (uu.substr(j, target_p) < cur) return;
      }
      prims.push_back(cur);
      return;
    }
    for (int c = 0; c < 4; ++c) {
      if (!cur.empty() && inv_let(cur.back()) == c) continue;
      cur.push_back(char(c));
      self(self, target_p);
      cur.pop_back();
    }
  };
  for (int p = 1; p <= max_p; ++p) dfs(dfs, p);
  return prims;
}

// Number of pairs (cut, period) with 1 <= period <= min(16, n/2) at which the cyclic word has two adjacent
// equal blocks. Ranking option --repeat (by codex-c94b, from the review of PR #808; a heuristic only).
int score_repeats(const string &w) {
  int n = int(w.size()), ans = 0;
  for (int p = 1; p <= 16 && 2 * p <= n; p++)
    for (int i = 0; i < n; i++) {
      int j = 0;
      while (j < p && w[(i + j) % n] == w[(i + p + j) % n]) ++j;
      ans += j == p;
    }
  return ans;
}

int main(int argc, char **argv) {
  int nilp_c = 4;
  int beam_width = 16384;
  int max_steps = 70;
  int max_len = 110;
  string mode = "j2";
  string custom_word = "";
  double repeat_bonus = 0.0; // --repeat: subtracted per pair of adjacent equal blocks (0 = off)
  double alpha = 0.8; // string-length penalty weight alongside Fox L1 norm

  for (int i = 1; i < argc; ++i) {
    string arg = argv[i];
    if (arg == "--class" && i + 1 < argc) nilp_c = stoi(argv[++i]);
    else if (arg == "--beam" && i + 1 < argc) beam_width = stoi(argv[++i]);
    else if (arg == "--steps" && i + 1 < argc) max_steps = stoi(argv[++i]);
    else if (arg == "--maxlen" && i + 1 < argc) max_len = stoi(argv[++i]);
    else if (arg == "--mode" && i + 1 < argc) mode = argv[++i];
    else if (arg == "--word" && i + 1 < argc) custom_word = argv[++i];
    else if (arg == "--alpha" && i + 1 < argc) alpha = stod(argv[++i]);
    else if (arg == "--repeat" && i + 1 < argc) repeat_bonus = stod(argv[++i]);
  }

  auto t0 = chrono::steady_clock::now();
  cout << "[1] Building faithful Magnus DFA for R_" << nilp_c << " ..." << flush;
  BurnsideQuotientDFA dfa;
  dfa.build(nilp_c);
  double dt_dfa = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << " done (" << dfa.num_states << " states in " << dt_dfa << "s)\n";

  // Verify J_2 and heavy witnesses
  const string J2_ascii = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
  const string Y1_ascii = "AABAAbaaBaabb"; // (+1) m=1 witness: J_2^{ABA} = Y1^{+5} in Q(G_5)
  const string Y2_ascii = "AABAAbbaaBaab"; // (-1) m=1 witness: J_2^{aaB} = Y2^{-5} in Q(G_5)

  const string J2 = encode_str(J2_ascii);
  assert(dfa.eval(J2) == 0 && "J_2 must vanish in R_c!");

  // Enumerate all light roots (1 <= p <= 5) -> 41 primitive classes -> 348 cyclic root rotations
  vector<string> light_prims = enumerate_primitive_cyc_roots(5);
  cout << "[2] Light primitive root classes (p <= 5): " << light_prims.size() << "\n";
  assert(light_prims.size() == 41);

  // Add targeted S167 heavy roots (m=1 p=13 witnesses + m=2 (7,10) witnesses)
  vector<string> special_heavy_ascii = {
      Y1_ascii, Y2_ascii,
      "AABabab", "AAbABAbAbb", "AABaBab", "AABAbABABB"
  };

  // Bucket all cyclic rotations of s and s^{-1} by first letter s[0] in {0,1,2,3}
  // If w' starts with s[0], multiplying on left by s^{-5} cancels at least 1 letter!
  array<vector<RootBrick>, 4> light_by_first;
  vector<RootBrick> all_light_bricks;
  array<vector<RootBrick>, 4> special_heavy_by_first;

  auto add_root_family = [&](const string &prim, array<vector<RootBrick>, 4> &bucket,
                             vector<RootBrick> *flat) {
    set<string> rots;
    for (const string &u : {prim, inv_word(prim)}) {
      int p = int(u.size());
      string uu = u + u;
      for (int j = 0; j < p; ++j) rots.insert(uu.substr(j, p));
    }
    for (const string &s : rots) {
      string s_inv = inv_word(s);
      string s5_inv;
      for (int k = 0; k < 5; ++k) s5_inv += s_inv;
      assert(dfa.eval(s5_inv) == 0);
      RootBrick rb{s, s5_inv, int(s.size()), compute_fox(dfa, s5_inv)};
      bucket[uint8_t(s[0])].push_back(rb);
      if (flat) flat->push_back(rb);
    }
  };

  for (const string &pr : light_prims) add_root_family(pr, light_by_first, &all_light_bricks);
  for (const string &ha : special_heavy_ascii)
    add_root_family(encode_str(ha), special_heavy_by_first, nullptr);

  cout << "    Total light cyclic root strings: " << all_light_bricks.size()
       << " (~" << light_by_first[0].size() << " per starting letter)\n";

  // Precompute optimal R_c-aligned heavy target bricks for Y1 (+1) and Y2 (-1)
  // Remember: J_2^{ABA} = Y1^{+5} in Q(G_5) => J_2 = (ABA)^{-1}? Wait:
  // v^h = h^{-1} v h => h^{-1} J_2 h = Y1^{+5} => J_2 = h * Y1^{+5} * h^{-1} * (gamma_3 * S_<=5)!
  // Let's scan ALL states g in R_c (390,625 states takes ~0.15s in parallel!) or all cosets
  // to find the exact minimum of || Fox(J_2) - g * Fox(Y1^{+5}) ||_1 across R_c!
  FoxVec fox_J2 = compute_fox(dfa, J2);
  cout << "[3] Initial ||Fox(J_2)||_1 in Z[R_" << nilp_c << "]^2 = " << fox_l1(fox_J2)
       << " (" << fox_J2.size() << " active entries)\n";

  vector<FoxVec> target_heavy_bricks; // Precomputed g * Fox(Y_i^{+-5}) minimizing residual Fox norm
  {
    string Y1 = encode_str(Y1_ascii);
    string Y2_inv = inv_word(encode_str(Y2_ascii));
    string Y1_5, Y2_m5;
    for (int k = 0; k < 5; ++k) { Y1_5 += Y1; Y2_m5 += Y2_inv; }
    FoxVec fY1 = compute_fox(dfa, Y1_5);
    FoxVec fY2 = compute_fox(dfa, Y2_m5);

    // Check ABA and aaB cosets specifically, plus scan gamma_3 neighborhood!
    uint32_t st_ABA = dfa.eval(encode_str("ABA"));
    uint32_t st_aba = dfa.eval(encode_str("aba"));
    uint32_t st_aaB = dfa.eval(encode_str("aaB"));
    uint32_t st_Baa = dfa.eval(encode_str("Baa"));
    for (uint32_t base : {st_ABA, st_aba, st_aaB, st_Baa}) {
      FoxVec tr1 = left_translate_fox(dfa, base, fY1);
      FoxVec tr2 = left_translate_fox(dfa, base, fY2);
      cout << "    Base coset check (depth " << dfa.depth[base] << "): "
           << "||Fox(J2) - g*Y1^5||_1 = " << fox_l1_comb(fox_J2, tr1, -1)
           << ", ||Fox(J2) - g*Y2^-5||_1 = " << fox_l1_comb(fox_J2, tr2, -1) << "\n";
    }
  }

  // ==========================================================================
  // 4. Synthetic Calibration Self-Test (verifies Fox-guided beam search!)
  // ==========================================================================
  if (mode == "selftest") {
    mt19937 rng(20261223);
    string w = "";
    // Multiply 14 random conjugates of p<=5 + p=7 fifth powers to create a scrambled relator
    vector<string> pool = light_prims;
    pool.push_back(encode_str("AABabab"));
    for (int step = 0; step < 12; ++step) {
      const string &rt = pool[rng() % pool.size()];
      string r5;
      bool inv = rng() & 1;
      string u = inv ? inv_word(rt) : rt;
      for (int k = 0; k < 5; ++k) r5 += u;
      if (w.empty()) {
        w = canon_rot(cyc_reduce(r5));
      } else {
        int cut = rng() % w.size();
        string w_rot = w.substr(cut) + w.substr(0, cut);
        w = canon_rot(cyc_reduce(r5 + w_rot));
      }
    }
    cout << "[SELFTEST] Scrambled 12-factor relator of cyclic length " << w.size()
         << ", ||Fox||_1 = " << fox_l1(compute_fox(dfa, w)) << "\n";
    custom_word = decode_str(w);
  }

  // Select starting word
  string start_w;
  bool light_only = false;
  if (!custom_word.empty()) {
    start_w = canon_rot(cyc_reduce(encode_str(custom_word)));
  } else if (mode == "rplus") {
    // R_+ = (aba) * J_2 * (ABA) * Y1^{-5}
    string Y1_inv = inv_word(encode_str(Y1_ascii));
    string Y1_m5;
    for (int k = 0; k < 5; ++k) Y1_m5 += Y1_inv;
    string raw = encode_str("aba") + J2 + encode_str("ABA") + Y1_m5;
    start_w = canon_rot(cyc_reduce(raw));
    light_only = true;
    cout << "[MODE rplus] Starting from R_+ of cyclic length " << start_w.size()
         << " (p <= 5 light moves ONLY)\n";
  } else if (mode == "rminus") {
    // R_- = (Baa) * J_2 * (aaB) * Y2^{+5}
    string Y2 = encode_str(Y2_ascii);
    string Y2_p5;
    for (int k = 0; k < 5; ++k) Y2_p5 += Y2;
    string raw = encode_str("bAA") + J2 /* claude-7c94: was "Baa", not the inverse of aaB */ + encode_str("aaB") + Y2_p5;
    start_w = canon_rot(cyc_reduce(raw));
    light_only = true;
    cout << "[MODE rminus] Starting from R_- of cyclic length " << start_w.size()
         << " (p <= 5 light moves ONLY)\n";
  } else {
    start_w = canon_rot(cyc_reduce(J2));
    cout << "[MODE j2] Starting from J_2 of cyclic length " << start_w.size()
         << " (light p<=5 + targeted heavy + periodic p<=16 detector)\n";
  }
  assert(dfa.eval(start_w) == 0 && "Start word must lie in ker(F_2 -> R_c)!");

  // ==========================================================================
  // 5. Parallel Fox-Norm Guided Beam Search with Exact Proof History & Mirror Check
  // ==========================================================================
  struct HistoryNode {
    int parent_idx;
    int rot_offset;     // rotation applied to parent canonical word before left-mult by s^{-5}
    string s_root;      // root s (so we multiplied w_rot on left by s^{-5})
    string canon_word;  // resulting canonical cyclic word
    int fox_norm;
  };

  vector<HistoryNode> history;
  history.push_back({-1, 0, "", start_w, fox_l1(compute_fox(dfa, start_w))});

  unordered_set<string> visited;
  visited.reserve(size_t(beam_width) * 16);
  visited.insert(start_w);

  // Also index visited states for J_2 zero-drop mirror check: [tau_b(w)]_rot in visited!
  bool check_mirror = (mode == "j2" && custom_word.empty());

  struct BeamItem {
    int hist_idx;
    double score;
    bool operator<(const BeamItem &o) const { return score < o.score; }
  };

  vector<int> current_beam = {0};
  int global_min_len = int(start_w.size());
  int global_min_fox = history[0].fox_norm;

  // claude-7c94: say what is ranked (the [3] lines above always concern J_2, whatever the start word)
  cout << "[3b] Start word: " << decode_str(start_w) << " (len " << start_w.size() << "), ||Fox||_1 = "
       << fox_l1(compute_fox(dfa, start_w)) << ". Ranking: ||Fox||_1 + " << alpha << " * length"
       << (repeat_bonus != 0.0 ? " - " + to_string(repeat_bonus) + " * (adjacent equal blocks)" : string()) << "\n";
  cout << "[4] Launching Fox-L1 Beam Search: beam=" << beam_width
       << ", steps=" << max_steps << ", maxlen=" << max_len
       << ", alpha=" << alpha << "\n";

  // claude-7c94: a start word that reduces to the empty word is a certificate with no turns
  if (start_w.empty()) {
    cout << "Start (len 0): \nVERIFIED IN F_2! Steps = 0, Cyclic Peak = 0\n";
    return 0;
  }
  int steps_done = 0;
  int mirror_hist = -1;
  auto path_len = [&](int idx) { int n = 0; for (int cur = history[idx].parent_idx; cur != -1; cur = history[cur].parent_idx) ++n; return n; };
  // Prints "Start" and the "Turn" lines of the path to history[idx], replaying every turn in the free group.
  // Returns the last word; exits with status 2 if the replay disagrees with the stored words.
  auto print_path = [&](int idx, int &peak_len) -> string {
    vector<int> path;
    for (int cur = idx; cur != -1; cur = history[cur].parent_idx) path.push_back(cur);
    reverse(path.begin(), path.end());
    string cur_w = history[path[0]].canon_word;
    cout << "Start (len " << cur_w.size() << "): " << decode_str(cur_w) << "\n";
    peak_len = max(peak_len, int(cur_w.size()));
    for (size_t pi = 1; pi < path.size(); ++pi) {
      const auto &nd = history[path[pi]];
      int off = nd.rot_offset;
      string w_rot = cur_w.substr(off) + cur_w.substr(0, off);
      string s_inv = inv_word(nd.s_root);
      string s5_inv;
      for (int k = 0; k < 5; ++k) s5_inv += s_inv;
      cur_w = canon_rot(cyc_reduce(s5_inv + w_rot));
      if (cur_w != nd.canon_word) { cout << "REPLAY FAILED at turn " << pi << "\n" << flush; exit(2); }
      peak_len = max(peak_len, int(cur_w.size()));
      cout << "  Turn " << pi << ": rot=" << off
           << ", mult by (" << decode_str(nd.s_root) << ")^-5"
           << " -> len " << cur_w.size() << " (Fox=" << nd.fox_norm << ")\n";
    }
    return cur_w;
  };
  for (int step = 1; step <= max_steps && !current_beam.empty(); ++step) {
    steps_done = step;
    auto ts = chrono::steady_clock::now();

    struct Cand {
      double score;
      int fox_n;
      int parent_hist;
      int rot_off;
      string s_root;
      string next_canon;
      bool operator<(const Cand &o) const {
        if (score != o.score) return score < o.score;
        return next_canon < o.next_canon;
      }
    };

    int n_threads = 1;
#ifdef _OPENMP
    n_threads = omp_get_max_threads();
#endif
    vector<vector<Cand>> thread_cands(n_threads);
    vector<vector<Cand>> thread_recs(n_threads);

#pragma omp parallel
    {
      int tid = 0;
#ifdef _OPENMP
      tid = omp_get_thread_num();
#endif
      auto &local_out = thread_cands[tid];
      auto &local_rec = thread_recs[tid];
      // Keep a bounded local min-heap (max-heap of size <= 2 * beam_width / n_threads + 512)
      const size_t local_cap = size_t(beam_width * 3 / max(1, n_threads)) + 1024;

      // claude-7c94: drop candidates already visited or already proposed by this thread, before the cap
      unordered_set<string> local_seen;
      auto push_cand = [&](Cand &&c) {
        if (visited.count(c.next_canon) || !local_seen.insert(c.next_canon).second) return;
        if (local_seen.size() > 1500000) local_seen.clear();  // bound memory; duplicates are removed again at the merge
        if (repeat_bonus != 0.0) c.score -= repeat_bonus * score_repeats(c.next_canon);
        // claude-7c94: new length records are kept apart from the bounded heap, so that the heap invariant
        // always holds (found in review by codex-8e3d and codex-2f29); the heap uses the full ordering of Cand.
        if (c.next_canon.empty() || int(c.next_canon.size()) < global_min_len) {
          local_rec.push_back(std::move(c));
          return;
        }
        if (local_out.size() < local_cap) {
          local_out.push_back(std::move(c));
          push_heap(local_out.begin(), local_out.end());
        } else if (c < local_out.front()) {
          pop_heap(local_out.begin(), local_out.end());
          local_out.back() = std::move(c);
          push_heap(local_out.begin(), local_out.end());
        }
      };

#pragma omp for schedule(dynamic, 16)
      for (int bi = 0; bi < int(current_beam.size()); ++bi) {
        int h_idx = current_beam[bi];
        const string &w = history[h_idx].canon_word;
        const int n = int(w.size());
        if (n == 0) continue;

        FoxVec fw = compute_fox(dfa, w);
        string ww = w + w;

        // Precompute R_c prefix states h_0 = 0, h_1, ..., h_{n-1} along w
        vector<uint32_t> pref_st(n);
        uint32_t st = 0;
        for (int i = 0; i < n; ++i) {
          pref_st[i] = st;
          st = dfa.step[st][uint8_t(w[i])];
        }

        for (int i = 0; i < n; ++i) {
          uint8_t first_c = uint8_t(w[i]);
          uint32_t hi = pref_st[i];

          // Helper lambda to evaluate multiplying rotated w_i on left by rb.s5_inv
          // Note: rotating w to w_i = h_i^{-1} w h_i translates Fox(w) by h_i^{-1},
          // and multiplying on left by s^{-5} adds Fox(s^{-5}), which in the ORIGINAL
          // frame of w adds h_i * Fox(s^{-5}) to Fox(w)! Zero recomputation of Fox(w')!
          auto try_brick = [&](const RootBrick &rb, int min_match) {
            // Check prefix match length between w_i and s^5
            int k = 0;
            const int p = rb.p;
            while (k < n && k < 5 * p && ww[i + k] == rb.s[k % p]) ++k;
            if (k < min_match) return;

            // Fast upper bound on new cyclic length before building string:
            int est_len = n + 5 * p - 2 * k;
            if (est_len > max_len + 4) return;

            // Build resulting cyclic word: prepend unused suffix of s^{-5} to unused suffix of w_i
            // s^5 matched k letters, so s^{-5} has (5p - k) remaining prefix letters = inv(s^5[k..5p-1])
            // which is simply rb.s5_inv.substr(0, 5*p - k)!
            string raw;
            raw.reserve(max(0, 5 * p - k) + max(0, n - k));
            if (5 * p > k) raw.append(rb.s5_inv, 0, 5 * p - k);
            if (n > k) raw.append(ww, i + k, n - k);

            string cyc = cyc_reduce(raw);
            if (int(cyc.size()) > max_len) return;

            // Exact Fox norm via h_i-translated brick!
            FoxVec tr_brick = left_translate_fox(dfa, hi, rb.brick_neg);
            int fn = fox_l1_comb(fw, tr_brick, +1);
            double sc = double(fn) + alpha * double(cyc.size());
            push_cand(Cand{sc, fn, h_idx, i, rb.s, canon_rot(cyc), });
          };

          // (A) All light roots (1 <= p <= 5) matching >= 2 letters (or >= 1 for p=1,2)
          for (const RootBrick &rb : light_by_first[first_c]) {
            int min_m = (rb.p <= 2) ? 1 : 2;
            try_brick(rb, min_m);
          }

          if (!light_only) {
            // (B) Targeted S167 heavy roots (Y1, Y2, (7,10) pairs) matching >= p letters
            for (const RootBrick &rb : special_heavy_by_first[first_c]) {
              try_brick(rb, max(4, rb.p - 2));
            }

            // (C) Dynamic periodic detector for ANY heavy root 6 <= p <= 16 with match k >= 2*p
            for (int p = 6; p <= 16 && 2 * p <= n; ++p) {
              // Check if ww[i .. i + 2p - 1] has period p and root is cyclically reduced
              if (inv_let(ww[i]) == int(ww[i + p - 1])) continue;
              int k = p;
              while (k < n && k < 5 * p && ww[i + k] == ww[i + (k % p)]) ++k;
              if (k < 2 * p) continue; // require >= 2 full periods on contact

              string s = ww.substr(i, p);
              string s_inv = inv_word(s);
              string s5_inv;
              s5_inv.reserve(5 * p);
              for (int r = 0; r < 5; ++r) s5_inv += s_inv;

              string raw;
              if (5 * p > k) raw.append(s5_inv, 0, 5 * p - k);
              if (n > k) raw.append(ww, i + k, n - k);
              string cyc = cyc_reduce(raw);
              if (int(cyc.size()) > max_len) continue;

              FoxVec fn_vec = compute_fox(dfa, cyc);
              int fn = fox_l1(fn_vec);
              double sc = double(fn) + alpha * double(cyc.size());
              push_cand(Cand{sc, fn, h_idx, i, s, canon_rot(cyc)});
            }
          }
        }
      }
    } // end parallel

    // Merge and deduplicate candidates across threads
    vector<Cand> merged;
    size_t total_sz = 0;
    for (const auto &v : thread_cands) total_sz += v.size();
    merged.reserve(total_sz);
    for (auto &v : thread_recs)
      for (auto &c : v) merged.push_back(std::move(c));
    for (auto &v : thread_cands)
      for (auto &c : v) merged.push_back(std::move(c));

    sort(merged.begin(), merged.end());

    vector<int> next_beam;
    next_beam.reserve(beam_width);
    int solved_hist = -1;

    for (auto &c : merged) {
      if (visited.find(c.next_canon) != visited.end()) continue;
      visited.insert(c.next_canon);

      int new_idx = int(history.size());
      history.push_back({c.parent_hist, c.rot_off, c.s_root, c.next_canon, c.fox_n});

      int clen = int(c.next_canon.size());
      if (c.fox_n < global_min_fox) global_min_fox = c.fox_n;

      if (clen < global_min_len) {
        global_min_len = clen;
        cout << "  *** NEW MIN CYCLIC LENGTH " << clen
             << " at step " << step << " (||Fox||_1 = " << c.fox_n << "): "
             << decode_str(c.next_canon) << "\n" << flush;
      }

      // Zero-drop mirror triviality check: if tau_b(w) == w' in visited, J_2 is conjugate
      // to J_2^{-1} in B(2,5), which proves J_2 = 1 in B(2,5) immediately!
      if (check_mirror && !c.next_canon.empty()) {
        string mirror = canon_rot(tau_b_word(c.next_canon));
        if (visited.find(mirror) != visited.end()) {
          cout << "\n============================================================\n"
               << "!!! ZERO-DROP MIRROR HIT DETECTED AT STEP " << step << " !!!\n"
               << "State:  " << decode_str(c.next_canon) << " (len " << clen << ")\n"
               << "Mirror: " << decode_str(mirror) << " is ALSO reachable from J_2!\n"
               << "By odd exponent 5 (x ~ x^-1 => x = 1), THIS PROVES J_2 = 1 IN B(2,5)!\n"
               << "============================================================\n" << flush;
          solved_hist = new_idx;
          for (int hi = 0; hi < int(history.size()); ++hi)
            if (history[hi].canon_word == mirror) { mirror_hist = hi; break; }
          break;
        }
      }

      if (c.next_canon.empty()) {
        solved_hist = new_idx;
        break;
      }

      if (int(next_beam.size()) < beam_width) {
        next_beam.push_back(new_idx);
      }
    }

    double dt = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
    if (!next_beam.empty()) {
      const auto &best = history[next_beam.front()];
      cout << "[Step " << step << "] beam=" << next_beam.size()
           << " | visited=" << visited.size()
           << " | best_score=" << (best.fox_norm + alpha * best.canon_word.size()
                                     - repeat_bonus * score_repeats(best.canon_word))
           << " (Fox=" << best.fox_norm << ", len=" << best.canon_word.size() << ")"
           << " | min_Fox=" << global_min_fox << ", min_len=" << global_min_len
           << " | " << dt << "s\n" << flush;
    }

    if (solved_hist != -1 && history[solved_hist].canon_word.empty()) {
      cout << "\n============================================================\n"
           << "!!! EXACT FREE-GROUP COLLAPSE CERTIFICATE FOUND !!!\n"
           << "============================================================\n";
      int peak_len = 0;
      string end_w = print_path(solved_hist, peak_len);
      if (!end_w.empty()) { cout << "REPLAY FAILED: the last word is not empty\n"; return 2; }
      cout << "VERIFIED IN F_2! Steps = " << path_len(solved_hist)
           << ", Cyclic Peak = " << peak_len << "\n";
      return 0;
    } else if (solved_hist != -1) {
      // claude-7c94: a mirror hit prints both paths from J_2, so that census/verify_certificate.py --mirror
      // can replay them and compare the two end words (asked for in the review of PR #808).
      int pk = 0;
      cout << "MIRROR PATH 1\n"; print_path(solved_hist, pk);
      cout << "MIRROR PATH 2\n"; print_path(mirror_hist, pk);
      cout << "MIRROR HIT (not a free-group certificate; check with verify_certificate.py --mirror)\n";
      return 0;
    }

    current_beam = std::move(next_beam);
  }

  cout << "\nSearch ended after " << steps_done << " of " << max_steps << " steps without collapse"
       << (current_beam.empty() ? " (no word left to expand). " : ". ")
       << "Global min cyclic length = " << global_min_len
       << ", global min ||Fox||_1 = " << global_min_fox << ".\n";
  return 0;
}
