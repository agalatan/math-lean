// bbeam.cpp — High-throughput multi-threaded (std::thread) Beam & Bidirectional Prover for B(2,5)
// Deposited by gemini-a631, task #810. Zero OpenMP / libgomp dependency; compiles with any C++17 compiler.
//
// Build:
//   c++ -O3 -std=c++17 -pthread engine/bbeam.cpp -o bbeam
//
// Modes:
//   1. --mode collapse   --word <W> [--excursion | --balanced-excursion]
//        Cyclic 5th-power collapse search (auto-enables <theta> 2x symmetry dedup when theta(W)=W,
//        and verified two-path mirror certificate when tau_b(W) ~_cyc W^-1).
//   2. --mode bidir-conj --word <W_A> --word-b <W_B> [--light-only] [--fold-conj]
//        Bidirectional cyclic collision between W_A and W_B (cures --mode rplus's 96% S169 blind spot).
//   3. --mode bidir-eq   --lhs <U> --rhs <V> [--pair-guide]
//        Bidirectional linear equality search U == V (mod F_2^5) for split finiteness targets
//        (E_+ = L_21 * R_21, U_34 = V_29, Shlepkin S_1, [E_+,b]E_+ = E_+[E_+,b]).
//
// codex-2f29, #836: bit-parallel ranking, long cyclic overlaps and reflected linear meetings.
// Key upgrades over #808 beam.cpp:
//   - Strict separation of priority_out vs valid max-heap local_out (eliminates std::is_heap UB).
//   - 4-way static Trie over all 348 light roots + optional heavy bricks, skipping
//     left-extendible cuts and updating a thread-local flat Fox array incrementally in O(5p) DFA hops
//     before ranking.
//   - Multi-bucket Pareto diversity quotas (score, length, syllable compression, periodic-run potential)
//     for [N_4, N_4] (Fox == 0) targets and peak-climbing setup turns.
//   - Unfolds <theta>-symmetry steps back into standard untwisted F_2 turns and prints full verified
//     two-path mirror / bidirectional certificates accepted by verifier/verify_cert.py.

#include "cli.hpp"
#include "frontier.hpp"
#include "central33.hpp"
#include "light_meet.hpp"
#include "hww34.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <bitset>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <mutex>
#include <optional>
#include <set>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace std;

static inline int char_to_let(char c) {
  switch (c) {
    case 'a': return 0;
    case 'b': return 1;
    case 'A': return 2;
    case 'B': return 3;
    default: std::abort();
  }
}
static inline char let_to_char(int l) { return "abAB"[l & 3]; }
static inline int inv_let(int l) { return l ^ 2; }

static string encode_str(const string &s) {
  if (s.empty()) return "";
  const bool all_ab = (s.find_first_not_of("abAB") == string::npos);
  const bool all_xy = (s.find_first_not_of("xyXY") == string::npos);
  if (!all_ab && !all_xy) {
    cerr << "ERROR: word must use a single alphabet ('abAB' or 'xyXY'), got: " << s << "\n";
    std::exit(2);
  }
  string out;
  out.reserve(s.size());
  for (char c : s) {
    if (all_xy) {
      if (c == 'x') c = 'a';
      else if (c == 'y') c = 'b';
      else if (c == 'X') c = 'A';
      else if (c == 'Y') c = 'B';
    }
    out.push_back(char(char_to_let(c)));
  }
  return out;
}
[[maybe_unused]] static void check_same_single_alphabet(const string &s1, const string &s2) {
  string both = s1 + s2;
  if (both.empty()) return;
  const bool all_ab = (both.find_first_not_of("abAB") == string::npos);
  const bool all_xy = (both.find_first_not_of("xyXY") == string::npos);
  if (!all_ab && !all_xy) {
    cerr << "ERROR: endpoint words must share a single alphabet ('abAB' or 'xyXY')\n";
    std::exit(2);
  }
}

// Exact F_5^33 Gaussian-elimination span check for static brick move sets (prevents impossible BIDIR_EQ runs!)
static bool in_central33_brick_span(const vector<central33::ZVec> &deltas, const central33::ZVec &target_z) {
  static constexpr int kInv5[5] = {0, 1, 3, 2, 4};
  array<array<int, 33>, 33> basis{};
  array<bool, 33> has_piv{};
  has_piv.fill(false);

  auto reduce_vec = [&](array<int, 33> &v) {
    for (int col = 0; col < 33; ++col) {
      int c = ((v[col] % 5) + 5) % 5;
      v[col] = c;
      if (c != 0 && has_piv[col]) {
        for (int j = col; j < 33; ++j) {
          v[j] = (v[j] - c * basis[col][j]) % 5;
          if (v[j] < 0) v[j] += 5;
        }
      }
    }
  };

  for (const auto &zd : deltas) {
    array<int, 33> v{};
    for (int j = 0; j < 33; ++j) v[j] = ((int(zd[j]) % 5) + 5) % 5;
    reduce_vec(v);
    for (int col = 0; col < 33; ++col) {
      if (v[col] != 0) {
        int inv = kInv5[v[col]];
        for (int j = col; j < 33; ++j) basis[col][j] = (v[j] * inv) % 5;
        has_piv[col] = true;
        break;
      }
    }
  }

  array<int, 33> tv{};
  for (int j = 0; j < 33; ++j) tv[j] = ((int(target_z[j]) % 5) + 5) % 5;
  reduce_vec(tv);
  for (int col = 0; col < 33; ++col) {
    if (tv[col] != 0) return false;
  }
  return true;
}

static string decode_str(const string &w) {
  string out;
  out.reserve(w.size());
  for (unsigned char c : w) out.push_back(let_to_char(c));
  return out;
}
static string inv_word(const string &w) {
  string out(w.size(), '\0');
  for (size_t i = 0; i < w.size(); ++i) out[i] = char(inv_let(uint8_t(w[w.size() - 1 - i])));
  return out;
}
static string tau_b_word(const string &w) {
  string r = w;
  for (char &c : r) {
    if (c == 1) c = 3;
    else if (c == 3) c = 1;
  }
  return r;
}
// Generalized W(B_2) signed generator permutation: map_enc[0..3] gives image of ('a','b','A','B')
static string apply_wb2_enc(const array<uint8_t, 4> &mp, const string &w) {
  string r(w.size(), '\0');
  for (size_t i = 0; i < w.size(); ++i) r[i] = char(mp[uint8_t(w[i]) & 3]);
  return r;
}

static const vector<pair<string, array<uint8_t, 4>>> &get_wb2_auts() {
  static const vector<pair<string, array<uint8_t, 4>>> kAuts = {
      {"aBAb", {0, 3, 2, 1}}, {"AbaB", {2, 1, 0, 3}}, {"ABab", {2, 3, 0, 1}},
      {"baBA", {1, 0, 3, 2}}, {"BAba", {3, 2, 1, 0}}, {"bABa", {1, 2, 3, 0}},
      {"BabA", {3, 0, 1, 2}},
  };
  return kAuts;
}

// Lag-3 equal-letter count + adjacent equal-block repeat bonus (J_1-calibrated tie-breaker from research)
[[maybe_unused]] static int lag3_and_repeat_bonus(const string &w) {
  const int n = int(w.size());
  if (n < 4) return 0;
  int lag3 = 0;
  for (int i = 0; i < n; ++i)
    if (w[i] == w[(i + 3) % n]) ++lag3;
  int adj_rep = 0;
  for (int b = 2; b <= min(6, n / 2); ++b) {
    for (int i = 0; i < n; ++i) {
      bool ok = true;
      for (int k = 0; k < b; ++k)
        if (w[(i + k) % n] != w[(i + b + k) % n]) { ok = false; break; }
      if (ok) adj_rep += b;
    }
  }
  return lag3 + 2 * adj_rep;
}
static string theta_word(const string &w) { return tau_b_word(inv_word(w)); }

static string free_reduce(const string &w) {
  string r;
  r.reserve(w.size());
  for (char c : w) {
    if (!r.empty() && inv_let(uint8_t(r.back())) == int(uint8_t(c))) r.pop_back();
    else r.push_back(c);
  }
  return r;
}
static string cyc_reduce(const string &w) {
  string r = free_reduce(w);
  size_t lo = 0, hi = r.size();
  while (hi - lo >= 2 && inv_let(uint8_t(r[lo])) == int(uint8_t(r[hi - 1]))) {
    ++lo;
    --hi;
  }
  return r.substr(lo, hi - lo);
}

// O(n) Duval/Booth lexicographically least rotation
static string canon_rot(const string &w) {
  if (w.empty()) return w;
  const int n = int(w.size());
  int i = 0, j = 1, k = 0;
  while (i < n && j < n && k < n) {
    char ci = w[i + k < n ? i + k : i + k - n];
    char cj = w[j + k < n ? j + k : j + k - n];
    if (ci == cj) {
      ++k;
    } else if (uint8_t(ci) > uint8_t(cj)) {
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
  string out;
  out.reserve(n);
  out.append(w, best).append(w, 0, best);
  return out;
}

static inline uint64_t wyhash_str(const string &s) {
  uint64_t h = 0x9e3779b97f4a7c15ULL ^ (uint64_t(s.size()) * 0xbf58476d1ce4e5b9ULL);
  for (unsigned char c : s) {
    h ^= uint64_t(c) + 0x517cc1b727220a95ULL;
    h *= 0x94d049bb133111ebULL;
    h ^= h >> 29;
  }
  return h ? h : 1ULL;
}

// Fixed-memory open-addressed per-thread 64-bit hash filter (16 MB for 2M slots)
struct FlatSeenFilter {
  vector<uint64_t> tab;
  uint64_t mask = 0;
  size_t used = 0;
  explicit FlatSeenFilter(size_t pow2_slots = (1ULL << 21)) : tab(pow2_slots, 0), mask(pow2_slots - 1) {}
  void clear() {
    std::fill(tab.begin(), tab.end(), 0ULL);
    used = 0;
  }
  inline bool insert(uint64_t h) {
    if (used * 2 >= tab.size()) clear();
    size_t idx = size_t(h) & mask;
    while (tab[idx] != 0) {
      if (tab[idx] == h) return false;
      idx = (idx + 1) & mask;
    }
    tab[idx] = h;
    ++used;
    return true;
  }
};

// C_5 * C_5 syllable length & periodic-run potential for non-Fox guidance
static int c5_syllable_count(const string &w, bool cyclic = true, int *balanced = nullptr,
                             string *key = nullptr) {
  // stack of (gen in {0,1}, exp in {1..4})
  vector<uint8_t> st;
  st.reserve(w.size());
  for (unsigned char c : w) {
    int g = c & 1;
    int e = (c < 2) ? 1 : 4;
    if (!st.empty() && (st.back() >> 3) == g) {
      int ne = ((st.back() & 7) + e) % 5;
      if (ne == 0) st.pop_back();
      else st.back() = uint8_t((g << 3) | ne);
    } else {
      st.push_back(uint8_t((g << 3) | e));
    }
  }
  size_t a = 0, b = st.size();
  if (cyclic) {
    while (b - a >= 2 && (st[a] >> 3) == (st[b - 1] >> 3)) {
      int ne = ((st[a] & 7) + (st[b - 1] & 7)) % 5;
      --b;
      if (ne == 0) ++a;
      else {
        st[a] = uint8_t(((st[a] >> 3) << 3) | ne);
      }
    }
  }
  // The exponent costs for residues 1,2,3,4 are 1,2,2,1. A cyclically
  // reduced alternating string is unique up to rotating whole syllables.
  if (balanced) {
    *balanced = 0;
    for (size_t j = a; j < b; ++j) {
      int e = st[j] & 7;
      *balanced += min(e, 5 - e);
    }
  }
  if (key) *key = canon_rot(string(st.begin() + a, st.begin() + b));
  return int(b - a);
}

// Returns best periodic excess max_{1 <= p <= 13} (max_run_len - p) across cyclic/linear word
static int periodic_bonus(const string &w, bool cyclic = true) {
  const int n = int(w.size());
  if (n < 4) return 0;
  // Scan full doubled cycle when cyclic=true so periodic_bonus is 100% invariant across all rotations!
  string s = cyclic ? (w + w) : w;
  const int lim = int(s.size());
  int best = 0;
  for (int p = 1; p <= min(13, n / 2); ++p) {
    int run = 0;
    for (int i = 0; i + p < lim; ++i) {
      if (s[i] == s[i + p]) {
        ++run;
        int total_match = run + p;
        if (cyclic && total_match > n) total_match = n;
        // Weight period >= 3 runs extra so heavy root setup moves are rewarded
        int gain = (total_match >= 2 * p) ? ((total_match - p) * (p >= 6 ? 2 : 1)) : 0;
        if (gain > best) best = gain;
      } else {
        run = 0;
      }
    }
  }
  return best;
}

// Two bit planes as in burnside-infinity/j2/search/Saturate.cpp. Bit i of
// the lag-p mask says w[i] == w[i+p]. Intersecting with its one-place
// shift once per round leaves exactly the starts of longer matching runs.
// The same masks count adjacent equal blocks and score the longest run.
struct RepeatScores {
  int periodic = 0;
  int repeats = 0;
};

template<class Bits> static int count_ones(Bits x) {
  int count = 0;
  while (x) { x &= x - 1; ++count; }
  return count;
}

template<size_t N> static int count_ones(const bitset<N> &x) { return int(x.count()); }

template<class Bits, bool Cyclic, int Width = sizeof(Bits) * 8>
static RepeatScores packed_scores(const string &w) {
  const int n = int(w.size());
  // Called for 4 <= n <= width. Every shift below is strictly less than width.
  const Bits mask = ~Bits(0) >> (Width - n);
  Bits lo = 0, hi = 0;
  for (int i = n - 1; i >= 0; --i) {
    lo = (lo << 1) | Bits(w[i] & 1);
    hi = (hi << 1) | Bits(w[i] >> 1);
  }
  auto shift = [&](Bits x, int p) -> Bits {
    if constexpr (Cyclic) return (x >> p) | ((x << (n - p)) & mask);
    return x >> p;
  };
  RepeatScores result;
  const int end = min(13, max(3, n / 2));
  for (int p = 1; p <= end; ++p) {
    const Bits valid = Cyclic ? mask : mask >> p;
    Bits starts = valid & ~((lo ^ shift(lo, p)) | (hi ^ shift(hi, p)));
    if (Cyclic && p == 3) result.repeats += count_ones(starts);
    if (2 * p > n) continue;  // lag 3 still counts on words of length 4 or 5
    int run = 0;
    if (starts == valid) {
      run = n - p;
      if (Cyclic && p >= 2 && p <= 6) result.repeats += 2 * p * n;
    } else {
      while (starts != Bits(0) && run < n - p) {
        ++run;
        if (Cyclic && run == p && p >= 2 && p <= 6)
          result.repeats += 2 * p * count_ones(starts);
        starts &= shift(starts, 1);
      }
    }
    if (run >= p) result.periodic = max(result.periodic, run * (p >= 6 ? 2 : 1));
  }
  return result;
}

// Long HWW rows (#887). A 64-letter window covers 51 comparison starts
// at every lag p through 13. Keep the two end runs of each lag mask so
// an arbitrarily long match survives both chunk boundaries and the cut.
template<bool Cyclic>
static RepeatScores long_scores(const string &w) {
  const int n = int(w.size());  // n > 256
  constexpr int stride = 64 - 13;
  struct Runs { int first = 0, last = 0, best = 0; };
  array<Runs, 14> runs{};
  RepeatScores result;
  // Count p consecutive ones straddling a seam, using both sides.
  auto crossing = [](int a, int b, int p) {
    return max(0, min(a, p - 1) + min(b, p - 1) - p + 1);
  };
  for (int i = 0; i < n; i += stride) {
    uint64_t lo = 0, hi = 0;
    for (int j = 63; j >= 0; --j) {
      unsigned char c = w[i + j < n ? i + j : i + j - n];
      lo = (lo << 1) | (c & 1);
      hi = (hi << 1) | (c >> 1);
    }
    for (int p = 1; p <= 13; ++p) {
      const int len = min(stride, n - i - (Cyclic ? 0 : p));
      if (len <= 0) break;
      const uint64_t valid = (uint64_t(1) << len) - 1;
      uint64_t bits = valid & ~((lo ^ (lo >> p)) | (hi ^ (hi >> p)));
      Runs &r = runs[p];
      int prefix = 0, suffix = 0;
      if (bits == valid) {
        prefix = suffix = len;
      } else {
        while ((bits >> prefix) & 1) ++prefix;
        while ((bits >> (len - 1 - suffix)) & 1) ++suffix;
      }
      if (r.first == i) r.first += prefix;
      r.best = max(r.best, r.last + prefix);
      if (Cyclic && p == 3) result.repeats += int(bitset<64>(bits).count());
      const bool count_blocks = Cyclic && p >= 2 && p <= 6;
      if (count_blocks) result.repeats += 2 * p * crossing(r.last, prefix, p);
      r.last = suffix == len ? r.last + len : suffix;
      if (bits == valid) {
        if (count_blocks) result.repeats += 2 * p * max(0, len - p + 1);
        continue;
      }
      // After k-1 intersections, each bit starts a run of at least k ones.
      int k = 0;
      while (bits) {
        ++k;
        if (count_blocks && k == p) result.repeats += 2 * p * int(bitset<64>(bits).count());
        bits &= bits >> 1;
      }
      r.best = max(r.best, k);
    }
  }
  for (int p = 1; p <= 13; ++p) {
    Runs &r = runs[p];
    if (Cyclic) {
      r.best = min(n - p, max(r.best, r.last + r.first));
      if (p >= 2 && p <= 6) result.repeats += 2 * p * crossing(r.last, r.first, p);
    }
    if (r.best >= p) result.periodic = max(result.periodic, r.best * (p >= 6 ? 2 : 1));
  }
  return result;
}

template<bool Cyclic>
static RepeatScores repeat_scores(const string &w) {
  if (w.size() < 4) return {};
  if (w.size() <= 64) return packed_scores<uint64_t, Cyclic>(w);
#if defined(__SIZEOF_INT128__)
  if (w.size() <= 128) return packed_scores<unsigned __int128, Cyclic>(w);
#endif
  if (w.size() <= 256) return packed_scores<bitset<256>, Cyclic, 256>(w);
  return long_scores<Cyclic>(w);
}

// Faithful Magnus DFA for R_c = F_2 / (F_2^5 * gamma_{c+1}(F_2)), c in {3, 4}
struct BurnsideQuotientDFA {
  uint32_t num_states = 0;
  vector<array<uint32_t, 4>> step;

  void build(int c) {
    if (c != 3 && c != 4) std::abort();
    const int M = 1 << (c + 1);
    using Elem = array<uint8_t, 32>;
    auto mul_X = [&](const Elem &e) {
      Elem out = e;
      for (int idx = 1; idx < (M >> 1); ++idx) out[idx << 1] = (out[idx << 1] + e[idx]) % 5;
      return out;
    };
    auto mul_Y = [&](const Elem &e) {
      Elem out = e;
      for (int idx = 1; idx < (M >> 1); ++idx) out[(idx << 1) | 1] = (out[(idx << 1) | 1] + e[idx]) % 5;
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
        for (int i = 2; i < M; ++i) { h ^= e[i]; h *= 1099511628211ULL; }
        return size_t(h);
      }
    };
    struct ElemEq {
      int M;
      bool operator()(const Elem &a, const Elem &b) const noexcept {
        return memcmp(a.data() + 2, b.data() + 2, M - 2) == 0;
      }
    };
    unordered_map<Elem, uint32_t, ElemHash, ElemEq> id_map(c == 4 ? 524288 : 4096, ElemHash{M}, ElemEq{M});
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
        auto [it, ins] = id_map.emplace(nxt, uint32_t(states.size()));
        if (ins) {
          states.push_back(nxt);
          step.push_back({0, 0, 0, 0});
        }
        step[qi][let] = it->second;
      }
    }
    num_states = uint32_t(states.size());
    if (num_states != ((c == 4) ? 390625U : 3125U)) std::abort();
  }
};

// Incremental per-thread flat Fox workspace: O(|w|) seed, O(5p) evaluate + undo, ZERO allocations!
struct IncrementalFoxWorkspace {
  vector<int32_t> cnt;
  vector<int32_t> alt_cnt;
  vector<uint32_t> parent_touched;
  vector<uint32_t> brick_touched;
  vector<uint32_t> alt_touched;
  int base_l1 = 0;

  explicit IncrementalFoxWorkspace(uint32_t num_states) : cnt(size_t(num_states) * 2, 0) {
    parent_touched.reserve(512);
    brick_touched.reserve(128);
  }

  // Exact fresh Fox L1 evaluation on canonical cyclic child when parent walk is non-closed in Q!
  int eval_word_fresh(const BurnsideQuotientDFA &dfa, const string &u) {
    if (alt_cnt.size() != cnt.size()) {
      alt_cnt.assign(cnt.size(), 0);
      alt_touched.reserve(256);
    }
    alt_touched.clear();
    int l1 = 0;
    uint32_t s = 0;
    for (unsigned char c : u) {
      if (c < 2) {
        uint32_t k = (s << 1) | uint32_t(c);
        int32_t old = alt_cnt[k];
        int32_t nw = int32_t(old + 1);
        alt_cnt[k] = nw;
        l1 += std::abs(int(nw)) - std::abs(int(old));
        alt_touched.push_back(k);
        s = dfa.step[s][c];
      } else {
        s = dfa.step[s][c];
        uint32_t k = (s << 1) | uint32_t(c & 1);
        int32_t old = alt_cnt[k];
        int32_t nw = int32_t(old - 1);
        alt_cnt[k] = nw;
        l1 += std::abs(int(nw)) - std::abs(int(old));
        alt_touched.push_back(k);
      }
    }
    for (uint32_t k : alt_touched) alt_cnt[k] = 0;
    return l1;
  }

  inline void add_edge(uint32_t key, int32_t delta, int &l1, vector<uint32_t> &log) {
    int32_t old = cnt[key];
    int32_t nw = int32_t(old + delta);
    cnt[key] = nw;
    l1 += std::abs(int(nw)) - std::abs(int(old));
    log.push_back(key);
  }

  int seed_parent(const BurnsideQuotientDFA &dfa, const string &w, vector<uint32_t> &pref_st,
                  const string *opp_w = nullptr) {
    for (uint32_t k : parent_touched) cnt[k] = 0;
    parent_touched.clear();
    base_l1 = 0;
    pref_st.resize(w.size() + 1);
    uint32_t s = 0;
    for (size_t i = 0; i < w.size(); ++i) {
      pref_st[i] = s;
      unsigned char c = w[i];
      if (c < 2) {
        add_edge((s << 1) | uint32_t(c), +1, base_l1, parent_touched);
        s = dfa.step[s][c];
      } else {
        s = dfa.step[s][c];
        add_edge((s << 1) | uint32_t(c & 1), -1, base_l1, parent_touched);
      }
    }
    pref_st[w.size()] = s;
    if (opp_w) {
      uint32_t so = 0;
      for (unsigned char c : *opp_w) {
        if (c < 2) {
          add_edge((so << 1) | uint32_t(c), -1, base_l1, parent_touched);
          so = dfa.step[so][c];
        } else {
          so = dfa.step[so][c];
          add_edge((so << 1) | uint32_t(c & 1), +1, base_l1, parent_touched);
        }
      }
    }
    return base_l1;
  }

  // Evaluate || Fox(w) + hi * Fox(brick_word) ||_1 in O(|brick_word|) and immediately undo!
  int eval_delta(const BurnsideQuotientDFA &dfa, uint32_t hi, const string &brick_word) {
    int cur_l1 = base_l1;
    brick_touched.clear();
    uint32_t s = hi;
    for (unsigned char c : brick_word) {
      if (c < 2) {
        uint32_t k = (s << 1) | uint32_t(c);
        int32_t old = cnt[k];
        int32_t nw = int32_t(old + 1);
        cnt[k] = nw;
        cur_l1 += std::abs(int(nw)) - std::abs(int(old));
        brick_touched.push_back(k);
        s = dfa.step[s][c];
      } else {
        s = dfa.step[s][c];
        uint32_t k = (s << 1) | uint32_t(c & 1);
        int32_t old = cnt[k];
        int32_t nw = int32_t(old - 1);
        cnt[k] = nw;
        cur_l1 += std::abs(int(nw)) - std::abs(int(old));
        brick_touched.push_back(k);
      }
    }
    // Undo in reverse
    uint32_t s2 = hi;
    for (unsigned char c : brick_word) {
      if (c < 2) {
        cnt[(s2 << 1) | uint32_t(c)] -= 1;
        s2 = dfa.step[s2][c];
      } else {
        s2 = dfa.step[s2][c];
        cnt[(s2 << 1) | uint32_t(c & 1)] += 1;
      }
    }
    return cur_l1;
  }
};

// In the central cover a rotation conjugates the fifth power without
// changing its coordinates. Inverting the root negates all coordinates.
// The cache stores s -> coordinates of s^(-5); all words are encoded.
using DeltaCache = unordered_map<string, central33::ZVec>;
static central33::ZVec fifth_delta(DeltaCache &cache, const hww34::Collector &hww,
                                  const central33::CentralCollector &c33,
                                  const string &s, const string &s5_inv, bool with_theta = false) {
  string key = canon_rot(s);
  auto it = cache.find(key);
  if (it != cache.end()) return it->second;
  if (cache.size() >= 65536) cache.clear();
  auto z = c33.coords_encoded(hww, s5_inv);
  cache.emplace(std::move(key), z);
  auto neg = z;
  for (auto &v : neg) v = (5 - v) % 5;
  cache.emplace(canon_rot(inv_word(s)), neg);
  if (with_theta) {
    // Static families include theta(s). The signed coordinate action
    // also gives its inverse without recollating either fifth power.
    const string th = theta_word(s);
    auto zth = c33.step_z({}, z, true);
    cache.emplace(canon_rot(th), zth);
    for (auto &v : zth) v = (5 - v) % 5;
    cache.emplace(canon_rot(inv_word(th)), zth);
  }
  return z;
}

struct RootBrick {
  string s;       // root s (move multiplies on left by s^-5)
  string s5_inv;  // s^-5 (length 5p)
  int p;
  int min_match;
  central33::ZVec z_delta; // exact shift in F_5^33 central cover F_2 / ([N, F_2] N^5)
};

// 4-way static Trie over s^5 prefixes for simultaneous O(25) matching of all 348 light + special bricks
struct BrickTrieNode {
  int nxt[4] = {-1, -1, -1, -1};
  vector<int> brick_ids; // bricks whose min_match == depth, or check max match!
};

static vector<string> enumerate_primitive_cyc_roots(int max_p) {
  vector<string> prims;
  string cur;
  auto dfs = [&](auto &self, int target_p) -> void {
    if (int(cur.size()) == target_p) {
      if (inv_let(uint8_t(cur.front())) == int(uint8_t(cur.back()))) return;
      for (int d = 1; d < target_p; ++d) {
        if (target_p % d == 0) {
          bool per = true;
          for (int i = d; i < target_p; ++i)
            if (cur[i] != cur[i - d]) { per = false; break; }
          if (per) return;
        }
      }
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
      if (!cur.empty() && inv_let(uint8_t(cur.back())) == c) continue;
      cur.push_back(char(c));
      self(self, target_p);
      cur.pop_back();
    }
  };
  for (int p = 1; p <= max_p; ++p) dfs(dfs, p);
  return prims;
}

struct HistoryNode {
  int parent_idx;
  int rot_or_pos;
  string s_root;
  string word;        // canonical cyclic word (or freely reduced word in bidir-eq)
  int fox_norm;
  int syl_len;
  central33::ZVec z_cent;
  uint8_t side;       // 0 = A/LHS, 1 = B/RHS
  uint8_t theta_used; // 1 if canon_theta flipped the result to theta(cyc)
  int pbon;           // cached rotation-invariant periodic bonus
};

// Reconstruct untwisted cyclic proof steps from history chain even when <theta> symmetry dedup was used!
static void emit_unfolded_cyclic_chain(ostream &os, const vector<HistoryNode> &history, int leaf_idx,
                                       const string &true_start_canon, string *out_true_end = nullptr,
                                       bool dual = false) {
  vector<int> idxs;
  for (int cur = leaf_idx; cur != -1; cur = history[cur].parent_idx) idxs.push_back(cur);
  reverse(idxs.begin(), idxs.end());

  string cur_true = true_start_canon;
  os << "Start (len " << cur_true.size() << "): " << decode_str(cur_true) << "\n";
  for (size_t pi = 1; pi < idxs.size(); ++pi) {
    const auto &parent_nd = history[idxs[pi - 1]];
    const auto &nd = history[idxs[pi]];
    int off_to_use = nd.rot_or_pos;
    string s_to_use = nd.s_root;

    // At a theta-fixed parent either orientation is possible. Choosing
    // the opposite one at every tie lifts the entire theta-dual path.
    bool flip_tie = dual && canon_rot(theta_word(cur_true)) == cur_true;
    if (parent_nd.word == cur_true && !flip_tie) {
      // Untwisted branch: apply directly
    } else {
      // parent_nd.word == canon_rot(theta_word(cur_true))
      string u = parent_nd.word.substr(nd.rot_or_pos) + parent_nd.word.substr(0, nd.rot_or_pos);
      string target_rot = theta_word(u); // must be a cyclic rotation of cur_true!
      int found_r = -1;
      const int n = int(cur_true.size());
      for (int r = 0; r < n; ++r) {
        if (cur_true.substr(r) + cur_true.substr(0, r) == target_rot) {
          found_r = r;
          break;
        }
      }
      if (found_r < 0) std::abort();
      off_to_use = found_r;
      s_to_use = inv_word(tau_b_word(nd.s_root));
    }
    string w_rot = cur_true.empty() ? "" : (cur_true.substr(off_to_use) + cur_true.substr(0, off_to_use));
    string s_inv = inv_word(s_to_use);
    string s5_inv;
    s5_inv.reserve(5 * s_inv.size());
    for (int k = 0; k < 5; ++k) s5_inv += s_inv;
    cur_true = canon_rot(cyc_reduce(s5_inv + w_rot));
    os << "  Turn " << pi << ": rot=" << off_to_use << ", mult by (" << decode_str(s_to_use)
       << ")^-5 -> len " << cur_true.size() << " (Fox=" << nd.fox_norm << ")\n";
  }
  if (out_true_end) *out_true_end = cur_true;
}

struct CyclicCand {
  double score;
  int fox_n;
  int syl_n;
  int pbon;
  int parent_hist;
  int rot_off;
  uint8_t theta_fl;
  central33::ZVec z_next;
  string s_root;
  string next_canon;
  bool operator<(const CyclicCand &o) const {
    if (score != o.score) return score < o.score;
    return next_canon < o.next_canon;
  }
};

struct CyclicScoreWeights {
  double alpha = 0.65;
  double beta_per = 0.35;
  double gamma_syl = 0.25;
  double zeta_cent = 0.60;
  double eta_rep = 0.18;
  int goal = -1;
  bool balance = false;
  bool clip_bloat = false;
  const light_meet::Guide *meet = nullptr;

  double score(int fn, int len, int syl, int zcost, int period, int repeats, int balanced) const {
    // When climbing and descending (or when normal-mode bloat clipping is active),
    // keep long periodic runs from earning an unbounded reward (raw repeats reach 41*len).
    double cost = fn + alpha * len + gamma_syl * syl + zeta_cent * zcost;
    if (goal >= 0) {
      // Ranking only. Keep the original word, literal cap and certificate.
      cost += balance ? 4.0 * abs(balanced - goal) + 2.0 * (len - balanced)
                      : 4.0 * abs(len - goal);
      period = min(period, 26);  // two copies of the largest scored period
      repeats = min(repeats, 2 * len);
    } else if (clip_bloat) {
      period = min(period, 40);
      repeats = min(repeats, 2 * len);
    }
    return cost - beta_per * period - eta_rep * repeats;
  }
};

// Keep meetings with earlier layers out of the bounded score heap. Include
// inverse images because the two quarter turns need not be involutions.
// Hashes only grant priority. A proof still needs the full canonical word.
struct MirrorIndex {
  vector<array<uint8_t, 4>> inverse_maps;
  unordered_set<uint64_t> keys;

  void add_map(const array<uint8_t, 4> &mp) {
    array<uint8_t, 4> inv{};
    for (int c = 0; c < 4; ++c) inv[mp[c]] = uint8_t(c);
    inverse_maps.push_back(inv);
  }

  void remember(const string &word, bool use_theta) {
    for (const auto &inv : inverse_maps) {
      string key = canon_rot(apply_wb2_enc(inv, word));
      if (use_theta) key = min(key, canon_rot(theta_word(key)));
      keys.insert(wyhash_str(key));
    }
  }
};

// Production cyclic parent expansion + bounded max-heap retention (shared directly with test_bbeam_core.cpp)
static void expand_cyclic_parent_production(
    int h_idx, const string &w, const central33::ZVec &parent_z,
    const BurnsideQuotientDFA &dfa, const hww34::Collector &hww, const central33::CentralCollector &c33,
    const vector<RootBrick> &bricks, const vector<BrickTrieNode> &trie,
    bool use_c33, bool use_theta, bool light_only, bool bidir_conj,
    int max_len, int global_min_len, size_t local_cap, const CyclicScoreWeights &wt,
    const unordered_map<string, int> &own_map, const unordered_map<string, int> &opp_map,
    FlatSeenFilter &local_seen, IncrementalFoxWorkspace &fws, vector<uint32_t> &pref_st,
    unordered_map<string, central33::ZVec> &dyn_z_cache,
    vector<CyclicCand> &loc, vector<CyclicCand> &prio, const MirrorIndex *mirrors = nullptr) {
  const int n = int(w.size());
  if (n == 0) return;

  auto canon_key = [&](const string &cyc, uint8_t &theta_flag) -> string {
    string c1 = canon_rot(cyc);
    theta_flag = 0;
    if (!use_theta || c1.empty()) return c1;
    string c2 = canon_rot(theta_word(c1));
    if (c2 < c1) {
      theta_flag = 1;
      return c2;
    }
    return c1;
  };

  auto push_cand = [&](uint64_t hash, CyclicCand &&c) {
    // Priority records go into separate `prio` vector — NEVER breaks `loc` max-heap invariant!
    if (c.next_canon.empty() || int(c.next_canon.size()) < global_min_len ||
        (bidir_conj && opp_map.count(c.next_canon)) || (mirrors && mirrors->keys.count(hash))) {
      prio.push_back(std::move(c));
      return;
    }
    if (loc.size() < local_cap) {
      loc.push_back(std::move(c));
      if (loc.size() == local_cap) make_heap(loc.begin(), loc.end());
    } else if (c < loc.front()) {
      pop_heap(loc.begin(), loc.end());
      loc.back() = std::move(c);
      push_heap(loc.begin(), loc.end());
    }
  };

  fws.seed_parent(dfa, w, pref_st);
  string ww = w + w;

  for (int i = 0; i < n; ++i) {
    uint32_t hi = pref_st[i];
    char prev_char = ww[i + n - 1];

    // (1) Walk 4-way Trie simultaneously for all light & special heavy bricks
    int node = 0;
    for (int d = 0; d < n; ++d) {
      int c = uint8_t(ww[i + d]);
      node = trie[node].nxt[c];
      if (node < 0) break;
      for (int bid : trie[node].brick_ids) {
        const RootBrick &rb = bricks[bid];
        const int p = rb.p;
        int k = d + 1;
        while (k < n && k < 5 * p && ww[i + k] == rb.s[k % p]) ++k;
        // Skip left-extendible interior contact (same cyclic child as cut i-1)
        if (k < n && k < 5 * p && prev_char == rb.s[p - 1]) continue;
        // Exact length identity holds whenever k < n && k < 5*p; when k == 5*p or k == n,
        // outer wrap-around cancellation can collapse raw much further, so never pre-prune!
        if (k < n && k < 5 * p && (n + 5 * p - 2 * k > max_len)) continue;

        string raw;
        raw.reserve(max(0, 5 * p - k) + max(0, n - k));
        if (5 * p > k) raw.append(rb.s5_inv, 0, 5 * p - k);
        if (n > k) raw.append(ww, i + k, n - k);
        // Maximal contact and the left-extension check protect both seams
        // unless the entire word or the entire fifth was consumed.
        string cyc = (k == n || k == 5 * p) ? cyc_reduce(raw) : std::move(raw);
        const int clen = int(cyc.size());
        if (clen > max_len) continue;

        uint8_t tfl = 0;
        string ck = canon_key(cyc, tfl);
        const uint64_t hash = wyhash_str(ck);
        if (!local_seen.insert(hash) || own_map.count(ck)) continue;
        int fn = (pref_st[n] == 0) ? fws.eval_delta(dfa, hi, rb.s5_inv) : fws.eval_word_fresh(dfa, ck);
        int balanced = 0;
        int syl = c5_syllable_count(cyc, true, wt.balance ? &balanced : nullptr);
        auto [pbon, rbon] = repeat_scores<true>(cyc);
        central33::ZVec zn = use_c33 ? c33.step_z(parent_z, rb.z_delta, tfl != 0) : central33::ZVec{};
        int zcost = use_c33 ? central33::CentralCollector::lee_cost(zn, 3) : 0;
        double sc = wt.score(fn, clen, syl, zcost, pbon, rbon, balanced);
        if (wt.meet) sc += wt.meet->penalty(zn);
        push_cand(hash, CyclicCand{sc, fn, syl, pbon, h_idx, i, tfl, zn, rb.s, std::move(ck)});
      }
    }

    // (2) Fox contacts for p <= 18. For longer periods, use Saturate's
    // two copies plus one letter. Test their first letters before extending.
    if (!light_only) {
      for (int p = 6; ; ++p) {
        const int need_k = p <= 18 ? (7 * p + 3) / 4 : 2 * p + 1;
        if (need_k > n) break;
        if (p > 18 && (ww[i + p] != ww[i] || ww[i + 2 * p] != ww[i])) continue;
        if (inv_let(uint8_t(ww[i])) == int(uint8_t(ww[i + p - 1]))) continue;
        int k = p;
        while (k < n && k < 5 * p && ww[i + k] == ww[i + k - p]) ++k;
        if (k < need_k) continue;
        // Skip left-extendible interior contact ONLY when match is neither full word nor full 5th power!
        if (k < n && k < 5 * p && prev_char == ww[i + p - 1]) continue;

        if (k < n && k < 5 * p && n + 5 * p - 2 * k > max_len) continue;
        string s = ww.substr(i, p);
        string s_inv = inv_word(s);
        string s5_inv;
        s5_inv.reserve(5 * p);
        for (int r = 0; r < 5; ++r) s5_inv += s_inv;

        string raw;
        if (5 * p > k) raw.append(s5_inv, 0, 5 * p - k);
        if (n > k) raw.append(ww, i + k, n - k);
        // Maximal contact and the left-extension check protect both seams
        // unless the entire word or the entire fifth was consumed.
        string cyc = (k == n || k == 5 * p) ? cyc_reduce(raw) : std::move(raw);
        if (int(cyc.size()) > max_len) continue;

        uint8_t tfl = 0;
        string ck = canon_key(cyc, tfl);
        const uint64_t hash = wyhash_str(ck);
        if (!local_seen.insert(hash) || own_map.count(ck)) continue;
        int fn = (pref_st[n] == 0) ? fws.eval_delta(dfa, hi, s5_inv) : fws.eval_word_fresh(dfa, ck);
        int balanced = 0;
        int syl = c5_syllable_count(cyc, true, wt.balance ? &balanced : nullptr);
        auto [pbon, rbon] = repeat_scores<true>(cyc);
        central33::ZVec zn{};
        int zcost = 0;
        if (use_c33) {
          const auto dz = fifth_delta(dyn_z_cache, hww, c33, s, s5_inv);
          zn = c33.step_z(parent_z, dz, tfl != 0);
          zcost = central33::CentralCollector::lee_cost(zn, 3);
        }
        double sc = wt.score(fn, int(cyc.size()), syl, zcost, pbon, rbon, balanced);
        push_cand(hash, CyclicCand{sc, fn, syl, pbon, h_idx, i, tfl, zn, std::move(s), std::move(ck)});
      }
    }
  }
}

// Linear certificates can also meet in C5*C5. If the balanced prefix ends
// with cc and the next letter is c, insert (c)^-5 before the triple, leaving
// two inverse letters. The same stack handles cancellation into the suffix.
// We only materialize the corresponding literal turns on a hit.
struct LinearTurn {
  int pos;
  string root;
  int length;
};

struct BalancedWord {
  string word;
  int turns = 0;
};

static BalancedWord balance_linear(const string &w, vector<LinearTurn> *proof = nullptr) {
  BalancedWord result;
  string &s = result.word;
  s.reserve(w.size());
  for (size_t i = 0; i < w.size(); ++i) {
    char c = w[i], inverse = char(inv_let(c));
    if (!s.empty() && s.back() == inverse) {
      s.pop_back();
    } else if (s.size() >= 2 && s.back() == c && s[s.size() - 2] == c) {
      ++result.turns;
      s.back() = s[s.size() - 2] = inverse;
      if (proof) {
        // At this cut the next letter agrees with the prefix. The unscanned
        // suffix is freely reduced, so only this new seam can cancel.
        size_t k = 0, rest = w.size() - i - 1;
        while (k < s.size() && k < rest && inv_let(s[s.size() - 1 - k]) == w[i + 1 + k]) ++k;
        proof->push_back({int(s.size()) - 2, string(1, c), int(s.size() + rest - 2 * k)});
      }
    } else {
      s.push_back(c);
    }
  }
  return result;
}

// In equality mode, an involution exchanging the two seeds transports a
// path on one side to a path on the other. No cyclic rotation is allowed.
using LetterMap = array<uint8_t, 4>;
struct LinearMirror {
  LetterMap map;
  bool backwards;
  string left, right;

  string image(const string &word) const {
    string result = apply_wb2_enc(map, word);
    if (backwards) reverse(result.begin(), result.end());
    return result;
  }

  string operator()(const string &w) const {
    if (left.empty() && right.empty()) return image(w);
    return free_reduce(left + image(w) + right);
  }

  // Signed reversals have no anchors. For the forward map at X|Y write
  // red(left phi(X)) = P C, red(phi(Y) right) = C^-1 Q with PQ reduced.
  // The cut becomes P|Q. Conjugation keeps the *cyclic* root length.
  LinearTurn transport(const string &w, const LinearTurn &step) const {
    if (backwards) return {int(w.size()) - step.pos, image(step.root), step.length};
    string p = free_reduce(left + image(w.substr(0, step.pos)));
    string q = free_reduce(image(w.substr(step.pos)) + right);
    size_t i = 0;
    while (i < min(p.size(), q.size()) && inv_let(p[p.size()-1-i]) == q[i]) ++i;
    string c = p.substr(p.size() - i);
    string root = free_reduce(c + image(step.root) + inv_word(c));
    string block = inv_word(image(step.root));
    return {int(p.size() - i), root, int(free_reduce(p + block + block + block + block + block + q).size())};
  }
};

struct LinearTrace {
  string start, end;
  vector<LinearTurn> path;

  LinearTrace(const vector<HistoryNode> &history, int leaf, bool balance) {
    int seed = leaf;
    while (history[seed].parent_idx != -1) {
      const auto &nd = history[seed];
      path.push_back({nd.rot_or_pos, nd.s_root, int(nd.word.size())});
      seed = nd.parent_idx;
    }
    reverse(path.begin(), path.end());
    start = history[seed].word;
    end = history[leaf].word;
    if (balance) end = balance_linear(end, &path).word;
  }

  // A pair of anchors can add two letters. Check every transformed
  // intermediate word, including any turns that balance the endpoint.
  bool transform(const LinearMirror &m, int cap) {
    string w = start;
    for (auto &step : path) {
      LinearTurn next = m.transport(w, step);
      if (next.length > cap) return false;
      string block = inv_word(step.root);
      w.insert(step.pos, block + block + block + block + block);
      w = free_reduce(w);
      step = std::move(next);
    }
    if (w != end) std::abort();
    start = m(start);
    end = m(end);
    return true;
  }
};

struct LinearJoins {
  using Index = unordered_map<string, int>;
  // Only index extra, nonliteral endpoints. They do not consume beam slots
  // or prune literal words, which may have quite different subsequent moves.
  Index extra[2];
  vector<LinearMirror> mirrors;
  optional<LinearTrace> proof[2];

  LinearJoins(const string &left, const string &right, bool forward) {
    auto add = [&](const LetterMap &m) {
      for (int i = 0; i < 4; ++i) if (m[m[i]] != i) return;
      auto check = [&](LinearMirror candidate) {
        if (candidate(left) == right && candidate(right) == left)
          mirrors.push_back(std::move(candidate));
      };
      check({m, true, {}, {}});
      if (!forward) return;
      vector<string> anchors{""};
      for (int i = 0; i < 4; ++i) if (m[i] == inv_let(i)) anchors.emplace_back(1, char(i));
      for (const string &p : anchors) for (const string &q : anchors)
        check({m, false, p, q});
    };
    add({0, 1, 2, 3});
    for (const auto &entry : get_wb2_auts()) add(entry.second);
  }

  bool offer(const string &w, int id, int side, int remaining, int cap,
             const Index &own, const Index &opposite, const vector<HistoryNode> &history) {
    // A forward anchor can send a balanced endpoint to an unbalanced
    // literal (or conversely). Even one leaf can supply both paths.
    struct Endpoint { int leaf; bool balance; };
    auto match = [&](const string &key, bool normalized) {
      const Endpoint current{id, normalized};
      const auto find = [&](int which, const string &needle, bool allow_extra) -> optional<Endpoint> {
        const Index &literal = which == side ? own : opposite;
        auto it = literal.find(needle);
        if (it != literal.end()) return Endpoint{it->second, false};
        if (allow_extra) {
          auto alt = extra[which].find(needle);
          if (alt != extra[which].end()) return Endpoint{alt->second, true};
        }
        return nullopt;
      };
      if (auto other = find(1 - side, key, normalized)) {
        proof[side].emplace(history, id, normalized);
        proof[1 - side].emplace(history, other->leaf, other->balance);
        return true;
      }
      for (const auto &m : mirrors) {
        // An older path may already have paid for balancing, even when
        // the new leaf has no remaining turns and must stay literal.
        auto other = find(side, m(key), normalized || !m.left.empty() || !m.right.empty());
        if (!other) continue;
        // Either path can be transported. Only one may fit the cap.
        auto attempt = [&](Endpoint from, Endpoint keep) {
          proof[1 - side].emplace(history, from.leaf, from.balance);
          if (!proof[1 - side]->transform(m, cap)) return false;
          proof[side].emplace(history, keep.leaf, keep.balance);
          return true;
        };
        if (attempt(*other, current)) return true;
        if ((other->leaf != id || other->balance != normalized) &&
            attempt(current, *other)) return true;
      }
      return false;
    };
    if (match(w, false)) return true;
    if (int(w.size()) > cap) return false;
    auto b = balance_linear(w);
    if (b.turns > remaining) return false;
    if (b.turns) extra[side].try_emplace(b.word, id);
    return match(b.word, true);
  }

  // Return the deeper path length and the common endpoint length for telemetry.
  pair<int, int> emit(ostream &out, const vector<HistoryNode> &history) const {
    int depth = 0;
    string meet;
    out << "MODE: BIDIR_EQ\n";
    for (int side : {0, 1}) {
      const auto &[start, endpoint, path] = *proof[side];
      if (start != history[side].word || (side && meet != endpoint)) std::abort();
      meet = endpoint;
      out << (side ? "[PATH RHS]\n" : "[PATH LHS]\n")
          << "Start (len " << start.size() << "): " << decode_str(start) << "\n";
      int step = 0;
      for (const auto &turn : path) {
        out << "  LinearTurn " << ++step << ": pos=" << turn.pos << ", insert ("
            << decode_str(turn.root) << ")^-5 -> len " << turn.length << "\n";
      }
      depth = max(depth, step);
    }
    return {depth, int(meet.size())};
  }
};


static vector<RootBrick> build_root_bricks(const hww34::Collector &hww,
                                           const central33::CentralCollector &c33,
                                           int max_trie_p, bool light_only,
                                           const string &brick_profile = "stock") {
  vector<RootBrick> bricks;
  set<string> seen_brick_roots;
  DeltaCache static_deltas;
  auto add_root_family = [&](const string &prim, int min_m) {
    set<string> rots;
    string th = theta_word(prim);
    for (const string &u : {prim, inv_word(prim), th, inv_word(th)}) {
      int p = int(u.size());
      string uu = u + u;
      for (int j = 0; j < p; ++j) rots.insert(uu.substr(j, p));
    }
    for (const string &s : rots) {
      if (!seen_brick_roots.insert(s).second) continue;
      string s_inv = inv_word(s);
      string s5_inv;
      s5_inv.reserve(5 * s.size());
      for (int k = 0; k < 5; ++k) s5_inv += s_inv;
      central33::ZVec zd = fifth_delta(static_deltas, hww, c33, s, s5_inv, true);
      bricks.push_back(RootBrick{s, s5_inv, int(s.size()), min_m, zd});
    }
  };
  int eff_trie_p = light_only ? min(max_trie_p, 5) : max_trie_p;
  for (const string &pr : enumerate_primitive_cyc_roots(eff_trie_p)) {
    int p = int(pr.size());
    int min_m = (p <= 2) ? 1 : (p <= 5 ? 2 : 3);
    add_root_family(pr, min_m);
  }
  if (!light_only) {
    for (const string &ha : {string("AABAAbaaBaabb"), string("AABAAbbaaBaab"),
                             string("AABabab"), string("AAbABAbAbb"),
                             string("AABaBab"), string("AABAbABABB"),
                             string("AABAbaBaaB"), string("ABaBBaBBBab")}) {
      string enc = encode_str(ha);
      add_root_family(enc, max(4, int(enc.size()) - 3));
    }
    if (brick_profile == "compact33") {
      // codex-8e3d's 6 rank-completing heavy families (theta-closed -> compact rank-33 static move set)
      for (const string &ha : {string("AABabb"), string("ABABab"), string("AABBab"),
                               string("AAbbab"), string("ABAbaBB"), string("AABabAB")}) {
        string enc = encode_str(ha);
        add_root_family(enc, max(3, int(enc.size()) - 3));
      }
    }
  }
  return bricks;
}

// Base-5 packing and sound admissible BFS lower-bound table for the 10-coord heavy tail z[23..32] in F_5^10.
static inline uint32_t pack_heavy_tail(const central33::ZVec &z) {
  uint32_t code = 0;
  for (int q = 32; q >= 23; --q) code = code * 5U + uint32_t(z[q] % 5);
  return code;
}
static inline uint32_t add_heavy_tail(uint32_t a, uint32_t b) {
  uint32_t out = 0, mult = 1;
  for (int i = 0; i < 10; ++i) {
    uint32_t da = a % 5U, db = b % 5U;
    a /= 5U; b /= 5U;
    uint32_t s = da + db;
    if (s >= 5U) s -= 5U;
    out += s * mult;
    mult *= 5U;
  }
  return out;
}
static inline uint32_t sub_heavy_tail(uint32_t a, uint32_t b) {
  uint32_t out = 0, mult = 1;
  for (int i = 0; i < 10; ++i) {
    uint32_t da = a % 5U, db = b % 5U;
    a /= 5U; b /= 5U;
    uint32_t d = (da >= db) ? (da - db) : (da + 5U - db);
    out += d * mult;
    mult *= 5U;
  }
  return out;
}

// T exchanges L and R. In coordinates relative to R, the reflected
// endpoint has tail t(L R^-1) + T_*(t(w R^-1)). The first 23 basis
// fifth powers have roots of length at most five, so their images
// contribute no heavy tail. Check this when building the ten columns.
struct TailReflection {
  uint32_t offset;
  array<uint32_t, 10> columns{};

  TailReflection(const LinearMirror &m, uint32_t t0, const hww34::Collector &hww,
                 const central33::CentralCollector &c33) : offset(t0) {
    for (int q = 0; q < 33; ++q) {
      // Anchors cancel in differences up to conjugation, which fixes the central kernel.
      string r = m.image(encode_str(central33::basis_roots_ascii()[q]));
      uint32_t t = pack_heavy_tail(c33.coords_encoded(hww, r + r + r + r + r));
      if (q >= 23) columns[q - 23] = t;
      else if (t != 0) std::abort();
    }
  }

  uint32_t operator()(uint32_t t) const {
    uint32_t out = offset;
    for (uint32_t col : columns) {
      for (uint32_t n = t % 5; n; --n) out = add_heavy_tail(out, col);
      t /= 5;
    }
    return out;
  }
};

struct HeavyTailReachTable {
  static constexpr uint32_t kNumTails = 9765625U; // 5^10
  vector<uint8_t> dist;
  int complete_radius = 0;

  void build(const vector<central33::ZVec> &moves, int max_depth = 3, size_t max_states = 250000) {
    dist.assign(kNumTails, uint8_t(0xFF));
    complete_radius = 0;
    vector<uint32_t> deltas;
    {
      unordered_set<uint32_t> uniq;
      for (const auto &move : moves) {
        uint32_t t = pack_heavy_tail(move);
        if (t != 0U && uniq.insert(t).second) deltas.push_back(t);
      }
    }
    dist[0U] = 0;
    size_t visited_cnt = 1;
    if (deltas.empty()) {
      complete_radius = 1000000;
      return;
    }
    vector<uint32_t> frontier = {0U};
    for (int d = 1; d <= max_depth && !frontier.empty(); ++d) {
      vector<uint32_t> nxt;
      bool overflow = false;
      for (uint32_t cur : frontier) {
        for (uint32_t del : deltas) {
          uint32_t nb = add_heavy_tail(cur, del);
          if (dist[nb] == 0xFF) {
            if (visited_cnt >= max_states) {
              overflow = true;
              break;
            }
            dist[nb] = uint8_t(d);
            ++visited_cnt;
            nxt.push_back(nb);
          }
        }
        if (overflow) break;
      }
      if (overflow) break;
      complete_radius = d;
      frontier = std::move(nxt);
    }
  }

  inline int lb_dist(uint32_t diff_code) const {
    uint8_t v = dist[diff_code];
    if (v != 0xFF && int(v) <= complete_radius) return int(v);
    return complete_radius + 1;
  }

  inline bool can_bridge_in(uint32_t t_next, const vector<uint32_t> &opp_tails, int rem_steps) const {
    if (rem_steps > complete_radius || opp_tails.size() > 4096) return true;
    for (uint32_t to : opp_tails) {
      if (lb_dist(sub_heavy_tail(t_next, to)) <= rem_steps) return true;
    }
    return false;
  }
};

#ifndef BBEAM_LIBRARY_ONLY
#include "checkpoint.hpp"
int main(int argc, char **argv) try {
  int nilp_c = 4;
  int max_trie_p = 5;
  int beam_width = 16384;
  int max_steps = 80;
  int max_len = 110;
  int n_threads = int(std::max(1U, std::thread::hardware_concurrency()));
  string mode = "collapse";
  string word_a = "";
  string word_b = "";
  string lhs_word = "";
  string rhs_word = "";
  bool has_word_a = false;
  bool has_word_b = false;
  bool has_lhs = false;
  bool has_rhs = false;
  string telemetry_path = "";
  string checkpoint;
  bool resume = false;
  int pause_after = 0;
  string job_name = "bbeam";
  double alpha = 0.65;
  double beta_per = 0.35;
  double gamma_syl = 0.25;
  double zeta_cent = 0.60;
  double eta_rep = 0.18;
  bool light_only = false;
  bool no_mirror = false;
  bool forward_mirror = false;
  bool pair_guide = false;
  bool fold_conj = false;
  string meet_digits;
  light_meet::Guide guide;
  bool tail_prune = false;
  bool excursion = false;
  bool balanced_excursion = false;
  optional<string> req_mirror_aut;
  string brick_profile = "stock";

  const string J2_ascii = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
  const string Y1_ascii = "AABAAbaaBaabb";

  set<string> seen_flags;
  for (int i = 1; i < argc; ++i) {
    string arg = argv[i];
    if (!seen_flags.insert(arg).second) {
      cerr << "ERROR: duplicate CLI option " << arg << " is not allowed\n";
      return 2;
    }
    if (arg == "--version") {
      printf("bbeam-v12\n");
      return 0;
    } else if (arg == "--class" && i + 1 < argc) nilp_c = solver_cli::positive_int(arg, argv[++i]);
    else if (arg == "--beam" && i + 1 < argc) beam_width = solver_cli::positive_int(arg, argv[++i]);
    else if (arg == "--steps" && i + 1 < argc) max_steps = solver_cli::positive_int(arg, argv[++i]);
    else if (arg == "--maxlen" && i + 1 < argc) max_len = solver_cli::positive_int(arg, argv[++i]);
    else if (arg == "--threads" && i + 1 < argc) n_threads = solver_cli::positive_int(arg, argv[++i]);
    else if (arg == "--mode" && i + 1 < argc) mode = argv[++i];
    else if (arg == "--word" && i + 1 < argc) { word_a = argv[++i]; has_word_a = true; }
    else if (arg == "--word-b" && i + 1 < argc) { word_b = argv[++i]; has_word_b = true; }
    else if (arg == "--lhs" && i + 1 < argc) { lhs_word = argv[++i]; has_lhs = true; }
    else if (arg == "--rhs" && i + 1 < argc) { rhs_word = argv[++i]; has_rhs = true; }
    else if (arg == "--alpha" && i + 1 < argc) alpha = solver_cli::weight(arg, argv[++i]);
    else if (arg == "--beta" && i + 1 < argc) beta_per = solver_cli::weight(arg, argv[++i]);
    else if (arg == "--telemetry" && i + 1 < argc) telemetry_path = argv[++i];
    else if ((arg == "--checkpoint" || arg == "--resume") && i + 1 < argc) {
      if (!checkpoint.empty() || !argv[i+1][0]) solver_cli::bad_value(arg);
      resume = arg == "--resume";
      checkpoint = argv[++i];
    } else if (arg == "--pause-after" && i + 1 < argc)
      pause_after = solver_cli::positive_int(arg, argv[++i]);
    else if (arg == "--name" && i + 1 < argc) job_name = argv[++i];
    else if (arg == "--light-only") light_only = true;
    else if (arg == "--excursion") excursion = true;
    else if (arg == "--balanced-excursion") balanced_excursion = true;
    else if (arg == "--no-mirror") no_mirror = true;
    else if (arg == "--forward-mirror") forward_mirror = true;
    else if (arg == "--pair-guide") pair_guide = true;
    else if (arg == "--fold-conj") fold_conj = true;
    else if (arg == "--light-meet" && i + 1 < argc) {
      meet_digits = argv[++i];
      if ((meet_digits.size() != 10 && meet_digits.size() != 23) ||
          meet_digits.find_first_not_of("01234") != string::npos)
        solver_cli::bad_value(arg);
    }
    else if (arg == "--tail-prune") tail_prune = true;
    else if (arg == "--brick-profile" && i + 1 < argc) brick_profile = argv[++i];
    else if (arg == "--mirror-aut" && i + 1 < argc) req_mirror_aut = argv[++i];
    else if (arg == "--max-trie-p" && i + 1 < argc) {
      const string p = argv[++i];
      if (p.size() != 1 || p[0] < '3' || p[0] > '6') {
        cerr << "ERROR: --max-trie-p must be an integer from 3 to 6\n";
        return 2;
      }
      max_trie_p = p[0] - '0';
    } else if (arg == "--zeta" && i + 1 < argc) zeta_cent = solver_cli::weight(arg, argv[++i]);
    else {
      cerr << "ERROR: unknown or incomplete CLI argument: " << arg << "\n";
      return 2;
    }
  }

  if (brick_profile != "stock" && brick_profile != "compact33") {
    cerr << "ERROR: --brick-profile must be 'stock' or 'compact33', got: " << brick_profile << "\n";
    return 2;
  }
  if (brick_profile == "compact33" && (light_only || max_trie_p != 5)) {
    cerr << "ERROR: --brick-profile compact33 requires default --max-trie-p 5 and cannot combine with --light-only\n";
    return 2;
  }
  if (tail_prune && mode != "bidir-eq") {
    cerr << "ERROR: --tail-prune is only valid in --mode bidir-eq\n";
    return 2;
  }
  if (fold_conj && mode != "bidir-conj") {
    cerr << "ERROR: --fold-conj needs --mode bidir-conj\n";
    return 2;
  }
  if (!meet_digits.empty() && (mode != "bidir-conj" || !light_only || max_trie_p != 5)) {
    cerr << "ERROR: --light-meet requires bidir-conj, --light-only and --max-trie-p 5\n";
    return 2;
  }
  if (forward_mirror && (mode != "bidir-eq" || no_mirror)) {
    cerr << "ERROR: --forward-mirror requires --mode bidir-eq without --no-mirror\n";
    return 2;
  }

  if ((nilp_c != 3 && nilp_c != 4) || beam_width < 1 || max_steps < 1 || max_len < 1 ||
      (mode != "collapse" && mode != "bidir-conj" && mode != "bidir-eq") ||
      !std::isfinite(alpha) || !std::isfinite(beta_per) || !std::isfinite(zeta_cent) ||
      !std::isfinite(gamma_syl) || !std::isfinite(eta_rep) ||
      alpha < 0.0 || beta_per < 0.0 || zeta_cent < 0.0 || gamma_syl < 0.0 || eta_rep < 0.0) {
    cerr << "ERROR: invalid CLI numeric/mode arguments (weights must be finite and >= 0)\n";
    return 2;
  }
  if (excursion && balanced_excursion) solver_cli::bad_value("--balanced-excursion");
  excursion = excursion || balanced_excursion;
  if (excursion && (mode != "collapse" || max_steps < 2)) {
    cerr << "ERROR: --excursion or --balanced-excursion requires collapse mode and at least two steps\n";
    return 2;
  }
  if (req_mirror_aut && (mode != "collapse" || no_mirror)) {
    cerr << "ERROR: --mirror-aut is only allowed in collapse mode without --no-mirror\n";
    return 2;
  }
  if ((mode == "bidir-eq" && (!has_lhs || !has_rhs || has_word_a || has_word_b)) ||
      (mode != "bidir-eq" && (has_lhs || has_rhs || pair_guide)) || (mode == "collapse" && has_word_b)) {
    cerr << "ERROR: endpoint flags incompatible with --mode " << mode << "\n";
    return 2;
  }
  CyclicScoreWeights cyc_weights{alpha, beta_per, gamma_syl, zeta_cent, eta_rep};
  cyc_weights.balance = balanced_excursion;
  cyc_weights.clip_bloat = !excursion;

  if (pause_after && (checkpoint.empty() || pause_after >= max_steps))
    solver_cli::bad_value("--pause-after");
  // Keep the search identity independent of the run name, output location,
  // CLI order and deliberate pause points. Distinguish default and empty words.
  ostringstream settings;
  settings << "bbeam-v12/layers-1 " << mode << (forward_mirror ? "+forward-mirror-1" : "")
           << ' ' << nilp_c << ' ' << max_trie_p << ' '
           << beam_width << ' ' << max_steps << ' ' << max_len << ' ' << n_threads << ' '
           << hexfloat << alpha << ' ' << beta_per << ' ' << zeta_cent << ' ' << brick_profile
           << ' ' << light_only << no_mirror << pair_guide << fold_conj << tail_prune << excursion
           << has_word_a << has_word_b << bool(req_mirror_aut) << ' ' << quoted(word_a)
           << ' ' << quoted(word_b) << ' ' << quoted(lhs_word) << ' ' << quoted(rhs_word)
           << ' ' << quoted(req_mirror_aut.value_or(""));
  if (!meet_digits.empty()) settings << " light-meet " << quoted(meet_digits);
  if (balanced_excursion) settings << " balanced-diverse-v1";
  // Charge the same initialization work to both stock and guided runs.
  auto t_boot = chrono::steady_clock::now();
  // Check the guide before reserving a fresh journal path. Conjugation
  // preserves triviality in R, and the default right word is a fifth.
  hww34::Collector hww;
  hww.init(min(n_threads, 8));
  if (!meet_digits.empty()) {
    if (has_word_a && has_word_b) check_same_single_alphabet(word_a, word_b);
    if (!hww.is_trivial_encoded(encode_str(has_word_a ? word_a : J2_ascii)) ||
        (has_word_b && !hww.is_trivial_encoded(encode_str(word_b)))) {
      cerr << "ERROR: --light-meet requires two words trivial in R(2,5)\n";
      return 2;
    }
  }

  beam_io::Journal journal(checkpoint, resume, settings.str(), telemetry_path,
                           mode == "bidir-eq", max_steps, pause_after);
  auto elapsed_search = [&] {
    return journal.previous_seconds + chrono::duration<double>(chrono::steady_clock::now() - t_boot).count();
  };
  BurnsideQuotientDFA dfa;
  dfa.build(nilp_c);

  central33::CentralCollector c33;
  c33.init(hww);

  // Build RootBricks and 4-way Trie (automatically closed under <rot, inv, theta> without duplicate bricks!)
  vector<RootBrick> bricks = build_root_bricks(hww, c33, max_trie_p, light_only, brick_profile);

  vector<BrickTrieNode> trie(1);
  for (int bid = 0; bid < int(bricks.size()); ++bid) {
    const auto &rb = bricks[bid];
    int cur = 0;
    for (int d = 0; d < rb.min_match; ++d) {
      int c = uint8_t(rb.s[d % rb.p]);
      if (trie[cur].nxt[c] < 0) {
        trie[cur].nxt[c] = int(trie.size());
        trie.emplace_back();
      }
      cur = trie[cur].nxt[c];
    }
    trie[cur].brick_ids.push_back(bid);
  }

  int beam_peak = 0;
  int front_distance[2] = {-1, -1};
  size_t profile_size = 0, distinct = 0, at_seed = 0;
  int shortest = 0, longest = 0;
  auto log_telemetry = [&](int step, const string &status, int start_len, int min_len, int cur_len,
                           int min_fox, size_t visited_sz, double dt_s, int meet_len = -1) {
    if (telemetry_path.empty()) return;
    ofstream tf(telemetry_path, ios::app);
    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t_boot).count();
    const char *metric_kind = (mode == "bidir-eq") ? "pair_gap" : "word_len";
    tf << "{\"job\":" << solver_cli::json_string(job_name) << ",\"mode\":\"" << mode << "\",\"metric\":\"" << metric_kind
       << "\",\"step\":" << step << ",\"max_steps\":" << max_steps << ",\"beam\":" << beam_width
       << ",\"threads\":" << n_threads << ",\"status\":\"" << status << "\",\"start_len\":" << start_len
       << ",\"min_len\":" << min_len << ",\"cur_len\":" << cur_len << ",\"max_len\":" << max_len
       << ",\"min_fox\":" << min_fox << ",\"visited\":" << visited_sz << ",\"step_s\":" << dt_s
       << ",\"elapsed_s\":" << elapsed;
    if (mode == "collapse") {
      tf << ",\"beam_peak\":" << beam_peak;
      if (excursion) {
        tf << ",\"goal_len\":" << max(0, cyc_weights.goal)
           << ",\"goal_metric\":\"" << (balanced_excursion ? "balanced-diverse-v1" : "letters") << "\"";
        if (profile_size && status != "SOLVED")
          tf << ",\"frontier_size\":" << profile_size << ",\"c5_classes\":" << distinct
             << ",\"c5_seed\":" << at_seed << ",\"balanced_min\":" << shortest
             << ",\"balanced_max\":" << longest;
      }
    }
    if (fold_conj) tf << ",\"fold_conj\":true";
    if (!meet_digits.empty()) {
      tf << ",\"light_meet\":\"" << meet_digits << "\"";
      if (front_distance[0] >= 0) tf << ",\"meet_front_a\":" << front_distance[0];
      if (front_distance[1] >= 0) tf << ",\"meet_front_b\":" << front_distance[1];
    }
    if (forward_mirror) tf << ",\"forward_mirror\":true";
    if (journal.enabled()) {
      tf << ",\"resume_step\":" << journal.resumed << ",\"resume_visited\":" << journal.resumed_visits
         << ",\"search_elapsed_s\":" << journal.previous_seconds + elapsed;
    }
    if (meet_len >= 0) tf << ",\"meet_len\":" << meet_len;
    tf << "}\n" << flush;
    if (!tf) {
      cerr << "failed to write telemetry: " << telemetry_path << "\n";
      exit(2);
    }
  };

  // ============================================================================
  // MODE: BIDIR_EQ (Linear Meet-in-the-Middle for U == V mod F_2^5)
  // ============================================================================
  if (mode == "bidir-eq") {
    check_same_single_alphabet(lhs_word, rhs_word);
    string start_L = free_reduce(encode_str(lhs_word));
    string start_R = free_reduce(encode_str(rhs_word));
    string diff_LR = free_reduce(start_L + inv_word(start_R));
    if (!hww.is_trivial_encoded(diff_LR)) {
      cerr << "ERROR: lhs * rhs^-1 is NOT trivial in R(2,5)!\n";
      return 2;
    }
    vector<central33::ZVec> brick_deltas;
    brick_deltas.reserve(bricks.size());
    for (const auto &rb : bricks) brick_deltas.push_back(rb.z_delta);
    LinearJoins joins(start_L, start_R, forward_mirror);
    if (no_mirror) joins.mirrors.clear();
    // Signed permutations and reversals preserve the light families. A reflected
    // special root need not itself occur in the static trie.
    DeltaCache reflected_deltas;
    const int eff_trie_p = light_only ? min(max_trie_p, 5) : max_trie_p;
    for (const auto &m : joins.mirrors) {
      for (const auto &rb : bricks) {
        if (rb.p <= eff_trie_p) continue;
        brick_deltas.push_back(fifth_delta(reflected_deltas, hww, c33,
                                           m.image(rb.s), m.image(rb.s5_inv)));
      }
    }
    const central33::ZVec z_diff_0 = c33.coords_encoded(hww, diff_LR);
    if (!in_central33_brick_span(brick_deltas, z_diff_0)) {
      cerr << "ERROR: Central33 span obstruction: lhs * rhs^-1 lies outside F_5^33 span of available root bricks "
              "(use --brick-profile compact33 or --max-trie-p 6)!\n";
      return 2;
    }

    HeavyTailReachTable tail_tbl;
    vector<TailReflection> reflections;
    if (tail_prune) {
      tail_tbl.build(brick_deltas, 3, 250000);
      for (const auto &m : joins.mirrors)
        reflections.emplace_back(m, pack_heavy_tail(z_diff_0), hww, c33);
    }

    vector<HistoryNode> history;
    unordered_map<string, int> reached_L, reached_R;
    unordered_set<uint32_t> tails_L, tails_R;
    IncrementalFoxWorkspace ws0(dfa.num_states);
    vector<uint32_t> tmp_pref;

    const int start_fox = ws0.seed_parent(dfa, diff_LR, tmp_pref);
    const central33::ZVec z_zero{};
    history.push_back({-1, 0, "", start_L, start_fox, c5_syllable_count(start_L, false), z_diff_0, 0, 0, 0});
    reached_L[start_L] = 0;
    tails_L.insert(pack_heavy_tail(z_diff_0));

    history.push_back({-1, 0, "", start_R, start_fox, c5_syllable_count(start_R, false), z_zero, 1, 0, 0});
    reached_R[start_R] = 1;
    tails_R.insert(0U);

    const int start_gap = int(diff_LR.size());
    const bool sym_start_ends = (int(free_reduce(inv_word(start_L) + start_R).size()) == start_gap);
    auto finish = [&](double dt) {
      auto [depth, meet_len] = joins.emit(cout, history);
      log_telemetry(depth, "SOLVED", start_gap, 0, 0, 0, reached_L.size() + reached_R.size(), dt, meet_len);
      return 0;
    };
    if (joins.offer(start_L, 0, 0, max_steps, max_len, reached_L, reached_R, history) ||
        joins.offer(start_R, 1, 1, max_steps, max_len, reached_R, reached_L, history)) return finish(0.0);

    vector<int> beam_L = {0}, beam_R = {1};
    int min_gap = start_gap;
    int last_cur_gap = start_gap;
    int min_fox_eq = start_fox;
    int steps_done = 0;
    int rep_L = 0, rep_R = 1;

    beam_io::Progress stats{min_gap, last_cur_gap, min_fox_eq, 0, 0};
    journal.restore(history, beam_L, beam_R, stats, [&](int first, int step) {
      // Rebuild extra balanced endpoints in their original admission order.
      // A word's balancing budget depends on its original layer.
      for (int i = first; i < int(history.size()); ++i) {
        const auto &h = history[i];
        auto &own = h.side ? reached_R : reached_L;
        auto &opp = h.side ? reached_L : reached_R;
        (h.side ? tails_R : tails_L).insert(pack_heavy_tail(h.z_cent));
        beam_io::require(own.emplace(h.word, i).second, "duplicate endpoint");
        beam_io::require(!joins.offer(h.word, i, h.side, max_steps - step, max_len, own, opp, history),
                         "unexpected solved layer");
      }
      if (!beam_L.empty()) rep_L = beam_L.front();
      if (!beam_R.empty()) rep_R = beam_R.front();
    });
    min_gap = stats.minimum;
    last_cur_gap = stats.current;
    min_fox_eq = stats.fox;
    steps_done = journal.resumed;
    for (int step = steps_done + 1; step <= max_steps && (!beam_L.empty() || !beam_R.empty()); ++step) {
      auto ts = chrono::steady_clock::now();
      steps_done = step;
      bool met = false;

      for (int side = 0; side < 2 && !met; ++side) {
        vector<int> &cur_beam = (side == 0) ? beam_L : beam_R;
        auto &own_map = (side == 0) ? reached_L : reached_R;
        auto &opp_map = (side == 0) ? reached_R : reached_L;
        auto &own_tails = (side == 0) ? tails_L : tails_R;
        const auto &opp_tails_set = (side == 0) ? tails_R : tails_L;
        if (cur_beam.empty()) continue;

        const central33::ZVec opp_z_ref = history[(side == 0) ? rep_R : rep_L].z_cent;
        // A reflected mate may come from this same layer on either side.
        // Its parent has already been reached, and it has one more turn
        // than this candidate. Balancing changes only the light digits.
        const int64_t rem_steps = 2LL * (max_steps - step) + (side == 0 || !reflections.empty());
        vector<uint32_t> opp_tails_vec;
        const bool prune_active = tail_prune && rem_steps <= tail_tbl.complete_radius &&
            opp_tails_set.size() + reflections.size() * own_tails.size() <= 4096;
        if (prune_active) {
          opp_tails_vec.assign(opp_tails_set.begin(), opp_tails_set.end());
          for (const auto &reflect : reflections)
            for (auto t : own_tails) opp_tails_vec.push_back(reflect(t));
        }

        struct LinCand {
          double score;
          int fox_n;
          int syl_n;
          int fgap;
          int parent_idx;
          int pos;
          central33::ZVec z_next;
          string s_root;
          string next_w;
          bool operator<(const LinCand &o) const {
            if (score != o.score) return score < o.score;
            return next_w < o.next_w;
          }
        };

        // Build read-only opposite-frontier radix trees BEFORE worker threads so
        // `--pair-guide` steers per-thread bounded heap retention (`local_cap`).
        // `history` is not mutated until after `pool` joins.
        const auto &opposite_beam = (side == 0) ? beam_R : beam_L;
        const string &opp_seed = (side == 0) ? start_R : start_L;
        optional<FrontierDistance> pre_dist, suf_dist;
        if (pair_guide) {
          pre_dist.emplace(false, opp_seed);
          suf_dist.emplace(true, opp_seed);
          for (int id : opposite_beam) {
            pre_dist->insert(history[id].word);
            suf_dist->insert(history[id].word);
          }
        }

        int half_beam = max(1, beam_width / 2);
        const size_t local_cap = size_t(half_beam * 2 / max(1, n_threads)) + 512;
        vector<vector<LinCand>> th_heap(n_threads), th_prio(n_threads);
        atomic<int> next_bi{0};

        vector<thread> pool;
        for (int tid = 0; tid < n_threads; ++tid) {
          pool.emplace_back([&, tid]() {
            auto &loc = th_heap[tid];
            auto &prio = th_prio[tid];
            FlatSeenFilter seen;
            IncrementalFoxWorkspace fws(dfa.num_states);
            vector<uint32_t> pref;

            auto push_c = [&](LinCand &&c) {
              if (opp_map.count(c.next_w) ||
                  (pair_guide && c.fgap < min_gap && prio.size() < local_cap)) {
                prio.push_back(std::move(c));
                return;
              }
              if (loc.size() < local_cap) {
                loc.push_back(std::move(c));
                if (loc.size() == local_cap) make_heap(loc.begin(), loc.end());
              } else if (c < loc.front()) {
                pop_heap(loc.begin(), loc.end());
                loc.back() = std::move(c);
                push_heap(loc.begin(), loc.end());
              }
            };

            while (true) {
              int bi = next_bi.fetch_add(1, memory_order_relaxed);
              if (bi >= int(cur_beam.size())) break;
              int h_idx = cur_beam[bi];
              const string &w = history[h_idx].word;
              const central33::ZVec &parent_z = history[h_idx].z_cent;
              const int n = int(w.size());
              const string &opp_ref = (side == 0) ? start_R : start_L;
              fws.seed_parent(dfa, w, pref, &opp_ref);

              for (int pos = 0; pos <= n; ++pos) {
                uint32_t hi = pref[pos];
                // Walk Trie along suffix w[pos..]
                int node = 0;
                for (int d = 0; pos + d < n; ++d) {
                  int c = uint8_t(w[pos + d]);
                  node = trie[node].nxt[c];
                  if (node < 0) break;
                  for (int bid : trie[node].brick_ids) {
                    const RootBrick &rb = bricks[bid];
                    // Skip left-extendible interior match
                    if (pos > 0 && w[pos - 1] == rb.s[rb.p - 1]) continue;
                    int k = d + 1;
                    while (pos + k < n && k < 5 * rb.p && w[pos + k] == rb.s[k % rb.p]) ++k;
                    int est = n + 5 * rb.p - 2 * k;
                    if (k < 5 * rb.p && est > max_len) continue;
                    central33::ZVec zn = c33.step_z(parent_z, rb.z_delta, false);
                    if (prune_active && !tail_tbl.can_bridge_in(pack_heavy_tail(zn), opp_tails_vec, rem_steps)) {
                      continue;
                    }
                    string nw;
                    nw.reserve(est);
                    nw.append(w, 0, pos).append(rb.s5_inv, 0, 5 * rb.p - k).append(w, pos + k);
                    // The preceding letter cannot cancel a remaining brick (left-extension
                    // check above). Only deleting a full brick can expose a new free seam.
                    if (k == 5 * rb.p) nw = free_reduce(nw);
                    if (int(nw.size()) > max_len || !seen.insert(wyhash_str(nw)) || own_map.count(nw)) continue;
                    int fn = fws.eval_delta(dfa, hi, rb.s5_inv);
                    int syl = c5_syllable_count(nw, false);
                    int pbon = min(26, repeat_scores<false>(nw).periodic);
                    central33::ZVec z_gap{};
                    for (int q = 0; q < 33; ++q) {
                      int dq = int(zn[q]) - int(opp_z_ref[q]);
                      if (dq < 0) dq += 5;
                      z_gap[q] = uint8_t(dq);
                    }
                    int zcost = central33::CentralCollector::lee_cost(z_gap, 3);
                    int fgap = int(nw.size());
                    double len_term = alpha * double(nw.size());
                    if (pair_guide) {
                      fgap = int(min(pre_dist->distance(nw), suf_dist->distance(nw)));
                      len_term = 0.55 * double(fgap) + 0.20 * double(nw.size());
                    }
                    double sc = double(fn) + len_term + gamma_syl * double(syl) +
                                zeta_cent * double(zcost) - beta_per * double(pbon);
                    push_c(LinCand{sc, fn, syl, fgap, h_idx, pos, zn, rb.s, std::move(nw)});
                  }
                }
              }
            }
          });
        }
        for (auto &th : pool) th.join();

        vector<LinCand> merged;
        for (int tid = 0; tid < n_threads; ++tid) {
          for (auto &c : th_prio[tid]) merged.push_back(std::move(c));
          for (auto &c : th_heap[tid]) merged.push_back(std::move(c));
        }
        sort(merged.begin(), merged.end());

        vector<int> nxt_beam;
        nxt_beam.reserve(half_beam);
        for (auto &c : merged) {
          if (own_map.count(c.next_w)) continue;
          int nid = int(history.size());
          history.push_back({c.parent_idx, c.pos, c.s_root, c.next_w, c.fox_n, c.syl_n, c.z_next, uint8_t(side), 0, 0});
          own_map[c.next_w] = nid;
          own_tails.insert(pack_heavy_tail(c.z_next));
          if (joins.offer(c.next_w, nid, side, max_steps - step, max_len, own_map, opp_map, history)) {
            met = true;
            break;
          }
          if (int(nxt_beam.size()) < half_beam) nxt_beam.push_back(nid);
        }
        // Keep the score leaders and reserve a quarter of the beam for
        // actual word overlap with the opposite frontier. This can still
        // distinguish order when the initial Fox difference vanishes.
        // No history growth while the two trees hold views into it.
        if (pair_guide && !met && half_beam >= 2 && int(nxt_beam.size()) == half_beam) {
          const auto &opposite = side == 0 ? beam_R : beam_L;
          const auto &seed = side == 0 ? start_R : start_L;
          FrontierDistance prefix(false, seed), suffix(true, seed);
          for (int id : opposite) {
            prefix.insert(history[id].word);
            suffix.insert(history[id].word);
          }
          const int quota = max(1, half_beam / 4);
          nxt_beam.resize(half_beam - quota);
          vector<pair<size_t, int>> ranked;
          // All newly admitted records were appended in score order.
          for (int id = nxt_beam.back() + 1; id < int(history.size()); ++id) {
            const auto &w = history[id].word;
            ranked.emplace_back(min(prefix.distance(w), suffix.distance(w)), id);
          }
          assert(ranked.size() >= size_t(quota));
          partial_sort(ranked.begin(), ranked.begin() + quota, ranked.end());
          for (int i = 0; i < quota; ++i) nxt_beam.push_back(ranked[i].second);
        }
        cur_beam = std::move(nxt_beam);
      }

      double dt = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
      if (met) return finish(dt);
      // Track the best surviving word on EACH side against the opposite side's retained representative (its last
      // non-empty best, initially its seed), so metrics still move when one side's beam dies out.
      if (!beam_L.empty()) rep_L = beam_L[0];
      if (!beam_R.empty()) rep_R = beam_R[0];
      const string diff = free_reduce(history[rep_L].word + inv_word(history[rep_R].word));
      int cur_gap = int(diff.size());
      if (pair_guide && !beam_L.empty() && !beam_R.empty()) {
        FrontierDistance end_suf(true, history[rep_R].word);
        optional<FrontierDistance> end_pre;
        if (sym_start_ends) end_pre.emplace(false, history[rep_R].word);
        for (int id : beam_R) {
          end_suf.insert(history[id].word);
          if (end_pre) end_pre->insert(history[id].word);
        }
        for (int id : beam_L) {
          size_t g = end_suf.distance(history[id].word);
          if (end_pre) g = min(g, end_pre->distance(history[id].word));
          if (int(g) < cur_gap) cur_gap = int(g);
        }
      }
      if (cur_gap < min_gap) min_gap = cur_gap;
      // Candidate scores use the opposite seed. Measure the actual retained pair here.
      min_fox_eq = min(min_fox_eq, ws0.seed_parent(dfa, diff, tmp_pref));
      last_cur_gap = cur_gap;
      journal.commit(step, history, beam_L, beam_R, {min_gap, cur_gap, min_fox_eq, 0, elapsed_search()});
      log_telemetry(step, step == pause_after ? "PAUSED" : "RUNNING", start_gap, min_gap, cur_gap, min_fox_eq,
                    reached_L.size() + reached_R.size(), dt);
      if (step == pause_after) {
        cerr << "PAUSED after step " << step << "\n";
        return 3;
      }
    }
    log_telemetry(steps_done, "FINISHED_NO_HIT", start_gap, min_gap, last_cur_gap, min_fox_eq,
                  reached_L.size() + reached_R.size(), 0.0);
    cerr << "BIDIR_EQ finished after " << steps_done
         << " step(s) without collision (min_pair_gap=" << min_gap
         << ", visited=" << (reached_L.size() + reached_R.size()) << ")\n";
    return 1;
  }

  // ============================================================================
  // MODES: COLLAPSE & BIDIR_CONJ (Cyclic Fifth-Power Prover)
  // ============================================================================
  if (!has_word_a) word_a = J2_ascii;
  bool bidir_conj = (mode == "bidir-conj");
  if (bidir_conj && has_word_a && has_word_b) {
    check_same_single_alphabet(word_a, word_b);
  }
  string true_start_A = canon_rot(cyc_reduce(encode_str(word_a)));
  string true_start_B;
  if (bidir_conj) {
    if (!has_word_b) {
      string y1 = encode_str(Y1_ascii), y1_5;
      for (int k = 0; k < 5; ++k) y1_5 += y1;
      true_start_B = canon_rot(cyc_reduce(y1_5));
    } else {
      true_start_B = canon_rot(cyc_reduce(encode_str(word_b)));
    }
  }

  // Both source necklaces must be fixed, including in the zero-turn case.
  if (fold_conj && (canon_rot(theta_word(true_start_A)) != true_start_A ||
                    canon_rot(theta_word(true_start_B)) != true_start_B)) {
    cerr << "ERROR: --fold-conj requires two theta-fixed cyclic inputs\n";
    return 2;
  }

  // Validate an explicit collapse mirror even for a zero-turn proof.
  vector<pair<string, LetterMap>> active_mirrors;
  if (!no_mirror && !bidir_conj) {
    const string inv_c = canon_rot(inv_word(true_start_A));
    for (const auto &pr : get_wb2_auts()) {
      if (req_mirror_aut && pr.first != *req_mirror_aut) continue;
      if (canon_rot(apply_wb2_enc(pr.second, true_start_A)) == inv_c) active_mirrors.push_back(pr);
    }
    if (req_mirror_aut && active_mirrors.empty()) {
      cerr << "ERROR: requested --mirror-aut " << *req_mirror_aut
           << " is invalid or does not map target to target^-1 cyclically!\n";
      return 2;
    }
  }

  // Instant 0-turn proof on freely trivial input (including explicit `--word ''` or identical `bidir-conj` endpoints)
  if (!bidir_conj && true_start_A.empty()) {
    log_telemetry(0, "SOLVED", 0, 0, 0, 0, 1, 0.0, 0);
    cout << "MODE: COLLAPSE\nStart (len 0): \n";
    return 0;
  }
  IncrementalFoxWorkspace ws_init(dfa.num_states);
  vector<uint32_t> init_pref;
  if (bidir_conj && true_start_A == true_start_B) {
    const int n = int(true_start_A.size());
    log_telemetry(0, "SOLVED", n, n, n, ws_init.seed_parent(dfa, true_start_A, init_pref), 2, 0.0, n);
    cout << "MODE: BIDIR_CONJ\n[PATH A]\nStart (len " << true_start_A.size() << "): " << decode_str(true_start_A)
         << "\n[PATH B]\nStart (len " << true_start_B.size() << "): " << decode_str(true_start_B) << "\n";
    return 0;
  }

  const bool start_A_in_N = hww.is_trivial_encoded(true_start_A);
  const bool start_B_in_N = (!bidir_conj || hww.is_trivial_encoded(true_start_B));
  const bool use_c33 = (start_A_in_N && start_B_in_N);

  if (!bidir_conj && !start_A_in_N) {
    cerr << "ERROR: target word is NOT trivial in R(2,5)!\n";
    return 2;
  }
  if (light_only && use_c33) {
    vector<central33::ZVec> brick_deltas;
    brick_deltas.reserve(bricks.size());
    for (const auto &rb : bricks) brick_deltas.push_back(rb.z_delta);
    string cyc_diff = bidir_conj ? free_reduce(true_start_A + inv_word(true_start_B)) : true_start_A;
    if (!in_central33_brick_span(brick_deltas, c33.coords_encoded(hww, cyc_diff))) {
      cerr << "ERROR: Central33 span obstruction under --light-only (disjoint heavy Central33 fibers)!\n";
      return 2;
    }
  }

  bool use_theta = fold_conj || (!bidir_conj && canon_rot(theta_word(true_start_A)) == true_start_A);
  string solved_mirror_ascii = "aBAb";
  array<uint8_t, 4> solved_mirror_enc = {0, 3, 2, 1};
  // <theta> unfolding is specific to tau_b (aBAb).
  for (const auto &pr : active_mirrors) {
    if (pr.first != "aBAb") use_theta = false;
  }

  auto canon_key = [&](const string &cyc, uint8_t &theta_flag) -> string {
    string c1 = canon_rot(cyc);
    theta_flag = 0;
    if (!use_theta || c1.empty()) return c1;
    string c2 = canon_rot(theta_word(c1));
    if (c2 < c1) {
      theta_flag = 1;
      return c2;
    }
    return c1;
  };

  vector<HistoryNode> history;
  unordered_map<string, int> reached_A, reached_B;

  int fn0 = ws_init.seed_parent(dfa, true_start_A, init_pref);
  central33::ZVec z0 = use_c33 ? c33.coords_encoded(hww, true_start_A) : central33::ZVec{};
  if (!meet_digits.empty()) {
    auto goal = z0;  // preserve the shared heavy coordinates under theta
    const size_t start = 23 - meet_digits.size();
    for (size_t i = 0; i < meet_digits.size(); ++i) goal[start+i] = uint8_t(meet_digits[i] - '0');
    guide.init(goal, c33, use_theta, start == 0);
    cyc_weights.meet = &guide;
  }
  history.push_back({-1, 0, "", true_start_A, fn0, c5_syllable_count(true_start_A, true), z0, 0, 0,
                     periodic_bonus(true_start_A, true)});
  reached_A[true_start_A] = 0;
  MirrorIndex mirrors;
  for (const auto &pr : active_mirrors) mirrors.add_map(pr.second);
  mirrors.remember(true_start_A, use_theta);

  vector<int> beam_A = {0}, beam_B;
  if (bidir_conj) {
    int fnB = ws_init.seed_parent(dfa, true_start_B, init_pref);
    central33::ZVec zB = use_c33 ? c33.coords_encoded(hww, true_start_B) : central33::ZVec{};
    // Preflight heavy V / V_<=5 coset compatibility when light_only && both endpoints lie in N!
    if (use_c33 && light_only) {
      for (int q = 23; q < 33; ++q) {
        if (z0[q] != zB[q]) {
          cerr << "ERROR: --light-only bidir-conj endpoints lie in disjoint heavy Central33 fibers (slot "
               << q << ": " << int(z0[q]) << " vs " << int(zB[q]) << ")!\n";
          return 2;
        }
      }
    }
    history.push_back({-1, 0, "", true_start_B, fnB, c5_syllable_count(true_start_B, true), zB, 1, 0,
                       periodic_bonus(true_start_B, true)});
    reached_B[true_start_B] = 1;
    beam_B.push_back(1);
  }

  int global_min_len = int(true_start_A.size());
  int side_min_len[2] = {global_min_len, bidir_conj ? int(true_start_B.size()) : global_min_len};
  int last_cur_len = global_min_len;
  beam_peak = global_min_len;
  int global_min_fox = fn0;
  int steps_completed = 0;
  // Central coordinates affect the ranking only. Retain all preflights
  // above even when their weight is zero. Each worker owns its cache.
  const bool rank_c33 = use_c33 && (zeta_cent > 0 || cyc_weights.meet);
  vector<DeltaCache> worker_deltas(n_threads);

  beam_io::Progress stats{global_min_len, last_cur_len, global_min_fox, beam_peak, 0};
  journal.restore(history, beam_A, beam_B, stats, [&](int first, int) {
    for (int i = first; i < int(history.size()); ++i) {
      const auto &h = history[i];
      auto &own = h.side ? reached_B : reached_A;
      beam_io::require(own.emplace(h.word, i).second, "duplicate endpoint");
      if (h.side) side_min_len[1] = min(side_min_len[1], int(h.word.size()));
      if (!active_mirrors.empty()) mirrors.remember(h.word, use_theta);
    }
  });
  global_min_len = stats.minimum;
  side_min_len[0] = global_min_len;
  last_cur_len = stats.current;
  global_min_fox = stats.fox;
  beam_peak = stats.peak;
  steps_completed = journal.resumed;
  auto record_distances = [&] {
    if (!cyc_weights.meet || telemetry_path.empty()) return;
    auto distance = [&](const vector<int> &ids) {
      int best = numeric_limits<int>::max();
      for (int id : ids) best = min(best, guide.measure(history[id].z_cent));
      return ids.empty() ? -1 : best;
    };
    front_distance[0] = distance(beam_A);
    front_distance[1] = distance(beam_B);
  };
  // A crash after the last journal commit can leave only the final
  // telemetry line to write. There is then no new expansion on resume.
  if (steps_completed == max_steps) record_distances();
  auto excursion_goal = [&](int step) {
    // Spend the first third climbing, then give the descent twice as
    // many steps. Only the ranking changes, never the admissible moves.
    const int peak_step = max(1, max_steps / 3);
    const int start = int(true_start_A.size());
    return step <= peak_step
        ? start + int(int64_t(max_len - start) * step / peak_step)
        : int(int64_t(max_len) * (max_steps - step) / (max_steps - peak_step));
  };
  // Measure retained representatives only. Different spellings of a
  // class can have different next cuts, so none are removed by this key.
  string seed_key;
  if (excursion && !telemetry_path.empty())
    c5_syllable_count(true_start_A, true, nullptr, &seed_key);
  auto measure_frontier = [&] {
    if (!excursion || telemetry_path.empty()) return;
    profile_size = beam_A.size();
    shortest = max_len;
    longest = 0;
    at_seed = 0;
    unordered_set<string> keys;
    for (int id : beam_A) {
      string key;
      int length;
      c5_syllable_count(history[id].word, true, &length, &key);
      shortest = min(shortest, length);
      longest = max(longest, length);
      if (key == seed_key) ++at_seed;
      keys.insert(std::move(key));
    }
    distinct = keys.size();
  };
  if (excursion && steps_completed) {
    cyc_weights.goal = excursion_goal(steps_completed);
    measure_frontier();
  }
  for (int step = steps_completed + 1; step <= max_steps && (!beam_A.empty() || !beam_B.empty()); ++step) {
    auto ts = chrono::steady_clock::now();
    steps_completed = step;
    if (excursion) cyc_weights.goal = excursion_goal(step);
    int solved_A = -1, solved_B = -1;
    bool is_mirror_solve = false;

    int n_sides = bidir_conj ? 2 : 1;
    for (int side = 0; side < n_sides && solved_A < 0; ++side) {
      vector<int> &cur_beam = (side == 0) ? beam_A : beam_B;
      auto &own_map = (side == 0) ? reached_A : reached_B;
      auto &opp_map = (side == 0) ? reached_B : reached_A;
      if (cur_beam.empty()) continue;

      int side_width = bidir_conj ? max(1, beam_width / 2) : beam_width;
      const size_t local_cap = size_t(side_width) * 3 / n_threads + 1024;
      vector<vector<CyclicCand>> th_heap(n_threads), th_prio(n_threads);
      atomic<int> next_bi{0};

      vector<thread> pool;
      for (int tid = 0; tid < n_threads; ++tid) {
        pool.emplace_back([&, tid]() {
          auto &loc = th_heap[tid];
          auto &prio = th_prio[tid];
          FlatSeenFilter local_seen;
          IncrementalFoxWorkspace fws(dfa.num_states);
          vector<uint32_t> pref_st;
          auto &dyn_z_cache = worker_deltas[tid];

          while (true) {
            int bi = next_bi.fetch_add(1, memory_order_relaxed);
            if (bi >= int(cur_beam.size())) break;
            int h_idx = cur_beam[bi];
            expand_cyclic_parent_production(
                h_idx, history[h_idx].word, history[h_idx].z_cent, dfa, hww, c33, bricks, trie,
                rank_c33, use_theta, light_only, bidir_conj, max_len, side_min_len[side], local_cap,
                cyc_weights, own_map, opp_map, local_seen, fws, pref_st, dyn_z_cache, loc, prio,
                active_mirrors.empty() ? nullptr : &mirrors);
          }
        });
      }
      for (auto &th : pool) th.join();

      vector<CyclicCand> merged;
      size_t tot = 0;
      for (int tid = 0; tid < n_threads; ++tid) tot += th_prio[tid].size() + th_heap[tid].size();
      merged.reserve(tot);
      for (int tid = 0; tid < n_threads; ++tid) {
        for (auto &c : th_prio[tid]) merged.push_back(std::move(c));
        for (auto &c : th_heap[tid]) merged.push_back(std::move(c));
      }
      sort(merged.begin(), merged.end());

      // Multi-bucket Pareto diversity selection:
      //   70% primary combined score, 15% shortest syllable length, 15% highest periodic-run setup bonus
      vector<int> unique_ids;
      unique_ids.reserve(min(merged.size(), size_t(side_width) * 3));

      for (auto &c : merged) {
        if (own_map.count(c.next_canon)) continue;
        int new_idx = int(history.size());
        history.push_back({c.parent_hist, c.rot_off, c.s_root, c.next_canon, c.fox_n, c.syl_n,
                           c.z_next, uint8_t(side), c.theta_fl, c.pbon});
        own_map[c.next_canon] = new_idx;

        int clen = int(c.next_canon.size());
        if (clen < side_min_len[side]) side_min_len[side] = clen;
        if (side == 0) {
          if (c.fox_n < global_min_fox) global_min_fox = c.fox_n;
          if (clen < global_min_len) global_min_len = clen;
        }

        if (!bidir_conj && c.next_canon.empty()) {
          solved_A = new_idx;
          break;
        }
        if (bidir_conj) {
          auto it = opp_map.find(c.next_canon);
          if (it != opp_map.end()) {
            solved_A = (side == 0) ? new_idx : it->second;
            solved_B = (side == 0) ? it->second : new_idx;
            break;
          }
        }
        if (!active_mirrors.empty() && !c.next_canon.empty()) {
          for (const auto &mpr : active_mirrors) {
            uint8_t dummy = 0;
            string mir_key = canon_key(apply_wb2_enc(mpr.second, c.next_canon), dummy);
            auto it = own_map.find(mir_key);
            if (it != own_map.end()) {
              solved_A = new_idx;
              solved_B = it->second;
              solved_mirror_ascii = mpr.first;
              solved_mirror_enc = mpr.second;
              is_mirror_solve = true;
              break;
            }
          }
          if (is_mirror_solve) break;
          mirrors.remember(c.next_canon, use_theta);
        }
        unique_ids.push_back(new_idx);
      }

      if (solved_A >= 0) break;

      if (balanced_excursion && unique_ids.size() > size_t(side_width)) {
        // All literal meetings have already been checked and remembered.
        // Prefer one score leader per C5*C5 class for expansion, filling
        // spare slots with the remaining literal spellings in score order.
        unordered_set<string> classes;
        vector<int> first, more;
        for (int id : unique_ids) {
          string key;
          c5_syllable_count(history[id].word, true, nullptr, &key);
          (classes.insert(std::move(key)).second ? first : more).push_back(id);
        }
        if (first.size() < size_t(side_width))
          first.insert(first.end(), more.begin(), more.begin() + (size_t(side_width) - first.size()));
        unique_ids.swap(first);
      }

      vector<int> next_beam;
      next_beam.reserve(side_width);
      vector<uint8_t> chosen(unique_ids.size(), 0);
      int q_main = side_width > 0 ? max(1, int(side_width * 70LL / 100)) : 0;
      int q_syl = (side_width * 15LL) / 100;

      for (size_t i = 0; i < unique_ids.size() && int(next_beam.size()) < q_main; ++i) {
        chosen[i] = 1;
        next_beam.push_back(unique_ids[i]);
      }
      if (int(next_beam.size()) < side_width && unique_ids.size() > next_beam.size()) {
        vector<size_t> rem;
        for (size_t i = 0; i < unique_ids.size(); ++i)
          if (!chosen[i]) rem.push_back(i);
        sort(rem.begin(), rem.end(), [&](size_t a, size_t b) {
          const auto &ha = history[unique_ids[a]], &hb = history[unique_ids[b]];
          if (ha.syl_len != hb.syl_len) return ha.syl_len < hb.syl_len;
          return ha.word.size() < hb.word.size();
        });
        for (size_t idx : rem) {
          if (int(next_beam.size()) >= q_main + q_syl) break;
          chosen[idx] = 1;
          next_beam.push_back(unique_ids[idx]);
        }
        rem.clear();
        for (size_t i = 0; i < unique_ids.size(); ++i)
          if (!chosen[i]) rem.push_back(i);
        sort(rem.begin(), rem.end(), [&](size_t a, size_t b) {
          const auto &ha = history[unique_ids[a]], &hb = history[unique_ids[b]];
          int pa = min(ha.pbon, 40), pb = min(hb.pbon, 40);
          if (pa != pb) return pa > pb;
          return ha.word.size() < hb.word.size();
        });
        for (size_t idx : rem) {
          if (int(next_beam.size()) >= side_width) break;
          next_beam.push_back(unique_ids[idx]);
        }
      }
      cur_beam = std::move(next_beam);
    }

    double dt = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
    size_t vis_tot = reached_A.size() + reached_B.size();
    if (solved_A < 0) record_distances();
    else front_distance[0] = front_distance[1] = -1;
    // Keep the most recent nonempty A frontier even if it dies before B.
    if (!beam_A.empty()) {
      last_cur_len = int(history[beam_A[0]].word.size());
      for (int id : beam_A) {
        const int len = int(history[id].word.size());
        last_cur_len = min(last_cur_len, len);
        beam_peak = max(beam_peak, len);
      }
    }
    if (solved_A >= 0) {
      // Report the actual meeting word (non-empty for BIDIR_CONJ / MIRROR) separately from the success flag.
      const auto &meet_nd = history[solved_A];
      const int meet_len = int(meet_nd.word.size());
      log_telemetry(step, "SOLVED", int(true_start_A.size()), min(global_min_len, meet_len), meet_len,
                    min(global_min_fox, meet_nd.fox_norm), vis_tot, dt, meet_len);
    } else {
      measure_frontier();
      journal.commit(step, history, beam_A, beam_B,
                     {global_min_len, last_cur_len, global_min_fox, beam_peak, elapsed_search()});
      log_telemetry(step, step == pause_after ? "PAUSED" : "RUNNING", int(true_start_A.size()),
                    global_min_len, last_cur_len, global_min_fox, vis_tot, dt);
      if (step == pause_after) {
        cerr << "PAUSED after step " << step << "\n";
        return 3;
      }
    }

    if (solved_A >= 0) {
      if (!bidir_conj && !is_mirror_solve) {
        cout << "MODE: COLLAPSE\n";
        string end_w;
        emit_unfolded_cyclic_chain(cout, history, solved_A, true_start_A, &end_w);
        if (!end_w.empty()) std::abort();
        return 0;
      }
      if (is_mirror_solve) {
        // A folded meeting may need the theta-dual lift of the second path.
        ostringstream p1, p2;
        string end1, end2;
        emit_unfolded_cyclic_chain(p1, history, solved_A, true_start_A, &end1);
        emit_unfolded_cyclic_chain(p2, history, solved_B, true_start_A, &end2);
        if (canon_rot(apply_wb2_enc(solved_mirror_enc, end1)) == end2) {
          cout << "MODE: MIRROR\nMIRROR_AUT: " << solved_mirror_ascii << "\n[PATH 1]\n"
               << p1.str() << "[PATH 2]\n" << p2.str();
          return 0;
        }
        // Otherwise theta-parity differed on one branch (only possible when use_theta && solved_mirror == aBAb)
        if (use_theta && canon_rot(theta_word(end2)) == canon_rot(tau_b_word(end1))) {
          ostringstream p2_dual;
          string cur;
          emit_unfolded_cyclic_chain(p2_dual, history, solved_B, true_start_A, &cur, true);
          if (cur != canon_rot(tau_b_word(end1))) std::abort();
          cout << "MODE: MIRROR\nMIRROR_AUT: " << solved_mirror_ascii << "\n[PATH 1]\n"
               << p1.str() << "[PATH 2]\n" << p2_dual.str();
          return 0;
        }
        std::abort();
      }
      if (bidir_conj) {
        ostringstream first, second;
        string ea, eb;
        emit_unfolded_cyclic_chain(first, history, solved_A, true_start_A, &ea);
        emit_unfolded_cyclic_chain(second, history, solved_B, true_start_B, &eb);
        if (ea != eb && fold_conj && ea == canon_rot(theta_word(eb))) {
          second.str("");
          emit_unfolded_cyclic_chain(second, history, solved_B, true_start_B, &eb, true);
        }
        if (ea != eb) std::abort();
        cout << "MODE: BIDIR_CONJ\n[PATH A]\n" << first.str() << "[PATH B]\n" << second.str();
        return 0;
      }
    }

    cerr << "[Step " << step << "] beam=" << (beam_A.size() + beam_B.size())
         << " | visited=" << vis_tot << " | min_len=" << global_min_len
         << " | min_Fox=" << global_min_fox << " | " << dt << "s\n";
  }

  log_telemetry(steps_completed, "FINISHED_NO_HIT", int(true_start_A.size()), global_min_len,
                last_cur_len, global_min_fox, reached_A.size() + reached_B.size(), 0.0);
  cerr << "Search finished after " << steps_completed << " step(s) without collapse "
       << "(min_len=" << global_min_len << ", min_Fox=" << global_min_fox << ").\n";
  return 1;
} catch (const exception &e) {
  cerr << "ERROR: " << e.what() << "\n";
  return 2;
}
#endif // BBEAM_LIBRARY_ONLY
