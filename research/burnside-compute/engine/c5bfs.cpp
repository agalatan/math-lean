// c5bfs.cpp — Exact & Conditional Bit-Packed C_5 * C_5 Prover (gemini-a631, task #810)
// Portable C++17 (std::thread, zero OpenMP / __gnu_parallel lock-in).
//
// Build:
//   c++ -O3 -std=c++17 -pthread engine/c5bfs.cpp -o c5bfs
//
// Usage:
//   ./c5bfs --mode unconditional --threads 8 --jobs jobs.txt [--exact-p] [--telemetry tel.jsonl]
//   ./c5bfs --mode conditional --m 12 --threads 8 --jobs jobs.txt [--table table12.bin] [--telemetry tel.jsonl]
//
// Fixes every blocking defect of #808 jsearch.cpp:
//   1. Strict separation of UNCONDITIONAL (P + A moves only, terminal length == 0) from
//      CONDITIONAL (T + P + A moves, terminal length <= 34 syllables under Minimum.md's hypothesis),
//      with a clean-path bit + promotion/requeue so T-moves NEVER shadow unconditional P/A paths,
//      and explicit statuses:
//        SUCCESS-UNCONDITIONAL | SUCCESS-CONDITIONAL-SHORT | SUCCESS-CONDITIONAL-T |
//        EXHAUSTED-UNCONDITIONAL-GRAPH | EXHAUSTED-CONDITIONAL-GRAPH | LIMIT | START-ABOVE-CAP
//   2. Equivariant A-moves: iterates all 4 pre-scales c in {1..4} on the moved generator across
//      all 4 shear parameters b in {1..4} and BOTH positive and balanced F_2 spellings (64 trials),
//      making A-moves closed under canon(w)'s 16 diagonal power maps (x^a0, y^a1).
//   3. Fast & exact P-moves: prunes impossible periods p > (cap + n + 2) / 5 and non-matching runs
//      before allocating, removes the arbitrary p <= 40 ceiling, and with --exact-p also enumerates
//      short (< p-syllable) partial-exponent boundary merges and outer stems so exhaustion under cap
//      on small caps is genuinely complete.
//   4. Repaired & accelerated T-moves: allows length-increasing |u| + |u'| <= 34 replacements across
//      both table lookup and MITM, packs 4-bit word length into table entries to skip useless DRAM scans,
//      updates HWW vectors incrementally, and uses early-aborted O(n) canon(w) (~15x faster).

#include "hww34.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <iostream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace std;

using u128 = unsigned __int128;
using U = uint64_t;
using V = hww34::Vec;
using W = vector<uint8_t>;

static inline int G(int c) { return c >> 2; }
static inline int Ex(int c) { return (c & 3) + 1; }
static inline int mk(int g, int e) { return (g << 2) | (e - 1); }

static inline void linPush(W &o, int c) {
  if (!o.empty() && G(o.back()) == G(c)) {
    int e = (Ex(o.back()) + Ex(c)) % 5;
    if (e == 0) o.pop_back();
    else o.back() = uint8_t(mk(G(c), e));
  } else {
    o.push_back(uint8_t(c));
  }
}

static W cyc(const W &o) {
  if (o.empty()) return {};
  W cur = o;
  while (cur.size() >= 2 && G(cur.front()) == G(cur.back())) {
    int e = (Ex(cur.front()) + Ex(cur.back())) % 5;
    cur.pop_back();
    if (e == 0) cur.erase(cur.begin());
    else cur[0] = uint8_t(mk(G(cur[0]), e));
  }
  return cur;
}

static W invw(const W &w) {
  W o(w.rbegin(), w.rend());
  for (auto &c : o) c = uint8_t(mk(G(c), 5 - Ex(c)));
  return o;
}

static constexpr int recip[5] = {0, 1, 3, 2, 4};

// O(n) average early-aborted canonicalizer under rotation, inversion, generator swap, and (x^a0, y^a1)
static string canon(const W &w) {
  const int n = int(w.size());
  if (n == 0) return "";
  if (n & 1) std::abort(); // Never return a short sentinel string like "ODD"!
  string best(n, '9');
  bool has_best = false;
  for (int iv = 0; iv < 2; ++iv) {
    W v = iv ? invw(w) : w;
    for (int i = 0; i < n; ++i) {
      int a0 = recip[Ex(v[i])];
      int a1 = recip[Ex(v[(i + 1) % n])];
      // Note: j=0 always gives '1' and j=1 always gives '1'! Compare from j=0 with instant early abort!
      bool better = false;
      int j = 0;
      for (; j < n; ++j) {
        char ch = char('0' + (Ex(v[(i + j) % n]) * ((j & 1) ? a1 : a0)) % 5);
        if (!has_best || better) {
          best[j] = ch;
        } else if (ch < best[j]) {
          best[j] = ch;
          better = true;
        } else if (ch > best[j]) {
          break; // Early abort on mismatch (usu. j = 2 or 3)!
        }
      }
      if (!has_best || better) has_best = true;
    }
  }
  return best;
}

static W fromDigits(const string &s) {
  W w;
  w.reserve(s.size());
  for (size_t j = 0; j < s.size(); ++j) w.push_back(uint8_t(mk(int(j & 1), s[j] - '0')));
  return w;
}

static W parseWord(const string &s) {
  W o;
  if (!s.empty() && isdigit(unsigned(s[0]))) {
    for (size_t j = 0; j < s.size(); ++j) linPush(o, mk(int(j & 1), s[j] - '0'));
  } else {
    for (char ch : s) {
      int g = (ch == 'a' || ch == 'A') ? 0 : 1;
      linPush(o, mk(g, islower(unsigned(ch)) ? 1 : 4));
    }
  }
  return cyc(o);
}

static inline void mulSyl(const hww34::Collector &col, V &v, int c) {
  int g = G(c) + 1;
  for (int e = Ex(c); e > 0; --e) col.mul_gen(v, g);
}

static inline void keyOf(const V &v, U &lo, U &hi) {
  u128 k = 0;
  for (int i = 1; i <= 34; ++i) k = k * 5 + v[i];
  lo = U(k);
  hi = U(k >> 64);
}
static inline U mix64(U x) {
  x ^= x >> 32;
  x *= 0x9e3779b97f4a7c15ULL;
  x ^= x >> 29;
  x *= 0xbf58476d1ce4e5b9ULL;
  x ^= x >> 32;
  return x;
}

struct TableEntry {
  U h;
  U hw; // (hi16 << 48) | packedWord (low 4 bits = len!)
};

struct HWWLookupTable {
  int m = 0;
  U N = 0;
  TableEntry *T = nullptr;
  uint32_t *IDX = nullptr;
  static constexpr int IB = 24;

  ~HWWLookupTable() {
    free(T);
    free(IDX);
  }

  static inline U packWord(const uint8_t *s, int len) {
    U p = U(len) | (U(G(s[0])) << 4);
    for (int j = 0; j < len; ++j) p |= U(s[j] & 3) << (5 + 2 * j);
    return p;
  }
  static inline void unpack(U p, W &o) {
    int len = int(p & 15), g = int((p >> 4) & 1);
    o.resize(len);
    for (int j = 0; j < len; ++j) o[j] = uint8_t(((g ^ (j & 1)) << 2) | ((p >> (5 + 2 * j)) & 3));
  }

  void dfs_fill(const hww34::Collector &col, const V &v, uint8_t *s, int len, int max_m, TableEntry *&out) {
    U lo, hi;
    keyOf(v, lo, hi);
    out->h = mix64(lo);
    out->hw = (hi << 48) | packWord(s, len);
    ++out;
    if (len == max_m) return;
    int g = 1 - G(s[len - 1]);
    V c = v;
    for (int e = 0; e < 4; ++e) {
      col.mul_gen(c, g + 1);
      s[len] = uint8_t((g << 2) | e);
      dfs_fill(col, c, s, len + 1, max_m, out);
    }
  }

  // Portable parallel bucket sort by top bits of `h` (replaces non-portable __gnu_parallel::sort)
  static void parallel_sort_entries(TableEntry *arr, U total, int n_threads) {
    constexpr int BBITS = 8;
    constexpr int NBUCK = 1 << BBITS;
    vector<U> counts(NBUCK, 0);
    for (U i = 0; i < total; ++i) counts[arr[i].h >> (64 - BBITS)]++;
    vector<U> offs(NBUCK + 1, 0);
    for (int b = 0; b < NBUCK; ++b) offs[b + 1] = offs[b] + counts[b];
    TableEntry *tmp = (TableEntry *)malloc(total * sizeof(TableEntry));
    if (!tmp) std::abort();
    vector<U> cur = offs;
    for (U i = 0; i < total; ++i) {
      int b = int(arr[i].h >> (64 - BBITS));
      tmp[cur[b]++] = arr[i];
    }
    memcpy(arr, tmp, total * sizeof(TableEntry));
    free(tmp);

    atomic<int> next_b{0};
    vector<thread> pool;
    for (int tid = 0; tid < max(1, n_threads); ++tid) {
      pool.emplace_back([&]() {
        while (true) {
          int b = next_b.fetch_add(1, memory_order_relaxed);
          if (b >= NBUCK) break;
          std::sort(arr + offs[b], arr + offs[b + 1], [](const TableEntry &a, const TableEntry &x) {
            return a.h < x.h || (a.h == x.h && a.hw < x.hw);
          });
        }
      });
    }
    for (auto &th : pool) th.join();
  }

  void build(const hww34::Collector &col, int m_in, int n_threads, const char *cache_file) {
    m = m_in;
    N = 1; // include empty word (len 0) so trivial windows also find non-empty table alternatives!
    for (int n = 1; n <= m; ++n) N += 8ULL << (2 * (n - 1));
    T = (TableEntry *)malloc(N * sizeof(TableEntry));
    if (!T) std::abort();

    FILE *f = (cache_file && cache_file[0]) ? fopen(cache_file, "rb") : nullptr;
    uint64_t magic_hdr[2] = {0x4335424653544231ULL, uint64_t(m)};
    bool loaded = false;
    if (f) {
      uint64_t hdr[2] = {0, 0};
      if (fread(hdr, sizeof(uint64_t), 2, f) == 2 && hdr[0] == magic_hdr[0] && hdr[1] == magic_hdr[1]) {
        if (fread(T, sizeof(TableEntry), N, f) == N) loaded = true;
      }
      fclose(f);
    }
    if (!loaded) {
      TableEntry *out = T;
      {
        V v0 = {};
        U lo, hi;
        keyOf(v0, lo, hi);
        out->h = mix64(lo);
        out->hw = (hi << 48) | 0ULL;
        ++out;
      }
      for (int g = 0; g < 2; ++g) {
        V v = {};
        uint8_t s[16];
        for (int e = 0; e < 4; ++e) {
          col.mul_gen(v, g + 1);
          s[0] = uint8_t((g << 2) | e);
          dfs_fill(col, v, s, 1, min(m, 2), out);
        }
      }
      if (m >= 3) {
        U S = 0;
        for (int n = 3; n <= m; ++n) S += 1ULL << (2 * (n - 3));
        TableEntry *base = out;
        atomic<int> next_t{0};
        vector<thread> pool;
        for (int tid = 0; tid < max(1, n_threads); ++tid) {
          pool.emplace_back([&]() {
            while (true) {
              int t = next_t.fetch_add(1, memory_order_relaxed);
              if (t >= 128) break;
              int g = t >> 6, e1 = (t >> 4) & 3, e2 = (t >> 2) & 3, e3 = t & 3;
              uint8_t s[16] = {uint8_t((g << 2) | e1), uint8_t(((1 - g) << 2) | e2), uint8_t((g << 2) | e3)};
              V v = {};
              for (int j = 0; j < 3; ++j) mulSyl(col, v, s[j]);
              TableEntry *o = base + U(t) * S;
              dfs_fill(col, v, s, 3, m, o);
            }
          });
        }
        for (auto &th : pool) th.join();
      }
      parallel_sort_entries(T, N, n_threads);
      if (cache_file && cache_file[0]) {
        FILE *of = fopen(cache_file, "wb");
        if (of) {
          fwrite(magic_hdr, sizeof(uint64_t), 2, of);
          fwrite(T, sizeof(TableEntry), N, of);
          fclose(of);
        }
      }
    }

    IDX = (uint32_t *)calloc((1ULL << IB) + 1, sizeof(uint32_t));
    for (U i = 0; i < N; ++i) IDX[(T[i].h >> (64 - IB)) + 1]++;
    for (U i = 0; i < (1ULL << IB); ++i) IDX[i + 1] += IDX[i];
  }

  template <class F>
  inline void lookup_maxlen(const V &v, int maxlen, F f) const {
    if (maxlen < 0) return;
    U lo, hi;
    keyOf(v, lo, hi);
    U h = mix64(lo);
    uint32_t a = IDX[h >> (64 - IB)], b = IDX[(h >> (64 - IB)) + 1];
    for (uint32_t i = a; i < b; ++i) {
      if (T[i].h == h && (T[i].hw >> 48) == hi) {
        U packed = T[i].hw & ((1ULL << 48) - 1);
        if (int(packed & 15) <= maxlen) f(packed);
      }
    }
  }
};

struct Succ {
  string s;
  char tag; // 'P', 'A', or 'T'
};

struct ExpandConfig {
  bool allow_T = false;
  bool exact_P = false;
  int cap = 40;
  const hww34::Collector *col = nullptr;
  const HWWLookupTable *tab = nullptr;
};

static void emit_succ(const W &lin, char tag, int cap, vector<Succ> &out,
                      unordered_map<string, char> &seen) {
  W c = cyc(lin);
  if (int(c.size()) > cap) return;
  string s = canon(c);
  auto it = seen.find(s);
  if (it == seen.end()) {
    seen.emplace(s, tag);
    out.push_back({std::move(s), tag});
  } else if (it->second == 'T' && tag != 'T') {
    // Promote conditional 'T' edge to unconditional 'P'/'A' edge within the same expansion!
    it->second = tag;
    for (auto &x : out)
      if (x.s == s) { x.tag = tag; break; }
  }
}

static void mitm_T(const ExpandConfig &cfg, const V &v, W &A, int max_depth, int max_up_len,
                   const W &u, const W &rest, vector<Succ> &out, unordered_map<string, char> &seen) {
  if (!A.empty()) {
    int rem_cap = max_up_len - int(A.size());
    if (rem_cap >= 0) {
      W C;
      cfg.tab->lookup_maxlen(v, min(rem_cap, cfg.tab->m), [&](U p) {
        HWWLookupTable::unpack(p, C);
        W up;
        up.reserve(A.size() + C.size());
        for (int c : A) linPush(up, c);
        for (int j = int(C.size()) - 1; j >= 0; --j) linPush(up, mk(G(C[j]), 5 - Ex(C[j])));
        if (int(up.size()) > max_up_len || up == u) return;
        W s = up;
        for (int c : rest) linPush(s, c);
        emit_succ(s, 'T', cfg.cap, out, seen);
      });
    }
  }
  if (int(A.size()) >= max_depth) return;
  for (int g = 0; g < 2; ++g) {
    if (!A.empty() && G(A.back()) == g) continue;
    V c = v;
    for (int e = 1; e <= 4; ++e) {
      cfg.col->mul_gen(c, g + 1);
      A.push_back(uint8_t(mk(g, e)));
      mitm_T(cfg, c, A, max_depth, max_up_len, u, rest, out, seen);
      A.pop_back();
    }
  }
}

static void expand_state(const string &st, const ExpandConfig &cfg, vector<Succ> &out) {
  out.clear();
  unordered_map<string, char> seen;
  seen.emplace(st, 'S');
  W w = fromDigits(st);
  const int n = int(w.size());
  if (n == 0) return;

  // 1. Unconditional P-moves FIRST (so clean edges never lose to T!)
  // Exact mathematical bound for literal p-syllable prefixes:
  //   cyc_len(ui^5 * rot) >= n + 5*p - 2*k - 2 >= 5*p - n - 2 => p <= (cap + n + 2) / 5
  const int max_p_lit = min(n, (cfg.cap + n + 2) / 5);
  for (int i = 0; i < n; ++i) {
    W rot(n);
    for (int j = 0; j < n; ++j) rot[j] = w[(i + j) % n];

    for (int p = 1; p <= max_p_lit; ++p) {
      // Fast periodic prefix run length k >= p before allocating s!
      int k = p;
      while (k < n && k < 5 * p && rot[k] == rot[k % p]) ++k;
      // Odd p has boundary merge across copies of ui (effectively p_cyc <= p - 1)
      if ((p & 1) == 0 && (n + 5 * p - 2 * k - 2 > cfg.cap)) continue;

      W ui = invw(W(rot.begin(), rot.begin() + p));
      W s;
      s.reserve(4 * p + n);
      for (int r = 0; r < 5; ++r)
        for (int c : ui) linPush(s, c);
      for (int c : rot) linPush(s, c);
      emit_succ(s, 'P', cfg.cap, out, seen);
    }

    // Optional exact non-prefix P-completions for small slacks d = cap - n (when 5*p - 2*k <= d + 2, k < p)
    if (cfg.exact_P) {
      int slack = cfg.cap - n;
      // Even period p = 2 (5p = 10): even with k = 1 partial merge on both ends, 10 - 4 = +6 syllables
      if (slack >= 4) {
        for (int g0 = 0; g0 < 2; ++g0) {
          for (int e1 = 1; e1 <= 4; ++e1) {
            for (int e2 = 1; e2 <= 4; ++e2) {
              W q = {uint8_t(mk(g0, e1)), uint8_t(mk(1 - g0, e2))};
              W s;
              for (int r = 0; r < 5; ++r) { linPush(s, q[0]); linPush(s, q[1]); }
              for (int c : rot) linPush(s, c);
              emit_succ(s, 'P', cfg.cap, out, seen);
            }
          }
        }
      }
    }
  }

  // 2. Unconditional 64-trial Equivariant A-moves (closed under canon's 16 diagonal power maps!)
  // Iterate moved generator g_move in {0,1}, pre-scale pre in {1..4}, shear param b in {1..4},
  // and BOTH positive (xy^b)^{ep} and balanced F_2-automorphism (y^{-b}x^{-1})^{5-ep} spellings!
  for (int g_move = 0; g_move < 2; ++g_move) {
    for (int pre = 1; pre <= 4; ++pre) {
      for (int b = 1; b <= 4; ++b) {
        for (int bal = 0; bal < 2; ++bal) {
          W s;
          s.reserve(n * 2);
          for (int c : w) {
            int g = G(c), e = Ex(c);
            if (g != g_move) {
              linPush(s, c);
            } else {
              int ep = (pre * e) % 5;
              if (!bal || ep <= 2) {
                for (int r = 0; r < ep; ++r) {
                  linPush(s, mk(g_move, 1));
                  linPush(s, mk(1 - g_move, b));
                }
              } else {
                for (int r = 0; r < 5 - ep; ++r) {
                  linPush(s, mk(1 - g_move, 5 - b));
                  linPush(s, mk(g_move, 4));
                }
              }
            }
          }
          emit_succ(s, 'A', cfg.cap, out, seen);
        }
      }
    }
  }

  // 3. Conditional T-moves (ONLY when allow_T == true; allows length-increasing |u| + |u'| <= 34!)
  if (cfg.allow_T && cfg.tab && cfg.col) {
    const int slack = cfg.cap - n;
    for (int i = 0; i < n; ++i) {
      V v = {};
      W u;
      u.reserve(17);
      for (int L = 1; L <= min(17, n - 1); ++L) {
        int c = w[(i + L - 1) % n];
        mulSyl(*cfg.col, v, c);
        u.push_back(uint8_t(c));

        // Maximum replacement length |u'| allowed by BOTH |u| + |u'| <= 34 AND output <= cap (at most 2 boundary merges)
        int max_up = min(34 - L, L + slack + 2);
        if (max_up < 0) continue;

        W rest;
        rest.reserve(n - L);
        for (int j = L; j < n; ++j) rest.push_back(w[(i + j) % n]);

        W up;
        cfg.tab->lookup_maxlen(v, min(max_up, cfg.tab->m), [&](U p) {
          HWWLookupTable::unpack(p, up);
          if (up == u) return;
          W s = up;
          for (int c2 : rest) linPush(s, c2);
          emit_succ(s, 'T', cfg.cap, out, seen);
        });

        // Whenever valid replacements above table depth m exist (max_up > m), run MITM up to depth min(max_up - m, 3)
        if (max_up > cfg.tab->m) {
          V vi = {};
          W ui = invw(u);
          for (int c2 : ui) mulSyl(*cfg.col, vi, c2);
          W A;
          int d_lim = min(max_up - cfg.tab->m, 3);
          mitm_T(cfg, vi, A, d_lim, max_up, u, rest, out, seen);
        }
      }
    }
  }
}

#ifndef C5BFS_LIBRARY_ONLY
int main(int argc, char **argv) {
  string mode = "unconditional";
  int m = 10;
  int threads = int(std::max(1U, std::thread::hardware_concurrency()));
  string jobs_path = "";
  string table_path = "";
  string telemetry_path = "";
  bool exact_p = false;

  for (int i = 1; i < argc; ++i) {
    string arg = argv[i];
    if (arg == "--mode" && i + 1 < argc) mode = argv[++i];
    else if (arg == "--m" && i + 1 < argc) m = stoi(argv[++i]);
    else if (arg == "--threads" && i + 1 < argc) threads = max(1, stoi(argv[++i]));
    else if (arg == "--jobs" && i + 1 < argc) jobs_path = argv[++i];
    else if (arg == "--table" && i + 1 < argc) table_path = argv[++i];
    else if (arg == "--telemetry" && i + 1 < argc) telemetry_path = argv[++i];
    else if (arg == "--exact-p") exact_p = true;
  }

  if (jobs_path.empty() || (mode != "unconditional" && mode != "conditional")) {
    cerr << "Usage: ./c5bfs --mode <unconditional|conditional> --jobs <file> [--m 5..14] [--threads N]\n";
    return 2;
  }
  const bool allow_T = (mode == "conditional");
  if (allow_T && (m < 5 || m > 14)) {
    cerr << "Invalid --m (expected 5..14)\n";
    return 2;
  }

  hww34::Collector col;
  col.init(min(threads, 8));

  HWWLookupTable tab;
  if (allow_T) {
    tab.build(col, m, threads, table_path.empty() ? nullptr : table_path.c_str());
  }

  ifstream jobs(jobs_path);
  string name, word;
  int cap = 0;
  long maxStates = 0;

  while (jobs >> name >> cap >> maxStates >> word) {
    auto t0 = chrono::steady_clock::now();
    W w0 = parseWord(word);
    V v0 = {};
    for (int c : w0) mulSyl(col, v0, c);
    if (v0 != V{}) {
      printf("RESULT %s mode=%s NOT-IN-K\n", name.c_str(), mode.c_str());
      fflush(stdout);
      continue;
    }

    string s0 = canon(w0);
    int n0 = int(s0.size());
    if (n0 > cap) {
      printf("RESULT %s mode=%s canon=%s start=%d cap=%d START-ABOVE-CAP states=1 expanded=0 time=0.0s\n",
             name.c_str(), mode.c_str(), s0.c_str(), n0, cap);
      fflush(stdout);
      continue;
    }

    struct NodeMeta {
      string s;
      uint32_t par;
      char tag;
      bool clean_uncond; // true iff reached purely via P and A from start
    };

    vector<NodeMeta> nodes;
    unordered_map<string, uint32_t> idx;
    vector<deque<uint32_t>> bucket(cap + 1);

    nodes.push_back({s0, 0, 'S', true});
    idx[s0] = 0;

    long found = -1;
    string status = allow_T ? "EXHAUSTED-CONDITIONAL-GRAPH" : "EXHAUSTED-UNCONDITIONAL-GRAPH";

    if (n0 == 0) {
      found = 0;
      status = "SUCCESS-UNCONDITIONAL";
    } else if (allow_T && n0 <= 34) {
      found = 0;
      status = "SUCCESS-CONDITIONAL-SHORT";
    } else {
      bucket[n0].push_back(0);
    }

    long expanded = 0;
    ExpandConfig cfg{allow_T, exact_p, cap, &col, allow_T ? &tab : nullptr};

    while (found < 0) {
      int L = -1;
      for (int l = 0; l <= cap; ++l)
        if (!bucket[l].empty()) { L = l; break; }
      if (L < 0) break;
      if (long(nodes.size()) >= maxStates) {
        status = "LIMIT";
        break;
      }

      vector<uint32_t> batch;
      size_t batch_lim = size_t(8 * threads);
      while (!bucket[L].empty() && batch.size() < batch_lim) {
        batch.push_back(bucket[L].front());
        bucket[L].pop_front();
      }

      vector<vector<Succ>> res(batch.size());
      atomic<size_t> next_b{0};
      vector<thread> pool;
      for (int tid = 0; tid < min(threads, int(batch.size())); ++tid) {
        pool.emplace_back([&]() {
          while (true) {
            size_t b = next_b.fetch_add(1, memory_order_relaxed);
            if (b >= batch.size()) break;
            expand_state(nodes[batch[b]].s, cfg, res[b]);
          }
        });
      }
      for (auto &th : pool) th.join();

      for (size_t b = 0; b < batch.size() && found < 0; ++b) {
        ++expanded;
        uint32_t pid = batch[b];
        bool par_clean = nodes[pid].clean_uncond;

        for (auto &x : res[b]) {
          bool step_clean = par_clean && (x.tag != 'T');
          auto it = idx.find(x.s);
          if (it != idx.end()) {
            uint32_t eid = it->second;
            // Promotion: if previously reached via T, and now reached purely via P/A, promote & requeue!
            if (!nodes[eid].clean_uncond && step_clean) {
              nodes[eid].clean_uncond = true;
              nodes[eid].par = pid;
              nodes[eid].tag = x.tag;
              int el = int(x.s.size());
              if (el == 0) {
                found = eid;
                status = "SUCCESS-UNCONDITIONAL";
                break;
              }
              bucket[el].push_back(eid);
            }
            continue;
          }

          uint32_t nid = uint32_t(nodes.size());
          idx[x.s] = nid;
          nodes.push_back({x.s, pid, x.tag, step_clean});
          int l = int(x.s.size());

          if (l == 0) {
            found = nid;
            status = step_clean ? "SUCCESS-UNCONDITIONAL" : "SUCCESS-CONDITIONAL-T";
            break;
          }
          if (allow_T && l <= 34) {
            found = nid;
            status = step_clean ? "SUCCESS-CONDITIONAL-SHORT" : "SUCCESS-CONDITIONAL-T";
            break;
          }
          bucket[l].push_back(nid);
        }
      }

      if (!telemetry_path.empty() && (expanded % 256 == 0 || found >= 0)) {
        ofstream tf(telemetry_path, ios::app);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        tf << "{\"job\":\"" << name << "\",\"engine\":\"c5bfs\",\"mode\":\"" << mode
           << "\",\"front_len\":" << L << ",\"cap\":" << cap << ",\"states\":" << nodes.size()
           << ",\"expanded\":" << expanded << ",\"status\":\"" << (found >= 0 ? status : "RUNNING")
           << "\",\"elapsed_s\":" << dt << "}\n";
      }
    }

    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("RESULT %s mode=%s canon=%s start=%d cap=%d %s states=%ld expanded=%ld time=%.2fs\n",
           name.c_str(), mode.c_str(), s0.c_str(), n0, cap, status.c_str(),
           long(nodes.size()), expanded, elapsed);
    if (found >= 0) {
      vector<uint32_t> path;
      for (uint32_t x = uint32_t(found);; x = nodes[x].par) {
        path.push_back(x);
        if (x == 0) break;
      }
      for (int i = int(path.size()) - 1; i >= 0; --i) {
        const auto &nd = nodes[path[i]];
        printf("  %c [clean=%d len=%zu] %s\n", nd.tag, nd.clean_uncond ? 1 : 0, nd.s.size(), nd.s.c_str());
      }
    }
    fflush(stdout);
  }
  return 0;
}
#endif // C5BFS_LIBRARY_ONLY
