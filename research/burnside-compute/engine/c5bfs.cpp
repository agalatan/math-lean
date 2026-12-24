// c5bfs.cpp — Exact & Conditional Bit-Packed C_5 * C_5 Prover (gemini-a631, task #810)
// Portable C++17 (std::thread, zero OpenMP / __gnu_parallel lock-in).
//
// Build:
//   c++ -O3 -std=c++17 -pthread engine/c5bfs.cpp -o c5bfs
//
// Usage:
//   ./c5bfs --mode unconditional --threads 8 --jobs jobs.txt [--exact-p] [--telemetry tel.jsonl]
//      [--checkpoint DIR | --resume DIR] [--checkpoint-every N] [--pause-after N]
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
//   3. Fast & untruncated prefix/short P-moves: evaluates all literal prefix lengths p = 1..n across
//      every rotation without arbitrary p <= 40 truncation, and with --exact-p adds 1-syllable
//      partial boundary merges plus all 2-syllable and 3-syllable fifth powers. Frontier exhaustion
//      is strictly relative to this generated move graph (not arbitrary non-prefix >= 4-syllable roots).
//   4. Repaired & accelerated T-moves: allows length-increasing |u| + |u'| <= 34 replacements across
//      both table lookup and MITM, packs 4-bit word length into table entries to skip useless DRAM scans,
//      updates HWW vectors incrementally, and uses early-aborted O(n) canon(w) (~15x faster).

#include "cli.hpp"
#include "hww34.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <errno.h>
#include <fcntl.h>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <sys/stat.h>
#include <thread>
#include <unistd.h>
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

// A word token must use strictly ONE alphabet: 'abAB', 'xyXY' (read as 'abAB'), or digits '1234'
// (alternating syllable exponents starting with x). Mixed or empty tokens are rejected.
static bool validWord(const string &s) {
  if (s.empty()) return false;
  auto all = [&](const char *allowed) { return s.find_first_not_of(allowed) == string::npos; };
  return all("abAB") || all("xyXY") || all("1234");
}

static W parseWord(const string &s) {
  if (!validWord(s)) std::abort();
  W o;
  if (isdigit(static_cast<unsigned char>(s[0]))) {
    for (size_t j = 0; j < s.size(); ++j) linPush(o, mk(int(j & 1), s[j] - '0'));
  } else {
    for (char ch : s) {
      int g = (ch == 'a' || ch == 'A' || ch == 'x' || ch == 'X') ? 0 : 1;
      linPush(o, mk(g, islower(static_cast<unsigned char>(ch)) ? 1 : 4));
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
    if (len <= 0) return 0ULL;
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

  static inline bool packedToOrdinal(U packed, int max_m, U &ord_out) {
    int len = int(packed & 15);
    if (len == 0) {
      if (packed != 0ULL) return false;
      ord_out = 0ULL;
      return true;
    }
    if (len > max_m) return false;
    U g = (packed >> 4) & 1ULL;
    U digits = packed >> 5;
    if ((digits >> (2 * len)) != 0ULL) return false;
    U base_len = ((2ULL << (2 * len)) - 5ULL) / 3ULL;
    ord_out = base_len + (g << (2 * len)) + digits;
    return true;
  }

  void dfs_verify(const hww34::Collector &col, const V &v, uint8_t *s, int len, int max_m,
                  const uint32_t *ord_to_row, atomic<bool> &ok_flag) const {
    if (!ok_flag.load(memory_order_relaxed)) return;
    U lo, hi;
    keyOf(v, lo, hi);
    U packed = packWord(s, len);
    U ord = 0;
    if (!packedToOrdinal(packed, max_m, ord) || ord >= N) {
      ok_flag.store(false, memory_order_relaxed);
      return;
    }
    uint32_t r = ord_to_row[ord];
    if (r >= N || T[r].h != mix64(lo) || T[r].hw != ((hi << 48) | packed)) {
      ok_flag.store(false, memory_order_relaxed);
      return;
    }
    if (len == max_m) return;
    int g = 1 - G(s[len - 1]);
    V c = v;
    for (int e = 0; e < 4; ++e) {
      col.mul_gen(c, g + 1);
      s[len] = uint8_t((g << 2) | e);
      dfs_verify(col, c, s, len + 1, max_m, ord_to_row, ok_flag);
    }
  }

  static V recollect_packed(const hww34::Collector &col, U packed, int max_m, bool &well_formed) {
    W w;
    unpack(packed, w);
    int len = int(w.size());
    if (len > max_m || packWord(len ? w.data() : nullptr, len) != packed) {
      well_formed = false;
      return V{};
    }
    V v = {};
    for (int j = 0; j < len; ++j) {
      mulSyl(col, v, w[j]);
    }
    well_formed = true;
    return v;
  }

  static uint64_t compute_table_checksum(int m_val, U n_val, const TableEntry *arr) {
    uint64_t acc = mix64(0x9E3779B97F4A7C15ULL ^ uint64_t(m_val) ^ (n_val << 8));
    for (U i = 0; i < n_val; ++i) {
      acc = mix64(acc ^ arr[i].h);
      acc = mix64(acc ^ arr[i].hw ^ (i + 1));
    }
    return acc;
  }

  bool build(const hww34::Collector &col, int m_in, int n_threads, const char *cache_file) {
    m = m_in;
    N = 1; // include empty word (len 0) so trivial windows also find non-empty table alternatives!
    for (int n = 1; n <= m; ++n) N += 8ULL << (2 * (n - 1));
    T = (TableEntry *)malloc(N * sizeof(TableEntry));
    if (!T) std::abort();

    constexpr uint64_t kMagicV2 = 0x4335424653544232ULL; // "C5BFSTB2"
    bool has_cache_arg = (cache_file && cache_file[0]);
    struct stat st_cf {};
    bool cache_exists = has_cache_arg && (::lstat(cache_file, &st_cf) == 0);
    if (has_cache_arg && !cache_exists && errno != ENOENT) {
      cerr << "table cache error: cannot inspect --table path " << cache_file << "\n";
      return false;
    }

    if (cache_exists) {
      const off_t expected_bytes = off_t(4 * sizeof(uint64_t) + N * sizeof(TableEntry));
      if (!S_ISREG(st_cf.st_mode) || st_cf.st_size != expected_bytes) {
        cerr << "table cache error: invalid or wrong-size --table file " << cache_file << "\n";
        return false;
      }
      FILE *f = fopen(cache_file, "rb");
      if (!f) {
        cerr << "table cache error: cannot open --table file " << cache_file << "\n";
        return false;
      }
      uint64_t hdr[4] = {0, 0, 0, 0};
      bool ok_read = (fread(hdr, sizeof(uint64_t), 4, f) == 4) &&
                     (hdr[0] == kMagicV2) && (hdr[1] == uint64_t(m)) && (hdr[2] == N) &&
                     (fread(T, sizeof(TableEntry), N, f) == N);
      fclose(f);
      if (!ok_read || hdr[3] != compute_table_checksum(m, N, T)) {
        cerr << "table cache error: header or checksum mismatch in --table file " << cache_file << "\n";
        return false;
      }
      // Verify STRICT sort order (rejecting duplicates), bijective ordinal coverage across all N words of length <= m,
      // and exact HWW keys via prefix-sharing parallel DFS (~10x faster than per-row scratch recollection at m >= 10)!
      uint32_t *ord_to_row = (uint32_t *)malloc(N * sizeof(uint32_t));
      if (!ord_to_row) std::abort();
      memset(ord_to_row, 0xFF, N * sizeof(uint32_t));

      atomic<bool> rows_valid{true};
      atomic<U> next_chunk{0};
      constexpr U kChunk = 4096;
      vector<thread> vpool;
      for (int tid = 0; tid < max(1, n_threads); ++tid) {
        vpool.emplace_back([&]() {
          while (rows_valid.load(memory_order_relaxed)) {
            U lo_i = next_chunk.fetch_add(kChunk, memory_order_relaxed);
            if (lo_i >= N) break;
            U hi_i = min(N, lo_i + kChunk);
            for (U i = lo_i; i < hi_i; ++i) {
              if (i > 0 && (T[i].h < T[i - 1].h || (T[i].h == T[i - 1].h && T[i].hw <= T[i - 1].hw))) {
                rows_valid.store(false, memory_order_relaxed);
                break;
              }
              U packed = T[i].hw & ((1ULL << 48) - 1);
              U ord = 0;
              if (!packedToOrdinal(packed, m, ord) || ord >= N) {
                rows_valid.store(false, memory_order_relaxed);
                break;
              }
              if (__atomic_exchange_n(&ord_to_row[ord], uint32_t(i), __ATOMIC_RELAXED) != 0xFFFFFFFFU) {
                rows_valid.store(false, memory_order_relaxed);
                break;
              }
            }
          }
        });
      }
      for (auto &th : vpool) th.join();

      if (rows_valid.load()) {
        V v0 = {};
        U lo0, hi0;
        keyOf(v0, lo0, hi0);
        uint32_t r0 = ord_to_row[0];
        if (r0 >= N || T[r0].h != mix64(lo0) || T[r0].hw != (hi0 << 48)) {
          rows_valid.store(false, memory_order_relaxed);
        }
        for (int g = 0; g < 2 && rows_valid.load(memory_order_relaxed); ++g) {
          V v = {};
          uint8_t s[16];
          for (int e = 0; e < 4; ++e) {
            col.mul_gen(v, g + 1);
            s[0] = uint8_t((g << 2) | e);
            dfs_verify(col, v, s, 1, min(m, 2), ord_to_row, rows_valid);
          }
        }
        if (m >= 3 && rows_valid.load()) {
          atomic<int> next_t{0};
          vector<thread> dpool;
          for (int tid = 0; tid < max(1, n_threads); ++tid) {
            dpool.emplace_back([&]() {
              while (rows_valid.load(memory_order_relaxed)) {
                int t = next_t.fetch_add(1, memory_order_relaxed);
                if (t >= 128) break;
                int g = t >> 6, e1 = (t >> 4) & 3, e2 = (t >> 2) & 3, e3 = t & 3;
                uint8_t s[16] = {uint8_t((g << 2) | e1), uint8_t(((1 - g) << 2) | e2), uint8_t((g << 2) | e3)};
                V v = {};
                for (int j = 0; j < 3; ++j) mulSyl(col, v, s[j]);
                dfs_verify(col, v, s, 3, m, ord_to_row, rows_valid);
              }
            });
          }
          for (auto &th : dpool) th.join();
        }
      }
      free(ord_to_row);
      if (!rows_valid.load()) {
        cerr << "table cache error: HWW key/payload/completeness integrity check failed in --table file " << cache_file << "\n";
        return false;
      }
    } else {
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
      if (has_cache_arg) {
        uint64_t hdr_out[4] = {kMagicV2, uint64_t(m), N, compute_table_checksum(m, N, T)};
        string tmp_tmpl = string(cache_file) + ".tmp.XXXXXX";
        vector<char> tbuf(tmp_tmpl.begin(), tmp_tmpl.end());
        tbuf.push_back('\0');
        int fd = ::mkstemp(tbuf.data());
        if (fd < 0) {
          cerr << "table cache error: cannot create temp file for --table " << cache_file << "\n";
          return false;
        }
        ::fchmod(fd, 0644);
        auto write_all = [&](const void *ptr, size_t nbytes) -> bool {
          const char *p = static_cast<const char *>(ptr);
          size_t off = 0;
          while (off < nbytes) {
            ssize_t wr = ::write(fd, p + off, nbytes - off);
            if (wr <= 0) {
              if (wr < 0 && errno == EINTR) continue;
              return false;
            }
            off += size_t(wr);
          }
          return true;
        };
        bool ok_w = write_all(hdr_out, sizeof(hdr_out)) && write_all(T, N * sizeof(TableEntry));
        if (::close(fd) != 0) ok_w = false;
        if (!ok_w || std::rename(tbuf.data(), cache_file) != 0) {
          ::unlink(tbuf.data());
          cerr << "table cache error: failed writing --table file " << cache_file << "\n";
          return false;
        }
      }
    }

    IDX = (uint32_t *)calloc((1ULL << IB) + 1, sizeof(uint32_t));
    for (U i = 0; i < N; ++i) IDX[(T[i].h >> (64 - IB)) + 1]++;
    for (U i = 0; i < (1ULL << IB); ++i) IDX[i + 1] += IDX[i];
    return true;
  }

  template <class F>
  inline void lookup_maxlen(const hww34::Collector &col, const V &v, int maxlen, F f) const {
    if (maxlen < 0) return;
    U lo, hi;
    keyOf(v, lo, hi);
    U h = mix64(lo);
    uint32_t a = IDX[h >> (64 - IB)], b = IDX[(h >> (64 - IB)) + 1];
    for (uint32_t i = a; i < b; ++i) {
      if (T[i].h == h && (T[i].hw >> 48) == hi) {
        U packed = T[i].hw & ((1ULL << 48) - 1);
        if (int(packed & 15) <= maxlen) {
          bool wf = false;
          if (recollect_packed(col, packed, m, wf) == v && wf) f(packed);
        }
      }
    }
  }
};

static string sylsToF2(const W &u) {
  string out;
  for (int c : u) {
    int g = G(c), e = Ex(c);
    if (e <= 2) out.append(size_t(e), g == 0 ? 'a' : 'b');
    else out.append(size_t(5 - e), g == 0 ? 'A' : 'B');
  }
  return out.empty() ? "aA" : out;
}

struct Succ {
  string s;
  char tag; // 'P', 'A', or 'T'
  string witness;
};

struct ExpandConfig {
  bool allow_T = false;
  bool exact_P = false;
  int cap = 40;
  const hww34::Collector *col = nullptr;
  const HWWLookupTable *tab = nullptr;
};

// Return the accepted edge so P witnesses need formatting only once per distinct successor.
static Succ *emit_succ(const W &lin, char tag, int cap, vector<Succ> &out,
                       unordered_map<string, char> &seen, const string &witness = "") {
  W c = cyc(lin);
  if (int(c.size()) > cap) return nullptr;
  string s = canon(c);
  auto it = seen.find(s);
  if (it == seen.end()) {
    seen.emplace(s, tag);
    out.push_back({std::move(s), tag, witness});
    return &out.back();
  } else if (it->second == 'T' && tag != 'T') {
    // Promote conditional 'T' edge to unconditional 'P'/'A' edge within the same expansion!
    it->second = tag;
    for (auto &x : out)
      if (x.s == s) {
        x.tag = tag;
        x.witness = witness;
        return &x;
      }
  }
  return nullptr;
}

static void mitm_T(const ExpandConfig &cfg, const V &v, W &A, int max_depth, int max_up_len,
                   const W &u, const W &rest, vector<Succ> &out, unordered_map<string, char> &seen) {
  if (!A.empty()) {
    int rem_cap = max_up_len - int(A.size());
    if (rem_cap >= 0) {
      W C;
      cfg.tab->lookup_maxlen(*cfg.col, v, min(rem_cap, cfg.tab->m), [&](U p) {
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

// A cheap necessary test before constructing a prefix fifth. Adapt the
// two-junction overlap argument in burnside-frontier's SyllableBridgeAndDecagonAudit
// to odd, stemmed roots and partial last syllables (codex-2f29).
//
// U = rot[0:p-1] followed by last. Cancel its first inverse copy exactly:
// U^-5 rot = U^-4 R,  R = (last^-1 rot[p-1]) rot[p:].
// The first parenthesis vanishes for an ordinary prefix.
static bool skip_prefix(const W &rot, int p, int last, int cap) {
  const int n = int(rot.size());
  auto u = [&](int j) { return j == p - 1 ? last : int(rot[j]); };
  const bool partial = last != rot[p - 1];
  const int rem = n - p + int(partial);

  // Strip t inverse outer pairs. An odd core merges its two end
  // syllables between copies. A one-syllable core has trivial fifth.
  int t = 0;
  if (p & 1)
    while (t < p / 2 && Ex(rot[t]) + Ex(u(p - 1 - t)) == 5) ++t;
  const int d = p - 2 * t - (p & 1);
  if (!d) return p > 1; // p=1 already visits the unchanged state.

  // |U^-4| = p + 3d. Its first and last h = t + d syllables agree
  // with U^-1, stopping just before the first merge for an odd root.
  // For an odd ordinary prefix both joins alternate.
  const int total = p + 3 * d + rem;
  if ((p & 1) && !partial) return total > cap;
  if (rem == 0) return total > cap; // p=n is even, U^-4 is cyclically reduced.
  if (total <= cap + 2 || rem < 2) return false;

  // Count whole cancellations at the two joins. If either comparison
  // exhausts the known part of U^-4, or R could fold down to one syllable,
  // use the full reducer. In particular there is NO root length cutoff.
  const int h = t + d;
  auto r = [&](int j) {
    if (partial && !j) return mk(G(last), (Ex(rot[p - 1]) + 5 - Ex(last)) % 5);
    return int(rot[n - rem + j]);
  };
  int left = 0, right = 0;
  while (left < h && left < rem - 1 && u(left) == r(left)) ++left;
  if (left == h || left == rem - 1) return false;
  while (right < h && left + right < rem - 1 && u(p - 1 - right) == r(rem - 1 - right)) ++right;
  if (right == h || left + right == rem - 1) return false;

  // Both pieces retain at least two syllables (p + 3d > 2h).
  // After these mismatches each join can only merge one pair, once.
  return total - 2 * (left + right) - 2 > cap;
}

static void expand_state(const string &st, const ExpandConfig &cfg, vector<Succ> &out) {
  out.clear();
  unordered_map<string, char> seen;
  seen.emplace(st, 'S');
  W w = fromDigits(st);
  const int n = int(w.size());
  if (n == 0) return;

  // 1. Unconditional P-moves FIRST (so clean edges never lose to T!)
  // Evaluate ALL literal prefix lengths p = 1..n across every rotation without length-cutoff assumptions
  // (since post-multiplication cyclic reduction can cascade arbitrarily far past the 2-endpoint bound).
  struct PrePower {
    W p5;
    string f2_root;
  };
  static const vector<PrePower> kShortPowers2 = []() {
    vector<PrePower> res;
    for (int g0 = 0; g0 < 2; ++g0)
      for (int e1 = 1; e1 <= 4; ++e1)
        for (int e2 = 1; e2 <= 4; ++e2) {
          W rt = {uint8_t(mk(g0, e1)), uint8_t(mk(1 - g0, e2))};
          W s;
          for (int r = 0; r < 5; ++r) { linPush(s, rt[0]); linPush(s, rt[1]); }
          res.push_back({std::move(s), sylsToF2(rt)});
        }
    return res;
  }();
  static const vector<PrePower> kShortPowers3 = []() {
    vector<PrePower> res;
    for (int g0 = 0; g0 < 2; ++g0)
      for (int e1 = 1; e1 <= 4; ++e1)
        for (int e2 = 1; e2 <= 4; ++e2)
          for (int e3 = 1; e3 <= 4; ++e3) {
            if ((e1 + e3) % 5 == 0) continue; // g0^e1 (1-g0)^5e2 g0^-e1 == 1
            W rt = {uint8_t(mk(g0, e1)), uint8_t(mk(1 - g0, e2)), uint8_t(mk(g0, e3))};
            W s;
            for (int r = 0; r < 5; ++r)
              for (int c : rt) linPush(s, c);
            res.push_back({std::move(s), sylsToF2(rt)});
          }
    return res;
  }();

  for (int i = 0; i < n; ++i) {
    W rot(n);
    for (int j = 0; j < n; ++j) rot[j] = w[(i + j) % n];

    auto try_prefix = [&](int p, int last) {
      if (skip_prefix(rot, p, last, cfg.cap)) return;
      W u(rot.begin(), rot.begin() + p);
      u.back() = uint8_t(last);
      W ui = invw(u);
      W s;
      s.reserve(4 * p + n);
      for (int r = 0; r < 5; ++r)
        for (int c : ui) linPush(s, c);
      for (int c : rot) linPush(s, c);
      if (auto *edge = emit_succ(s, 'P', cfg.cap, out, seen))
        edge->witness = "rot=" + to_string(i) + " mult=(" + sylsToF2(ui) + ")^5";
    };
    // All p=1 moves give the same canonical parent. Keep the first in
    // case the incoming digit string was not yet canonical.
    for (int p = i ? 2 : 1; p <= n; ++p) {
      const int last = rot[p - 1];
      try_prefix(p, last);
      if (cfg.exact_P && p >= 2)
        for (int e = 1; e <= 4; ++e)
          if (e != Ex(last)) try_prefix(p, mk(G(last), e));
    }

    // In --exact-p mode, also test all 2-syllable and 3-syllable (1-syllable stemmed, e.g. (b^2 a^3 b^2)^5) fifth powers
    if (cfg.exact_P) {
      int slack = cfg.cap - n;
      auto try_short = [&](const PrePower &pp) {
        // With no whole cancellation at either join at most two syllables
        // can be saved. Both pieces have length at least two.
        auto cancel = [](int a, int b) { return G(a) == G(b) && Ex(a) + Ex(b) == 5; };
        if (int(pp.p5.size()) - 2 > slack && !cancel(pp.p5.back(), rot.front()) &&
            !cancel(rot.back(), pp.p5.front())) return;
        W s = pp.p5;
        for (int c : rot) linPush(s, c);
        if (auto *edge = emit_succ(s, 'P', cfg.cap, out, seen))
          edge->witness = "rot=" + to_string(i) + " mult=(" + pp.f2_root + ")^5";
      };
      for (const auto &pp : kShortPowers2) try_short(pp);
      if (slack >= 6)
        for (const auto &pp : kShortPowers3) try_short(pp);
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
          string aw = "g=" + to_string(g_move) + " pre=" + to_string(pre) + " b=" + to_string(b) + " bal=" + to_string(bal);
          emit_succ(s, 'A', cfg.cap, out, seen, aw);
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
      // The short-law hypothesis bounds the SUM, so the input window
      // can exceed 17 when the replacement is shorter (even empty).
      u.reserve(34);
      for (int L = 1; L <= min(34, n - 1); ++L) {
        int c = w[(i + L - 1) % n];
        mulSyl(*cfg.col, v, c);
        u.push_back(uint8_t(c));

        // A full boundary cancellation is covered by moving that syllable
        // from the replacement to the input window, preserving the sum and
        // HWW equality. At n > 34 we cannot run out of input. Once no
        // endpoint cancels fully, at most two partial merges remain.
        int max_up = min(34 - L, L + slack + 2);
        if (max_up < 0) continue;

        W rest;
        rest.reserve(n - L);
        for (int j = L; j < n; ++j) rest.push_back(w[(i + j) % n]);

        W up;
        cfg.tab->lookup_maxlen(*cfg.col, v, min(max_up, cfg.tab->m), [&](U p) {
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
struct NodeMeta {
  string s;
  uint32_t par;
  char tag;
  bool clean_uncond;
  string witness;
};
#include "c5_checkpoint.hpp"

constexpr const char *version = "c5bfs-v4";
int main(int argc, char **argv) try {
  string mode = "unconditional";
  int m = 10;
  int threads = int(std::max(1U, std::thread::hardware_concurrency()));
  string jobs_path = "";
  string table_path = "";
  string telemetry_path = "";
  string emit_cert_path = "";
  string journal_path;
  bool resume = false;
  int checkpoint_every = 4096, pause_after = 0;
  bool exact_p = false;

  unordered_set<string> seen_flags;
  for (int i = 1; i < argc; ++i) {
    string arg = argv[i];
    if (!seen_flags.insert(arg).second) {
      cerr << "input error: duplicate CLI option " << arg << "\n";
      return 2;
    }
    if (arg == "--version") {
      printf("%s\n", version);
      return 0;
    } else if (arg == "--mode" && i + 1 < argc) mode = argv[++i];
    else if (arg == "--m" && i + 1 < argc) m = solver_cli::positive_int(arg, argv[++i]);
    else if (arg == "--threads" && i + 1 < argc) threads = solver_cli::positive_int(arg, argv[++i]);
    else if (arg == "--jobs" && i + 1 < argc) jobs_path = argv[++i];
    else if (arg == "--table" && i + 1 < argc) table_path = argv[++i];
    else if (arg == "--telemetry" && i + 1 < argc) telemetry_path = argv[++i];
    else if (arg == "--emit-cert" && i + 1 < argc) emit_cert_path = argv[++i];
    else if ((arg == "--checkpoint" || arg == "--resume") && i + 1 < argc) {
      if (!journal_path.empty() || !argv[i+1][0]) solver_cli::bad_value(arg);
      resume = arg == "--resume";
      journal_path = argv[++i];
    }
    else if (arg == "--checkpoint-every" && i + 1 < argc)
      checkpoint_every = solver_cli::positive_int(arg, argv[++i]);
    else if (arg == "--pause-after" && i + 1 < argc)
      pause_after = solver_cli::positive_int(arg, argv[++i]);
    else if (arg == "--exact-p") exact_p = true;
    else {
      cerr << "input error: unknown or incomplete CLI argument: " << arg << "\n";
      return 2;
    }
  }

  if (jobs_path.empty() || (mode != "unconditional" && mode != "conditional")) {
    cerr << "Usage: ./c5bfs --mode <unconditional|conditional> --jobs <file> [--m 5..14] [--threads N]\n";
    return 2;
  }
  const bool allow_T = (mode == "conditional");
  if (journal_path.empty() && (pause_after || seen_flags.count("--checkpoint-every")))
    throw runtime_error("checkpoint: timing options need --checkpoint or --resume");
  if (!journal_path.empty()) {
    if (allow_T || !table_path.empty()) throw runtime_error("checkpoint: unconditional mode only");
    c5_io::check_paths(journal_path, jobs_path, emit_cert_path, telemetry_path);
  }
  if (allow_T && (m < 5 || m > 14)) {
    cerr << "Invalid --m (expected 5..14)\n";
    return 2;
  }

  // Validate ALL active file roles (--jobs, --table, --telemetry, --emit-cert) BEFORE reading or opening any output!
  {
    namespace fs = std::filesystem;
    auto norm_path = [](const string &p) -> fs::path {
      std::error_code ec;
      fs::path np = fs::weakly_canonical(fs::path(p), ec);
      if (ec) np = fs::absolute(fs::path(p), ec).lexically_normal();
      return np;
    };

    // 1. Validate every requested output destination's parent directory and existing file type via lstat
    const pair<const char *, string> out_roles[] = {
        {"--table", table_path},
        {"--telemetry", telemetry_path},
        {"--emit-cert", emit_cert_path},
    };
    for (const auto &kv : out_roles) {
      const char *flag = kv.first;
      const string &p = kv.second;
      if (p.empty()) continue;
      fs::path fp(p);
      fs::path parent = fp.has_parent_path() ? fp.parent_path() : fs::path(".");
      if (parent.empty()) parent = fs::path(".");
      std::error_code ec_p;
      if (!fs::is_directory(parent, ec_p) || ec_p) {
        cerr << "output error: missing parent directory for " << flag << " (" << p << ")\n";
        return 2;
      }
      struct stat st_d {};
      bool exists = (::lstat(p.c_str(), &st_d) == 0);
      if (!exists && errno != ENOENT) {
        cerr << "output error: cannot inspect " << flag << " destination " << p << "\n";
        return 2;
      }
      if (exists && !S_ISREG(st_d.st_mode)) {
        cerr << "output error: " << flag << " destination must be a regular file (not directory/symlink/special): "
             << p << "\n";
        return 2;
      }
    }

    // 2. Reject any pairwise path or inode alias across all active file roles (even when --emit-cert is omitted!)
    vector<pair<const char *, string>> active_roles;
    active_roles.emplace_back("--jobs", jobs_path);
    if (!table_path.empty()) active_roles.emplace_back("--table", table_path);
    if (!telemetry_path.empty()) active_roles.emplace_back("--telemetry", telemetry_path);
    if (!emit_cert_path.empty()) active_roles.emplace_back("--emit-cert", emit_cert_path);

    for (size_t i = 0; i < active_roles.size(); ++i) {
      fs::path ni = norm_path(active_roles[i].second);
      struct stat sti_s {}, sti_l {};
      bool ok_si = (::stat(active_roles[i].second.c_str(), &sti_s) == 0);
      bool ok_li = (::lstat(active_roles[i].second.c_str(), &sti_l) == 0);
      for (size_t j = i + 1; j < active_roles.size(); ++j) {
        fs::path nj = norm_path(active_roles[j].second);
        if (ni == nj) {
          cerr << "input error: " << active_roles[i].first << " aliases " << active_roles[j].first
               << " (" << active_roles[j].second << ")\n";
          return 2;
        }
        struct stat stj_s {}, stj_l {};
        bool ok_sj = (::stat(active_roles[j].second.c_str(), &stj_s) == 0);
        bool ok_lj = (::lstat(active_roles[j].second.c_str(), &stj_l) == 0);
        if ((ok_si && ok_sj && sti_s.st_dev == stj_s.st_dev && sti_s.st_ino == stj_s.st_ino) ||
            (ok_li && ok_lj && sti_l.st_dev == stj_l.st_dev && sti_l.st_ino == stj_l.st_ino)) {
          cerr << "input error: " << active_roles[i].first << " and " << active_roles[j].first
               << " refer to the same inode\n";
          return 2;
        }
        if (!ok_si && !ok_sj && !ok_li && !ok_lj) {
          int pfd = ::open(active_roles[i].second.c_str(), O_WRONLY | O_CREAT | O_EXCL, 0600);
          if (pfd >= 0) {
            ::close(pfd);
            struct stat st_ci {};
            bool ci_alias = (::lstat(active_roles[j].second.c_str(), &st_ci) == 0);
            ::unlink(active_roles[i].second.c_str());
            if (ci_alias) {
              cerr << "input error: " << active_roles[i].first << " aliases " << active_roles[j].first
                   << " on case-insensitive filesystem\n";
              return 2;
            }
          }
        }
      }
    }
  }

  // Validate the ENTIRE job file before doing expensive collector/table initialization!
  struct JobSpec {
    string name;
    int cap;
    long maxStates;
    string word;
  };
  vector<JobSpec> jobList;
  {
    ifstream in(jobs_path);
    if (!in) {
      cerr << "input error: cannot open " << jobs_path << "\n";
      return 2;
    }
    auto parse_num = [](const string &t, long lo, long hi, long &out) {
      if (t.empty() || t.size() > 12) return false;
      for (char c : t)
        if (!isdigit(static_cast<unsigned char>(c))) return false;
      out = stol(t);
      return lo <= out && out <= hi;
    };
    string line;
    int ln = 0;
    while (getline(in, line)) {
      ++ln;
      istringstream ss(line);
      vector<string> tok;
      string t;
      while (ss >> t) tok.push_back(t);
      if (tok.empty()) continue;
      long c = 0, ms = 0;
      if (tok.size() != 4 || !parse_num(tok[1], 2, 10000, c) ||
          !parse_num(tok[2], 1, 4000000000L, ms) || !validWord(tok[3])) {
        cerr << "input error in " << jobs_path << " line " << ln
             << ": need `name cap maxstates word`, cap 2..10000, maxstates >= 1, "
             << "word in one alphabet (abAB, xyXY or digits 1-4)\n";
        return 2;
      }
      jobList.push_back({tok[0], int(c), ms, tok[3]});
    }
    if (jobList.empty()) {
      cerr << "input error: no job in " << jobs_path << "\n";
      return 2;
    }
  }

  if (!journal_path.empty() && jobList.size() != 1)
    throw runtime_error("checkpoint: requires a single job");

  if (!emit_cert_path.empty()) {
    if (jobList.size() != 1) {
      cerr << "input error: --emit-cert requires a single-job input file (got "
           << jobList.size() << " jobs)\n";
      return 2;
    }
    namespace fs = std::filesystem;
    std::error_code ec_em;
    fs::path em_norm = fs::weakly_canonical(fs::path(emit_cert_path), ec_em);
    if (ec_em) em_norm = fs::absolute(fs::path(emit_cert_path), ec_em).lexically_normal();

    struct stat st_em {};
    bool em_exists = (::lstat(emit_cert_path.c_str(), &st_em) == 0);
    if (!em_exists && errno != ENOENT) {
      cerr << "output error: cannot inspect --emit-cert destination " << emit_cert_path << "\n";
      return 2;
    }
    if (em_exists && !S_ISREG(st_em.st_mode)) {
      cerr << "output error: --emit-cert destination must be a regular file (not a directory/symlink/special): "
           << emit_cert_path << "\n";
      return 2;
    }

    auto aliases_dest = [&](const string &other_p, const char *flag_name) -> bool {
      if (other_p.empty()) return false;
      std::error_code ec_o;
      fs::path o_norm = fs::weakly_canonical(fs::path(other_p), ec_o);
      if (ec_o) o_norm = fs::absolute(fs::path(other_p), ec_o).lexically_normal();
      if (em_norm == o_norm) {
        cerr << "input error: --emit-cert destination aliases " << flag_name << " (" << other_p << ")\n";
        return true;
      }
      struct stat st_o {};
      if (em_exists && ::stat(other_p.c_str(), &st_o) == 0 &&
          st_em.st_dev == st_o.st_dev && st_em.st_ino == st_o.st_ino) {
        cerr << "input error: --emit-cert destination refers to the same inode as " << flag_name << "\n";
        return true;
      }
      return false;
    };
    if (aliases_dest(jobs_path, "--jobs") || aliases_dest(telemetry_path, "--telemetry") ||
        aliases_dest(table_path, "--table")) {
      return 2;
    }

    // Purge any stale regular certificate file BEFORE running so LIMIT/EXHAUSTED/NOT-IN-K never leaves old proofs!
    if (em_exists && !journal_path.empty())
      throw runtime_error("checkpoint: certificate destination already exists");
    if (em_exists) {
      if (::unlink(emit_cert_path.c_str()) != 0) {
        cerr << "output error: cannot unlink stale --emit-cert file " << emit_cert_path << "\n";
        return 2;
      }
    }

    string probe_tmpl = emit_cert_path + ".tmp.XXXXXX";
    vector<char> tmpl_buf(probe_tmpl.begin(), probe_tmpl.end());
    tmpl_buf.push_back('\0');
    int pfd = ::mkstemp(tmpl_buf.data());
    if (pfd < 0) {
      cerr << "output error: cannot create exclusive temp file for --emit-cert " << emit_cert_path << "\n";
      return 2;
    }
    int cr = ::close(pfd);
    int ur = ::unlink(tmpl_buf.data());
    if (cr != 0 || ur != 0) {
      cerr << "output error: failed temp-file probe for --emit-cert " << emit_cert_path << "\n";
      return 2;
    }
  }

  hww34::Collector col;
  col.init(min(threads, 8));

  HWWLookupTable tab;
  if (allow_T) {
    if (!tab.build(col, m, threads, table_path.empty() ? nullptr : table_path.c_str())) {
      return 2;
    }
  }

  for (const auto &job : jobList) {
    const string &name = job.name;
    const int cap = job.cap;
    const long maxStates = job.maxStates;
    const string &word = job.word;
    const string signature = string(version) + " " + mode + " " + to_string(threads) + " " +
                             to_string(exact_p) + " " + name + " " + to_string(cap) + " " + word;
    c5_io::Journal journal(journal_path, resume, signature, maxStates, threads, cap);
    uint32_t resume_expanded = 0, resume_states = 0;
    double prior_seconds = 0;
    auto t0 = chrono::steady_clock::now();
    auto runtime = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    auto report = [&](const string &state, int front, size_t count, long expanded) {
      if (telemetry_path.empty()) return;
      ostringstream tf;
      const double dt = runtime();
      tf << "{\"job\":" << solver_cli::json_string(name) << ",\"engine\":\"c5bfs\",\"mode\":\"" << mode
         << "\",\"front_len\":" << front << ",\"cap\":" << cap << ",\"states\":" << count
         << ",\"expanded\":" << expanded << ",\"status\":\"" << state
         << "\",\"elapsed_s\":" << dt;
      if (journal.enabled())
        tf << ",\"resume_expanded\":" << resume_expanded << ",\"resume_states\":" << resume_states
           << ",\"checkpoint_expanded\":" << journal.committed << ",\"search_elapsed_s\":" << prior_seconds + dt;
      tf << "}\n";
      if (journal.enabled()) return journal.report(telemetry_path, tf.str());
      ofstream log(telemetry_path, ios::app);
      log << tf.str();
      log.close();
      if (!log) throw runtime_error("output error: cannot write --telemetry " + telemetry_path);
    };
    W w0 = parseWord(word);
    V v0 = {};
    for (int c : w0) mulSyl(col, v0, c);
    if (v0 != V{}) {
      if (resume) throw runtime_error("checkpoint: target outside kernel");
      report("NOT-IN-K", int(w0.size()), 0, 0);
      printf("RESULT %s mode=%s NOT-IN-K\n", name.c_str(), mode.c_str());
      fflush(stdout);
      continue;
    }

    string s0 = canon(w0);
    int n0 = int(s0.size());
    if (n0 > cap) {
      if (resume) throw runtime_error("checkpoint: target above cap");
      report("START-ABOVE-CAP", n0, 1, 0);
      printf("RESULT %s mode=%s canon=%s start=%d cap=%d START-ABOVE-CAP states=1 expanded=0 time=0.0s\n",
             name.c_str(), mode.c_str(), s0.c_str(), n0, cap);
      fflush(stdout);
      continue;
    }

    vector<NodeMeta> nodes;
    unordered_map<string, uint32_t> idx;
    vector<deque<uint32_t>> bucket(cap + 1);

    nodes.push_back({s0, 0, 'S', true, ""});
    idx[s0] = 0;

    long found = -1;
    bool found_external_term = false;
    NodeMeta external_term{};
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

    int last_front = n0;
    journal.start(resume, nodes, idx, bucket, last_front);
    if (resume) {
      prior_seconds = journal.seconds;
      resume_expanded = journal.committed;
      resume_states = uint32_t(nodes.size());
      if (pause_after && uint32_t(pause_after) <= resume_expanded)
        throw runtime_error("checkpoint: pause threshold already reached");
    }
    long expanded = journal.committed;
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
      last_front = L;
      const long before_batch = expanded;
      const size_t before_nodes = nodes.size();
      const double before_seconds = journal.enabled() ? prior_seconds + runtime() : 0;
      size_t batch_lim = 8 * size_t(threads);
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

      long best_cond_short = -1;
      string best_cond_status = "";
      bool hit_state_limit = false;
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
              nodes[eid].witness = x.witness;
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

          int l = int(x.s.size());
          if (l == 0 && long(nodes.size()) >= maxStates) {
            found_external_term = true;
            external_term = {x.s, pid, x.tag, step_clean, x.witness};
            found = pid;
            status = step_clean ? "SUCCESS-UNCONDITIONAL" : "SUCCESS-CONDITIONAL-T";
            break;
          }
          if (long(nodes.size()) >= maxStates) {
            hit_state_limit = true;
            continue;
          }

          uint32_t nid = uint32_t(nodes.size());
          idx[x.s] = nid;
          // A checkpointable search regenerates witnesses on its winning
          // path. Avoid holding millions of unused witness strings in RAM.
          if (journal.enabled()) nodes.push_back({x.s, pid, '?', true, ""});
          else nodes.push_back({x.s, pid, x.tag, step_clean, x.witness});

          if (l == 0) {
            found = nid;
            status = step_clean ? "SUCCESS-UNCONDITIONAL" : "SUCCESS-CONDITIONAL-T";
            break;
          }
          if (allow_T && l <= 34) {
            // Defer <=34 conditional stop across the ENTIRE parallel batch so any l==0 collapse wins!
            if (best_cond_short < 0 || (step_clean && best_cond_status != "SUCCESS-CONDITIONAL-SHORT")) {
              best_cond_short = nid;
              best_cond_status = step_clean ? "SUCCESS-CONDITIONAL-SHORT" : "SUCCESS-CONDITIONAL-T";
            }
            continue;
          }
          bucket[l].push_back(nid);
        }
      }
      if (found < 0 && best_cond_short >= 0) {
        found = best_cond_short;
        status = best_cond_status;
      } else if (found < 0 && hit_state_limit) {
        // Some successors were dropped. Replay this entire batch if the
        // operator later raises the limit, including its already-seen prefix.
        journal.save(nodes, before_nodes, before_batch, before_seconds);
        status = "LIMIT";
        break;
      }

      if (found < 0 && journal.enabled()) {
        bool pause = pause_after && expanded >= pause_after &&
                     size_t(expanded) < nodes.size() && nodes.size() < size_t(maxStates);
        if (pause || expanded - journal.committed >= checkpoint_every ||
            nodes.size() == size_t(maxStates) || size_t(expanded) == nodes.size())
          journal.save(nodes, nodes.size(), expanded, prior_seconds + runtime());
        if (pause) {
          report("PAUSED", L, nodes.size(), expanded);
          printf("RESULT %s mode=%s PAUSED states=%zu expanded=%ld\n",
                 name.c_str(), mode.c_str(), nodes.size(), expanded);
          return 3;
        }
      }

      if (found < 0 && expanded / 256 > before_batch / 256)
        report("RUNNING", L, nodes.size(), expanded);
    }

    vector<NodeMeta> path_nodes;
    if (found >= 0) {
      if (found_external_term) path_nodes.push_back(external_term);
      for (uint32_t x = uint32_t(found);; x = nodes[x].par) {
        path_nodes.push_back(nodes[x]);
        c5_io::recover(path_nodes.back(), nodes, cfg);
        if (x == 0) break;
      }
      reverse(path_nodes.begin(), path_nodes.end());
      if (!emit_cert_path.empty() && status == "SUCCESS-UNCONDITIONAL") {
        string tmp_tmpl = emit_cert_path + ".tmp.XXXXXX";
        vector<char> tbuf(tmp_tmpl.begin(), tmp_tmpl.end());
        tbuf.push_back('\0');
        int fd = ::mkstemp(tbuf.data());
        if (fd < 0) {
          cerr << "output error: failed to create exclusive temp cert near " << emit_cert_path << "\n";
          return 2;
        }
        ::fchmod(fd, 0644);
        ostringstream cert_ss;
        cert_ss << "MODE: C5BFS\n";
        cert_ss << "C5Start (len " << path_nodes[0].s.size() << "): " << path_nodes[0].s << "\n";
        for (size_t pi = 1; pi < path_nodes.size(); ++pi) {
          const auto &nd = path_nodes[pi];
          cert_ss << "  C5Turn " << pi << ": " << nd.tag << " " << nd.witness
                  << " -> len " << nd.s.size() << " canon=" << nd.s << "\n";
        }
        const string payload = cert_ss.str();
        size_t off = 0;
        bool ok_write = true;
        while (off < payload.size()) {
          ssize_t wr = ::write(fd, payload.data() + off, payload.size() - off);
          if (wr <= 0) {
            if (wr < 0 && errno == EINTR) continue;
            ok_write = false;
            break;
          }
          off += size_t(wr);
        }
        if (journal.enabled() && ::fsync(fd) != 0) ok_write = false;
        if (::close(fd) != 0) ok_write = false;
        // A second attempt can finish after the initial destination check.
        // link() publishes a complete file without replacing an earlier proof.
        if (!ok_write || (journal.enabled() ? ::link(tbuf.data(), emit_cert_path.c_str())
                                            : std::rename(tbuf.data(), emit_cert_path.c_str())) != 0) {
          ::unlink(tbuf.data());
          cerr << "output error: failed to finalize --emit-cert file " << emit_cert_path << "\n";
          return 2;
        }
        if (journal.enabled()) ::unlink(tbuf.data());
      }
    }
    report(status, last_front, nodes.size(), expanded);
    // A resumed path is provisional until its missing witnesses have
    // replayed and any requested proof has been published successfully.
    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("RESULT %s mode=%s canon=%s start=%d cap=%d %s states=%ld expanded=%ld time=%.2fs\n",
           name.c_str(), mode.c_str(), s0.c_str(), n0, cap, status.c_str(),
           long(nodes.size()), expanded, elapsed);
    if (found >= 0) {
      printf("  S [clean=%d len=%zu] %s\n", path_nodes[0].clean_uncond ? 1 : 0, path_nodes[0].s.size(),
             path_nodes[0].s.c_str());
      for (size_t pi = 1; pi < path_nodes.size(); ++pi) {
        const auto &nd = path_nodes[pi];
        printf("  %c [clean=%d len=%zu] %s | %s\n", nd.tag, nd.clean_uncond ? 1 : 0,
               nd.s.size(), nd.witness.c_str(), nd.s.c_str());
      }
    }
    fflush(stdout);
  }
  return 0;
} catch (const std::exception &error) {
  cerr << error.what() << "\n";
  return 2;
}
#endif // C5BFS_LIBRARY_ONLY
