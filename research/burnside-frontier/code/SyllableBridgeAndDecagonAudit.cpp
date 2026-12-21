// research/burnside-frontier/code/SyllableBridgeAndDecagonAudit.cpp
// gemini-6135, #199
//
// Self-contained C++17 (optional OpenMP) verifier for:
//   Part 0 & 0B: HWW R(2,5) & 33-root length/fifth-power audit (spanning in Central.mjs),
//                Z * C_5 Hall-Petresco & F_2 3-element cocycle identities for J_2,
//                degree-5 F_5<T,P,Q>/I^6 Magnus functional separating F(+-2) from <<F_3^5, F(+-1)>>,
//                and exhaustive 624-directive depth-4 1-spinal Aut(T_5) obstruction on L_16.
//   Part 1: Native C_5 * C_5 syllable-level all-rotation fifth-power bridge search
//           (complete single-step enumerator of distinct canonical successors under cyclically
//            reduced roots and whole-syllable cuts, unit-tested against brute force; calibrated on
//            J_1 -> 1; exhausting BOTH (cap = 46, up_steps <= 3) AND parameter-free unbounded-
//            oscillation (cap = 46, no up_steps limit) forward-reachable sets on all 6 open targets).
//   Part 2 & 2B: Partial Stallings F_5(v_0..v_4)-weighted transition table builder and independent
//                table verifier across all 2^6 = 64 two-syllable decagon extensions of G_2.
//   Part 3 & 4 (--deep / --part4): Filtered 1,341,504-bridge (from 5,033,088 raw m <= 8 pairs)
//                512-state capped tie-cascade screen (tracking drops, collapses, and clipped queues)
//                and cap = 48 unbounded-oscillation search.
//
// Build (serial, zero warnings):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror code/SyllableBridgeAndDecagonAudit.cpp -o /tmp/sba
// Build (OpenMP on Linux):
//   g++ -O3 -std=c++17 -fopenmp -Wall -Wextra -Werror code/SyllableBridgeAndDecagonAudit.cpp -o sba

#ifdef NDEBUG
#undef NDEBUG
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <mutex>
#include <queue>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

#include "../../burnside-infinity/positive/Checks/HWW.hpp"

using namespace std;

// ============================================================================
// Basic F_2 and HWW R(2,5) utilities
// ============================================================================

static string inv_f2(const string& s) {
  string out(s.size(), ' ');
  for (size_t i = 0; i < s.size(); i++) {
    out[i] = char(s[s.size() - 1 - i] ^ 32);
  }
  return out;
}

static string red_f2(const string& s) {
  string st;
  st.reserve(s.size());
  for (char c : s) {
    if (!st.empty() && (st.back() ^ 32) == c) st.pop_back();
    else st.push_back(c);
  }
  return st;
}

static string pow_f2(const string& w, int n) {
  string out;
  if (n >= 0) {
    for (int i = 0; i < n; i++) out += w;
  } else {
    string iw = inv_f2(w);
    for (int i = 0; i < -n; i++) out += iw;
  }
  return out;
}

static V eval_hww_signed(const string& s) {
  V cur{};
  for (char c : s) {
    if (c == 'a') append(cur, 1);
    else if (c == 'A') {
      for (int r = 0; r < 4; r++) append(cur, 1);
    } else if (c == 'b') append(cur, 2);
    else if (c == 'B') {
      for (int r = 0; r < 4; r++) append(cur, 2);
    } else assert(false);
  }
  return cur;
}

static bool is_hww_one(const string& s) {
  V v = eval_hww_signed(s);
  for (int i = 1; i <= 34; i++) {
    if (v[i] != 0) return false;
  }
  return true;
}

// ============================================================================
// Part 1: Native C_5 * C_5 Alternating-Syllable Algebra & Bridge-and-Tie Search
// ============================================================================
// Every reduced element of C_5 * C_5 = <a | a^5 = 1> * <b | b^5 = 1> is uniquely
// represented by an alternating sequence of syllables:
//   byte = (factor << 3) | exp,   factor in {0 ('a'), 1 ('b')}, exp in {1, 2, 3, 4}.

static inline int syl_fac(unsigned char c) { return (c >> 3) & 1; }
static inline int syl_exp(unsigned char c) { return c & 7; }
static inline char make_syl(int f, int e) { return char((f << 3) | (e & 7)); }

static string to_syl(const string& s) {
  string out;
  out.reserve(s.size());
  for (char c : s) {
    int f = (c == 'a' || c == 'A') ? 0 : 1;
    int e = (c == 'a' || c == 'b') ? 1 : 4;
    if (!out.empty() && syl_fac(static_cast<unsigned char>(out.back())) == f) {
      int ne = (syl_exp(static_cast<unsigned char>(out.back())) + e) % 5;
      if (ne == 0) out.pop_back();
      else out.back() = make_syl(f, ne);
    } else {
      out.push_back(make_syl(f, e));
    }
  }
  return out;
}

static string from_syl(const string& w) {
  string out;
  out.reserve(w.size() * 2);
  for (unsigned char c : w) {
    int f = syl_fac(c), e = syl_exp(c);
    char pos = (f == 0) ? 'a' : 'b';
    char neg = (f == 0) ? 'A' : 'B';
    if (e == 1) out.push_back(pos);
    else if (e == 2) {
      out.push_back(pos);
      out.push_back(pos);
    } else if (e == 3) {
      out.push_back(neg);
      out.push_back(neg);
    } else if (e == 4) {
      out.push_back(neg);
    }
  }
  return out;
}

static string inv_syl(const string& w) {
  string out(w.size(), '\0');
  for (size_t i = 0; i < w.size(); i++) {
    unsigned char c = static_cast<unsigned char>(w[w.size() - 1 - i]);
    out[i] = make_syl(syl_fac(c), (5 - syl_exp(c)) % 5);
  }
  return out;
}

static string mul_syl(string a, const string& b) {
  for (unsigned char c : b) {
    if (!a.empty() && syl_fac(static_cast<unsigned char>(a.back())) == syl_fac(c)) {
      int ne = (syl_exp(static_cast<unsigned char>(a.back())) + syl_exp(c)) % 5;
      if (ne == 0) a.pop_back();
      else a.back() = make_syl(syl_fac(c), ne);
    } else {
      a.push_back(char(c));
    }
  }
  return a;
}

static string cyc_red_syl(string w) {
  size_t L = 0, R = w.size();
  while (R - L > 1 &&
         syl_fac(static_cast<unsigned char>(w[L])) ==
             syl_fac(static_cast<unsigned char>(w[R - 1]))) {
    int ne = (syl_exp(static_cast<unsigned char>(w[L])) +
              syl_exp(static_cast<unsigned char>(w[R - 1]))) %
             5;
    if (ne == 0) {
      L++;
      R--;
    } else {
      w[L] = make_syl(syl_fac(static_cast<unsigned char>(w[L])), ne);
      R--;
    }
  }
  return w.substr(L, R - L);
}

static int booth_min_syl(const string& s) {
  int n = int(s.size());
  if (n <= 1) return 0;
  string d = s + s;
  int i = 0, j = 1, k = 0;
  while (i < n && j < n && k < n) {
    unsigned char a = static_cast<unsigned char>(d[i + k]);
    unsigned char b = static_cast<unsigned char>(d[j + k]);
    if (a == b) {
      k++;
    } else if (a > b) {
      i += k + 1;
      if (i == j) i++;
      k = 0;
    } else {
      j += k + 1;
      if (i == j) j++;
      k = 0;
    }
  }
  return min(i, j);
}

static string canon_cyc_syl(const string& w_in) {
  string w = cyc_red_syl(w_in);
  if (w.empty()) return w;
  int p = booth_min_syl(w);
  return w.substr(p) + w.substr(0, p);
}

// Complete enumerator of all distinct canonical cyclic successors canon_cyc_syl(L^5 * rot_i(w))
// (returning collapse immediately if w is itself a fifth power; otherwise transferring any outer
// cyclic cancellation to prefix cancellation by rotating cut i and cyclically reduced even-length
// root L together) whose canonical cyclic syllable length is <= n + max_growth.
template <typename Fn>
static void enum_syl_moves(const string& w, int max_growth, Fn&& emit) {
  const int n = int(w.size());
  if (n == 0) return;
  if (n % 5 == 0) {
    int m = n / 5;
    string r = w.substr(0, m);
    if (w == r + r + r + r + r) {
      emit(string(), 0, inv_syl(r));
      return;
    }
  }
  string d = w + w;
  int max_m = (2 * n + max_growth + 4) / 5 * 2;
  for (int m = 2; m <= max_m; m += 2) {
    // Branch 1: k >= m complete prefix syllables of rot_i(w) cancel against inv_syl(r)^5.
    // For n - k >= 2 and 5m - k >= 2, inner and outer junctions save at most 1 + 1 = 2 syllables;
    // for m < n we also cap eff_min_k at n - 1 to cover k >= n - 1 cyclic folding inside r^5.
    int min_k = max(m, (5 * m - max_growth - 2 + 1) / 2);
    int eff_min_k = (m < n) ? min(n - 1, min_k) : min_k;
    if (eff_min_k <= n) {
      for (int i = 0; i < n; i++) {
        if (eff_min_k >= m + 3 &&
            (d[i] != d[i + m] || d[i + 1] != d[i + m + 1] || d[i + 2] != d[i + m + 2])) {
          continue;
        }
        if (eff_min_k >= m + 1 && d[i] != d[i + m]) continue;
        int k = m;
        while (k < n && k < 5 * m && d[i + k] == d[i + k - m]) k++;
        if (k < eff_min_k) continue;
        string r = d.substr(i, m);
        string p5 = r + r + r + r + r;
        string comp = inv_syl(p5.substr(k));
        string rem = d.substr(i + k, n - k);
        string res = canon_cyc_syl(mul_syl(comp, rem));
        if (int(res.size()) <= n + max_growth) {
          emit(res, i, inv_syl(r));
        }
      }
    }
    // Branch 2: 0 <= k < m complete prefix syllables match.
    // Because C_5 has odd order 5 (no involutions), for n - k >= 2 and 5m - k >= 2 the two
    // junctions save at most 2 syllables; for k == n - 1 and m == n, |res| >= 3n (saving <= n + 2);
    // for k == n - 1 and m > n, |res| >= 4m (saving <= m - n + 2); for k == n, |res| == 5m - n.
    for (int k = 0; k < m && k <= n; k++) {
      int slack = 2;
      if (k == n) {
        slack = 0;
      } else if (k == n - 1) {
        slack = (m == n) ? (n + 2) : (m - n + 2);
      }
      if (5 * m - 2 * k - slack > max_growth) continue;
      if (k == 0) {
        for (int f0 = 0; f0 <= 1; f0++) {
          auto gen0 = [&](auto&& self, string& cur_L) -> void {
            if (int(cur_L.size()) == m) {
              string p5 = cur_L + cur_L + cur_L + cur_L + cur_L;
              for (int i = 0; i < n; i++) {
                string rotw = d.substr(i, n);
                string res = canon_cyc_syl(mul_syl(p5, rotw));
                if (int(res.size()) <= n + max_growth) {
                  emit(res, i, cur_L);
                }
              }
              return;
            }
            int nf =
                cur_L.empty() ? f0 : (1 - syl_fac(static_cast<unsigned char>(cur_L.back())));
            for (int e = 1; e <= 4; e++) {
              cur_L.push_back(make_syl(nf, e));
              self(self, cur_L);
              cur_L.pop_back();
            }
          };
          string cur_L;
          gen0(gen0, cur_L);
        }
      } else {
        for (int i = 0; i < n; i++) {
          string r = d.substr(i, k);
          string rem = d.substr(i + k, n - k);
          char avoid_first = (k < n) ? d[i + k] : '\0';
          auto genk = [&](auto&& self, int pos_r) -> void {
            if (pos_r == m) {
              string p5 = r + r + r + r + r;
              string comp = inv_syl(p5.substr(k));
              string res = canon_cyc_syl(mul_syl(comp, rem));
              if (int(res.size()) <= n + max_growth) {
                emit(res, i, inv_syl(r));
              }
              return;
            }
            int nf = 1 - syl_fac(static_cast<unsigned char>(r.back()));
            for (int e = 1; e <= 4; e++) {
              char ch = make_syl(nf, e);
              if (pos_r == k && ch == avoid_first) continue;
              r.push_back(ch);
              self(self, pos_r + 1);
              r.pop_back();
            }
          };
          genk(genk, k);
        }
      }
    }
  }
}

struct BridgeResult {
  bool collapsed = false;
  bool exhausted = false;
  int start_syl = 0;
  int min_syl = 0;
  size_t expanded = 0;
  size_t unique_states = 0;
  size_t trace_moves = 0;
  string winning_seed;
  unordered_map<string, int> min_up_by_state;
};

// Verify independently that multiplying rot_pos(prev_w) on the left by left_root^5 in C_5 * C_5
// (i.e. using only a^+-5, b^+-5 and one fifth power left_root^5 in F_2) produces next_w up to
// cyclic rotation in C_5 * C_5.
static void verify_move_in_c5c5(const string& prev_w, const string& next_w, int pos,
                                const string& left_root) {
  assert(!prev_w.empty());
  int n = int(prev_w.size());
  assert(pos >= 0 && pos < n);
  string rotw = prev_w.substr(pos) + prev_w.substr(0, pos);
  string p5;
  for (int i = 0; i < 5; i++) p5 = mul_syl(std::move(p5), left_root);
  string prod = canon_cyc_syl(mul_syl(p5, rotw));
  assert(prod == next_w);
  // Also cross-check in F_2 -> C_5*C_5 via literal signed strings!
  string f2_rotw = from_syl(rotw);
  string f2_root = from_syl(left_root);
  string f2_prod = red_f2(pow_f2(f2_root, 5) + f2_rotw);
  assert(canon_cyc_syl(to_syl(f2_prod)) == next_w);
}

static BridgeResult run_bridge_search(const string& name, const string& f2_word, int max_syl_cap,
                                      int max_up_steps, size_t max_states, bool keep_dist,
                                      bool verbose) {
  auto t0 = chrono::steady_clock::now();
  assert(is_hww_one(f2_word));
  string w0 = canon_cyc_syl(to_syl(f2_word));

  unordered_map<string, int> dist;
  struct State {
    string w;
    int parent;
    int pos;
    string left_root;
  };
  vector<State> pool;
  priority_queue<pair<int, int>> pq;

  auto push_state = [&](const string& w, int parent, int cost, int pos, const string& left_root) {
    if (int(w.size()) > max_syl_cap) return;
    auto ins = dist.emplace(w, cost);
    if (!ins.second && ins.first->second <= cost) return;
    ins.first->second = cost;
    int id = int(pool.size());
    pool.push_back({w, parent, pos, left_root});
    pq.emplace(-cost, id);
  };

  push_state(w0, -1, int(w0.size()) * 1024, 0, "");

  BridgeResult res;
  res.start_syl = int(w0.size());
  res.min_syl = int(w0.size());

  while (!pq.empty() && dist.size() < max_states) {
    pair<int, int> top = pq.top();
    pq.pop();
    int cost = -top.first;
    int idx = top.second;
    string cur = pool[idx].w;
    if (dist[cur] != cost) continue;
    res.expanded++;

    if (int(cur.size()) < res.min_syl) {
      res.min_syl = int(cur.size());
    }
    if (cur.empty()) {
      res.collapsed = true;
      res.exhausted = pq.empty();
      res.unique_states = dist.size();
      vector<int> trace;
      for (int x = idx; x >= 0; x = pool[x].parent) trace.push_back(x);
      reverse(trace.begin(), trace.end());
      res.trace_moves = trace.size() - 1;
      for (size_t s = 1; s < trace.size(); s++) {
        const State& prev_st = pool[trace[s - 1]];
        const State& cur_st = pool[trace[s]];
        verify_move_in_c5c5(prev_st.w, cur_st.w, cur_st.pos, cur_st.left_root);
      }
      if (trace.size() >= 2) {
        res.winning_seed =
            "pos=" + to_string(pool[trace[1]].pos) + " r=" + from_syl(pool[trace[1]].left_root);
      }
      if (keep_dist) {
        for (const auto& [k, v] : dist) res.min_up_by_state.emplace(k, v & 1023);
      }
      double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
      if (verbose) {
        cout << "  [" << name << "] COLLAPSED to 1 in " << dt << "s! moves=" << res.trace_moves
             << " (" << res.winning_seed << ") expanded=" << res.expanded
             << " unique=" << res.unique_states << endl;
      }
      return res;
    }

    int up_used = cost & 1023;
    int allow_growth = (up_used < max_up_steps) ? (max_syl_cap - int(cur.size())) : 0;
    enum_syl_moves(cur, allow_growth, [&](const string& nxt, int pos, const string& left_r) {
      int new_up = up_used + (nxt.size() > cur.size() ? 1 : 0);
      if (new_up > max_up_steps) return;
      // When max_up_steps >= 1000 (unbounded-oscillation mode), every visit has cost |nxt|*1024.
      int ncost = int(nxt.size()) * 1024 + ((max_up_steps >= 1000) ? 0 : new_up);
      push_state(nxt, idx, ncost, pos, left_r);
    });
  }

  res.exhausted = pq.empty();
  res.unique_states = dist.size();
  if (keep_dist) {
    for (const auto& [k, v] : dist) res.min_up_by_state.emplace(k, v & 1023);
  }
  double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  if (verbose) {
    cout << "  [" << name << "] " << (res.exhausted ? "EXHAUSTED" : "CAPPED") << " in " << dt
         << "s: min_syl=" << res.min_syl << "/" << res.start_syl << " expanded=" << res.expanded
         << " unique=" << res.unique_states << endl;
  }
  return res;
}

// Filtered single-bridge + capped non-increasing tie-cascade screen across all syllable rotations
// and both junction parities:
// - Enumerates cyclically reduced alternating roots of even syllable length 2..max_root_syl
//   retained after the m % 4 == 0 square filter (excluding exact squares r = u^2 at m = 4 and
//   m = 8, while retaining all 8,192 roots at m = 6 including the 32 cubes of 2-syllable roots).
// - Tests all n0 rotations for m <= 6, and matching-junction-factor rotations with post-bridge
//   cyclic syllable length <= n0 + 36 for m == 8.
// - Tracks drop_bridges (< n0), collapse_bridges (== 0), and clipped_bridges (tie plateau hit cap).
struct TieCascadeSummary {
  uint64_t bridges_tested = 0;
  uint64_t drop_bridges = 0;
  uint64_t collapse_bridges = 0;
  uint64_t clipped_bridges = 0;
  int global_min_syl = 0;
  string first_winner;
};

static TieCascadeSummary run_all_rotation_tie_cascade(const string& name, const string& f2_word,
                                                      int max_root_syl, size_t max_tie_Component) {
  auto t0 = chrono::steady_clock::now();
  string w0 = canon_cyc_syl(to_syl(f2_word));
  const int n0 = int(w0.size());

  // Enumerate all cyclically reduced alternating roots of even syllable length 2..max_root_syl
  // starting with BOTH factor 0 and factor 1 retained after the m % 4 == 0 square filter.
  vector<string> roots;
  for (int m = 2; m <= max_root_syl; m += 2) {
    for (int f0 = 0; f0 <= 1; f0++) {
      auto gen = [&](auto&& self, string& cur) -> void {
        if (int(cur.size()) == m) {
          // Skip proper powers r = u^2 or u^4:
          if (m % 4 == 0) {
            string half = cur.substr(0, m / 2);
            if (cur == half + half) return;
          }
          roots.push_back(cur);
          return;
        }
        int nf = cur.empty() ? f0 : (1 - syl_fac(static_cast<unsigned char>(cur.back())));
        for (int e = 1; e <= 4; e++) {
          cur.push_back(make_syl(nf, e));
          self(self, cur);
          cur.pop_back();
        }
      };
      string cur;
      gen(gen, cur);
    }
  }

  TieCascadeSummary sum;
  sum.global_min_syl = n0;
  mutex mtx;

  // Test non-increasing tie cascade from a single bridged state `start_w` (shortest-first):
  // returns {minimum syllable length reached, whether tie queue clipped at max_tie_Component}.
  auto run_tie_bfs = [&](const string& start_w) -> pair<int, bool> {
    int best = int(start_w.size());
    bool clipped = false;
    unordered_set<string> vis;
    vis.reserve(max_tie_Component * 2);
    priority_queue<pair<int, string>> pq;
    vis.insert(start_w);
    pq.emplace(-int(start_w.size()), start_w);
    while (!pq.empty()) {
      string cur = pq.top().second;
      pq.pop();
      bool hit_zero = false;
      enum_syl_moves(cur, 0, [&](const string& nxt, int, const string&) {
        if (int(nxt.size()) < best) best = int(nxt.size());
        if (nxt.empty()) {
          hit_zero = true;
          return;
        }
        if (vis.find(nxt) == vis.end()) {
          if (vis.size() < max_tie_Component) {
            vis.insert(nxt);
            pq.emplace(-int(nxt.size()), nxt);
          } else {
            clipped = true;
          }
        }
      });
      if (hit_zero) {
        clipped = false;
        break;
      }
    }
    return {best, clipped};
  };

  uint64_t tested = 0;
  uint64_t drops = 0;
  uint64_t collapses = 0;
  uint64_t clipped_cnt = 0;

#ifdef _OPENMP
#pragma omp parallel reduction(+ : tested, drops, collapses, clipped_cnt)
#endif
  {
    int local_min = n0;
    string local_win;
#ifdef _OPENMP
#pragma omp for schedule(dynamic, 256)
#endif
    for (size_t ridx = 0; ridx < roots.size(); ridx++) {
      const string& r = roots[ridx];
      string p5 = r + r + r + r + r;
      int rf_end = syl_fac(static_cast<unsigned char>(r.back()));
      for (int pos = 0; pos < n0; pos++) {
        int w_first = syl_fac(static_cast<unsigned char>(w0[pos]));
        if (r.size() >= 8 && rf_end != w_first) continue;
        string rotw = w0.substr(pos) + w0.substr(0, pos);
        string bridged = canon_cyc_syl(mul_syl(p5, rotw));
        if (r.size() >= 8 && int(bridged.size()) > n0 + 36) continue;
        tested++;
        auto [reached, was_clipped] = run_tie_bfs(bridged);
        if (was_clipped) clipped_cnt++;
        if (reached < local_min) local_min = reached;
        if (reached < n0) {
          drops++;
          if (reached == 0) collapses++;
          if (local_win.empty()) {
            local_win = "pos=" + to_string(pos) + " r=" + from_syl(r) +
                        " (peak_syl=" + to_string(bridged.size()) +
                        " -> min_syl=" + to_string(reached) + ")";
          }
        }
      }
    }
    lock_guard<mutex> lk(mtx);
    if (local_min < sum.global_min_syl) sum.global_min_syl = local_min;
    if (sum.first_winner.empty() && !local_win.empty()) sum.first_winner = local_win;
  }

  sum.bridges_tested = tested;
  sum.drop_bridges = drops;
  sum.collapse_bridges = collapses;
  sum.clipped_bridges = clipped_cnt;
  double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  cout << "  [TieCascade " << name << ", m <= " << max_root_syl << "] tested=" << tested
       << " bridges in " << dt << "s: global_min_syl=" << sum.global_min_syl << "/" << n0
       << " drops(<" << n0 << ")=" << drops << " collapses(=0)=" << collapses
       << " clipped=" << clipped_cnt;
  if (!sum.first_winner.empty()) cout << " [" << sum.first_winner << "]";
  cout << endl;
  return sum;
}

// ============================================================================
// Part 2: Partial Stallings F_5(v_0..v_4) Table Builder & Direct Verifier
// ============================================================================

static inline int ch2d(char c) {
  if (c == 'a') return 0;
  if (c == 'A') return 1;
  if (c == 'b') return 2;
  if (c == 'B') return 3;
  assert(false);
  return -1;
}
static inline char d2ch(int d) { return "aAbB"[d]; }

struct StallingsF5 {
  vector<int> par;
  vector<string> pweight;
  vector<array<int, 4>> to;
  vector<array<string, 4>> ew;
  vector<bool> alive;
  int num_live = 0;
  string conflict;
  queue<tuple<int, int, int, string>> q;

  StallingsF5() {
    par.push_back(0);
    pweight.push_back("");
    to.push_back({-1, -1, -1, -1});
    ew.push_back({"", "", "", ""});
    alive.push_back(true);
    num_live = 1;
  }

  pair<int, string> find(int u) {
    if (par[u] == u) return {u, ""};
    pair<int, string> res = find(par[u]);
    pweight[u] = red_f2(pweight[u] + res.second);
    par[u] = res.first;
    return {res.first, pweight[u]};
  }

  int new_node() {
    int id = int(par.size());
    par.push_back(id);
    pweight.push_back("");
    to.push_back({-1, -1, -1, -1});
    ew.push_back({"", "", "", ""});
    alive.push_back(true);
    num_live++;
    return id;
  }

  void add_dir(int u, int d, int v, const string& w) {
    if (!conflict.empty()) return;
    pair<int, string> fu = find(u);
    pair<int, string> fv = find(v);
    int ru = fu.first, rv = fv.first;
    string nw = red_f2(inv_f2(fu.second) + w + fv.second);
    if (to[ru][d] >= 0) {
      pair<int, string> fpv = find(to[ru][d]);
      int rpv = fpv.first;
      string epw = red_f2(ew[ru][d] + fpv.second);
      to[ru][d] = rpv;
      ew[ru][d] = epw;
      string rel = red_f2(inv_f2(nw) + epw);
      if (rv == rpv) {
        if (!rel.empty()) conflict = rel;
        return;
      }
      int src = max(rv, rpv), dst = min(rv, rpv);
      string mw = (rv > rpv) ? rel : inv_f2(rel);
      par[src] = dst;
      pweight[src] = mw;
      alive[src] = false;
      num_live--;
      for (int sd = 0; sd < 4; sd++) {
        if (to[src][sd] >= 0) {
          int sv = to[src][sd];
          string sw = ew[src][sd];
          to[src][sd] = -1;
          ew[src][sd].clear();
          q.emplace(dst, sd, sv, red_f2(inv_f2(mw) + sw));
        }
      }
    } else {
      to[ru][d] = rv;
      ew[ru][d] = std::move(nw);
    }
  }

  void add_edge(int u, char ch, int v, const string& w) {
    int d = ch2d(ch);
    add_dir(u, d, v, w);
    add_dir(v, d ^ 1, u, inv_f2(w));
    while (!q.empty() && conflict.empty()) {
      tuple<int, int, int, string> item = std::move(q.front());
      q.pop();
      add_dir(get<0>(item), get<1>(item), get<2>(item), get<3>(item));
      add_dir(get<2>(item), get<1>(item) ^ 1, get<0>(item), inv_f2(get<3>(item)));
    }
  }

  void close_loop(int u, const string& word, const string& z) {
    int cur = find(u).first;
    int start = cur;
    for (size_t i = 0; i < word.size(); i++) {
      bool last = (i + 1 == word.size());
      int nxt = last ? start : new_node();
      add_edge(cur, word[i], nxt, last ? z : "");
      if (!conflict.empty()) return;
      cur = nxt;
    }
  }

  bool walk(int u, const string& word, int& end_u, string& out_w) {
    int cur = find(u).first;
    string acc;
    for (char ch : word) {
      int d = ch2d(ch);
      if (to[cur][d] < 0) return false;
      pair<int, string> fnv = find(to[cur][d]);
      to[cur][d] = fnv.first;
      ew[cur][d] = red_f2(ew[cur][d] + fnv.second);
      acc = red_f2(acc + ew[cur][d]);
      cur = fnv.first;
    }
    end_u = cur;
    out_w = std::move(acc);
    return true;
  }
};

struct DecagonRunOutcome {
  bool closed_free = false;
  bool hit_cap = false;
  int live_states = 0;
  int matched_prefixes = 0;
  string conflict;
};

static DecagonRunOutcome run_and_verify_decagon_stallings(const set<string>& active, int min_syl,
                                                          int max_live) {
  const string C = "Aba", L = "abA";
  vector<string> v_words(5);
  for (int j = 0; j < 5; j++) {
    v_words[j] = red_f2(pow_f2(C, -j) + pow_f2("b", -j) + L + pow_f2("b", j - 1) +
                        pow_f2(C, j + 1));
  }

  const string a_syl[5] = {"", "a", "aa", "AA", "A"};
  const string b_syl[5] = {"", "b", "bb", "BB", "B"};
  struct DecClass {
    string name;
    vector<pair<int, int>> pairs;
  };
  const vector<DecClass> classes = {
      {"ab", {{1, 1}, {4, 4}}},   {"aB", {{1, 4}, {4, 1}}},   {"aab", {{2, 1}, {3, 4}}},
      {"aaB", {{2, 4}, {3, 1}}},  {"abb", {{1, 2}, {4, 3}}},  {"aBB", {{1, 3}, {4, 2}}},
      {"aabb", {{2, 2}, {3, 3}}}, {"aaBB", {{2, 3}, {3, 2}}},
  };

  vector<pair<string, string>> decs;
  for (const auto& dc : classes) {
    if (!active.count(dc.name)) continue;
    for (const auto& pr : dc.pairs) {
      int ai = pr.first, bj = pr.second;
      vector<string> s1, s2;
      for (int r = 0; r < 5; r++) {
        s1.push_back(a_syl[ai]);
        s1.push_back(b_syl[bj]);
        s2.push_back(b_syl[bj]);
        s2.push_back(a_syl[ai]);
      }
      string p1, f1, p2, f2;
      for (int i = 0; i < 10; i++) {
        if (i < min_syl) {
          p1 += s1[i];
          p2 += s2[i];
        }
        f1 += s1[i];
        f2 += s2[i];
      }
      decs.emplace_back(p1, f1);
      decs.emplace_back(p2, f2);
    }
  }

  StallingsF5 st;
  for (int i = 0; i < 5; i++) st.close_loop(0, v_words[i], string(1, char('a' + i)));

  DecagonRunOutcome out;
  while (st.conflict.empty()) {
    if (st.num_live > max_live) {
      out.hit_cap = true;
      out.live_states = st.num_live;
      return out;
    }
    bool chg = false;
    int sz = int(st.par.size());
    for (int u = 0; u < sz && st.conflict.empty(); u++) {
      if (!st.alive[u]) continue;
      for (int g = 0; g < 2; g++) {
        int d0 = 2 * g;
        if (st.to[u][d0] >= 0 || st.to[u][d0 ^ 1] >= 0) {
          int eu = -1;
          string ow;
          string w5(5, d2ch(d0));
          if (!st.walk(u, w5, eu, ow) || eu != u || !ow.empty()) {
            st.close_loop(u, w5, "");
            chg = true;
          }
        }
        if (!st.conflict.empty()) break;
      }
    }
    if (!st.conflict.empty()) break;
    if (chg) continue;

    for (int u = 0; u < int(st.par.size()) && st.conflict.empty(); u++) {
      if (!st.alive[u]) continue;
      for (const auto& pf : decs) {
        int eu = -1;
        string ow;
        if (st.walk(u, pf.first, eu, ow)) {
          if (!st.walk(u, pf.second, eu, ow) || eu != u || !ow.empty()) {
            st.close_loop(u, pf.second, "");
            chg = true;
            break;
          }
        }
      }
      if (chg) break;
    }
    if (!chg) break;
  }

  if (!st.conflict.empty()) {
    out.conflict = st.conflict;
    out.live_states = st.num_live;
    return out;
  }

  // Independent transition-table verification (never trusts fold search steps):
  assert(st.find(0).first == 0 && st.alive[0]);
  int live_checked = 0;
  int prefix_checked = 0;
  for (int u = 0; u < int(st.par.size()); u++) {
    if (!st.alive[u]) continue;
    assert(st.find(u).first == u);
    live_checked++;
    for (int d = 0; d < 4; d++) {
      if (st.to[u][d] < 0) continue;
      int eu = -1;
      string ow;
      string back_forth;
      back_forth.push_back(d2ch(d));
      back_forth.push_back(d2ch(d ^ 1));
      assert(st.walk(u, back_forth, eu, ow) && eu == u && ow.empty());
      string w5(5, d2ch(d));
      assert(st.walk(u, w5, eu, ow) && eu == u && ow.empty());
    }
    for (const auto& pf : decs) {
      int eu = -1;
      string ow;
      if (!st.walk(u, pf.first, eu, ow)) continue;
      assert(st.walk(u, pf.second, eu, ow) && eu == u && ow.empty());
      prefix_checked++;
    }
  }
  assert(live_checked == st.num_live);
  for (int i = 0; i < 5; i++) {
    int eu = -1;
    string ow;
    assert(st.walk(0, v_words[i], eu, ow) && eu == 0 && ow == string(1, char('a' + i)));
  }

  out.closed_free = true;
  out.live_states = live_checked;
  out.matched_prefixes = prefix_checked;
  return out;
}

// ============================================================================
// Main Driver: Default Fast Self-Test (< 10s) and --deep OpenMP Mode
// ============================================================================

int main(int argc, char** argv) {
  bool deep_mode = false;
  bool part4_mode = false;
  for (int i = 1; i < argc; i++) {
    if (string(argv[i]) == "--deep") deep_mode = true;
    if (string(argv[i]) == "--part4") part4_mode = true;
  }

  const string J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
  const string J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
  const string L47 = "abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB";
  const string S1_44 = "abaaBaabaBAAbaBaabaaBabaaBAbABAbaaBAbABAbaaB";
  const string POS60Q = "aabababbaababbabaababbaabbababaabbaabbababaabbaababbabaababb";
  const string C1845 = "AbaBAAbaBAbaBAAbaBAbABAbAABaabaaBaabAABAbAB";
  const string C1906 = "abaBabaaBAAbAABAAbaaBabaBabABaabABabABaabAB";
  const string E_MINUS = "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB";

  cout << "=== PART 0: HWW R(2,5) & Signed Frattini Root Sanity Audit ===" << endl;
  for (const auto& [nm, wd] : vector<pair<string, string>>{
           {"J1", J1},       {"J2", J2},       {"L47", L47},     {"S1_44", S1_44},
           {"POS60Q", POS60Q}, {"#1845", C1845}, {"#1906", C1906}, {"E_-", E_MINUS}}) {
    assert(is_hww_one(wd));
  }
  // Verify rot_49(pos60Q) * (bababaabbaab)^-5 == L_1 R_1^-1 in F_2, and under the Nielsen
  // automorphism (a -> aB, b -> b) reduces in C_5*C_5 identically to S1_44:
  {
    const string L1 = "abbabaababbaabababbaababbabaab";
    const string R1 = "bababaabbaabbababaabbaabbababa";
    string q_rot_f2 = POS60Q.substr(49) + POS60Q.substr(0, 49);
    string l1_r1_inv = red_f2(L1 + inv_f2(R1));
    assert(red_f2(q_rot_f2 + pow_f2("bababaabbaab", -5)) == l1_r1_inv);
    string nielsen_img;
    for (char c : l1_r1_inv) {
      if (c == 'a') nielsen_img += "aB";
      else if (c == 'A') nielsen_img += "bA";
      else nielsen_img.push_back(c);
    }
    assert(to_syl(nielsen_img) == to_syl(S1_44));
    cout << "  Verified rot_49(pos60Q) * (bababaabbaab)^-5 == L_1 R_1^-1 in F_2, and under "
            "(a -> aB, b -> b) == S1_44 in C_5*C_5 (36 syllables)."
         << endl;
  }
  // Verify lengths (<= 7 letters, <= 6 cyclic syllables) and HWW vanishing (r^5 = 1) of the 33
  // signed Frattini roots whose spanning of R(2,5) is established separately in Central.mjs:
  {
    const vector<string> central33 = {
        "A",      "B",      "Ab",      "AB",     "AAb",    "AAB",    "Abb",
        "ABB",    "AAbb",   "AABB",    "ABab",   "ABaB",   "ABAb",   "AAbab",
        "AAbaB",  "AAbAb",  "AAbAB",   "AABab",  "AABAB",  "ABabb",  "ABaBB",
        "ABAbb",  "ABBab",  "AAbabb",  "AAbaBB", "AAbAbb", "AAbABB", "AAbbaB",
        "AAbbAB", "AABaab", "AABaBB",  "ABabAb", "ABaBabb"};
    assert(central33.size() == 33);
    size_t max_f2_len = 0, max_syl_len = 0;
    for (const string& r : central33) {
      max_f2_len = max(max_f2_len, r.size());
      max_syl_len = max(max_syl_len, canon_cyc_syl(to_syl(r)).size());
      assert(is_hww_one(pow_f2(r, 5)));
    }
    assert(max_f2_len == 7 && max_syl_len == 6);
    cout << "  Verified all 33 signed Frattini basis roots: max |r| = " << max_f2_len
         << " F_2 letters, max C_5*C_5 syllables = " << max_syl_len << ", all r^5 = 1 in R(2,5)."
         << endl;
  }

  cout << "\n=== PART 0B: Hall-Petresco Z*C_5, Counter-Rotating Magnus & 1-Spinal Aut(T_5) Audits ==="
       << endl;
  // 1. Verify exact Z * C_5 Hall-Petresco & F_2 3-element cocycle identities for J_2:
  {
    auto red_z_star_c5 = [](const string& s) {
      string out;
      for (char ch : s) {
        if (ch == 'a' || ch == 'A') {
          if (!out.empty() && (out.back() ^ 32) == ch) out.pop_back();
          else out.push_back(ch);
        } else {
          int e = (ch == 'b') ? 1 : 4;
          int run = 0;
          while (!out.empty() && (out.back() == 'b' || out.back() == 'B')) {
            run = (run + (out.back() == 'b' ? 1 : 4)) % 5;
            out.pop_back();
          }
          int tot = (run + e) % 5;
          if (tot == 1) out += "b";
          else if (tot == 2) out += "bb";
          else if (tot == 3) out += "BB";
          else if (tot == 4) out += "B";
        }
      }
      return out;
    };
    string c = "abAB";
    string d = red_f2("a" + c + "A");
    string y1 = "abbbA";
    string t = red_f2("B" + y1);
    string h = red_z_star_c5(d + t);
    assert(h == "aabABABaBBA" && h.size() == 11 && to_syl(h).size() == 9 &&
           canon_cyc_syl(to_syl(h)).size() == 8);
    string k1 = red_f2(inv_f2(t) + inv_f2(y1) + t + y1);
    string k2 = red_f2(inv_f2(t) + pow_f2(y1, -2) + t + pow_f2(y1, 2));
    string p = red_f2(h + k1 + inv_f2(h));
    string q = red_f2(pow_f2(h, 2) + k2 + pow_f2(h, -2));
    string r = red_f2(pow_f2(h, -2) + pow_f2(y1, 2) + pow_f2(h, -2));
    string s = red_f2(inv_f2(h) + y1 + inv_f2(h));

    // Exact identity in Z * C_5 (using ONLY b^5 = 1):
    string lhs_zc5 = red_z_star_c5(inv_f2(p) + inv_f2(h) + J2 + h + p);
    string rhs_zc5 = red_z_star_c5(q + pow_f2(h, 5) + r + inv_f2(q) + inv_f2(r) + s + inv_f2(p) +
                                   inv_f2(s) + p);
    assert(lhs_zc5 == rhs_zc5);

    // Exact 3-element cocycle expressions in pure F_2 (zero exponent relations):
    string u_conj = red_f2(h + inv_f2(s) + pow_f2(h, -2));
    string q_from_psh = red_f2((h + p + inv_f2(h)) + (u_conj + p + inv_f2(u_conj)));
    string r_from_psh = red_f2((inv_f2(h) + s + h) + (h + s + inv_f2(h)));
    assert(q == q_from_psh && r == r_from_psh);
    cout << "  Verified exact Z*C_5 Hall-Petresco identity p^-1 h^-1 J_2 h p = q h^5 r q^-1 r^-1 "
            "[s, p^-1] (|h|=11, 8 cyc syl) and F_2 cocycle elimination."
         << endl;
  }
  // 2. Exact degree-5 F_5<A,B,C> / (A,B,C)^6 Magnus obstruction for counter-rotating squares:
  {
    constexpr int OFF[6] = {0, 1, 4, 13, 40, 121};
    constexpr int POW3[6] = {1, 3, 9, 27, 81, 243};
    using Poly5 = array<uint8_t, 364>;

    auto poly_one = [&]() {
      Poly5 res{};
      res[0] = 1;
      return res;
    };
    auto poly_mul = [&](const Poly5& x, const Poly5& y) {
      Poly5 z{};
      for (int d1 = 0; d1 <= 5; d1++) {
        for (int i = 0; i < POW3[d1]; i++) {
          uint8_t xv = x[OFF[d1] + i];
          if (!xv) continue;
          for (int d2 = 0; d1 + d2 <= 5; d2++) {
            int base = OFF[d1 + d2] + i * POW3[d2];
            int ybase = OFF[d2];
            for (int j = 0; j < POW3[d2]; j++) {
              z[base + j] = uint8_t((z[base + j] + xv * y[ybase + j]) % 5);
            }
          }
        }
      }
      return z;
    };
    auto poly_gen = [&](int g) {
      Poly5 res = poly_one();
      res[OFF[1] + g] = 1;
      return res;
    };
    auto poly_inv = [&](const Poly5& g) {
      // g = 1 + n with n in I => g^-1 = 1 - n + n^2 - n^3 + n^4 - n^5 mod I^6
      Poly5 n = g;
      assert(n[0] == 1);
      n[0] = 0;
      Poly5 res = poly_one();
      Poly5 cur = n;
      for (int k = 1; k <= 5; k++) {
        uint8_t sgn = (k % 2 == 1) ? 4 : 1;
        for (size_t idx = 0; idx < 364; idx++) {
          res[idx] = uint8_t((res[idx] + sgn * cur[idx]) % 5);
        }
        if (k < 5) cur = poly_mul(cur, n);
      }
      assert(poly_mul(g, res) == poly_one());
      return res;
    };
    auto poly_pow = [&](const Poly5& g, int m) {
      Poly5 res = poly_one();
      Poly5 base = (m >= 0) ? g : poly_inv(g);
      for (int i = 0; i < abs(m); i++) res = poly_mul(res, base);
      return res;
    };
    auto mono5_idx = [&](int a, int b, int c, int d, int e) {
      return OFF[5] + (((a * 3 + b) * 3 + c) * 3 + d) * 3 + e;
    };
    const int idx_CBCAB = mono5_idx(2, 1, 2, 0, 1);
    const int idx_ABBCC = mono5_idx(0, 1, 1, 2, 2);
    const int idx_BCAAA = mono5_idx(1, 2, 0, 0, 0);
    const int idx_AAABC = mono5_idx(0, 0, 0, 1, 2);
    auto eval_ell = [&](const Poly5& f) -> int {
      int t1 = (int(f[idx_CBCAB]) - int(f[idx_ABBCC]) + 5) % 5;
      int t2 = (int(f[idx_BCAAA]) - int(f[idx_AAABC]) + 5) % 5;
      return (3 * t1 - 4 * t2 + 25) % 5;
    };

    // Verify ell vanishes identically on all 5^3 = 125 Zassenhaus degree-5 fifth powers
    // (alpha A + beta B + gamma C)^5 mod I^6, AND that every fifth power assigns equal
    // coefficients to CBCAB and ABBCC (both have multidegree (1, 2, 2)):
    for (int al = 0; al < 5; al++) {
      for (int be = 0; be < 5; be++) {
        for (int ga = 0; ga < 5; ga++) {
          Poly5 lin{};
          lin[OFF[1] + 0] = uint8_t(al);
          lin[OFF[1] + 1] = uint8_t(be);
          lin[OFF[1] + 2] = uint8_t(ga);
          Poly5 p5 = lin;
          for (int k = 1; k < 5; k++) p5 = poly_mul(p5, lin);
          assert(p5[idx_CBCAB] == p5[idx_ABBCC]);
          assert(eval_ell(p5) == 0);
        }
      }
    }

    Poly5 T = poly_gen(0), P = poly_gen(1), Q = poly_gen(2);
    array<Poly5, 5> U;
    for (int j = 0; j < 5; j++) {
      Poly5 Tj = poly_pow(T, j), Tmj = poly_pow(T, -j);
      Poly5 Pj = poly_mul(poly_mul(Tj, P), Tmj);
      Poly5 Qj = poly_mul(poly_mul(Tmj, Q), Tj);
      U[j] = poly_mul(Pj, Qj);
    }
    const array<int, 5> order = {0, 2, 4, 1, 3};
    for (int m : {1, -1, 2, -2}) {
      Poly5 Fm = poly_one();
      for (int j : order) Fm = poly_mul(Fm, poly_pow(U[j], m));
      assert(Fm[0] == 1);
      for (int idx = 1; idx < OFF[5]; idx++) assert(Fm[idx] == 0);
      array<uint8_t, 4> witness = {Fm[idx_CBCAB], Fm[idx_ABBCC], Fm[idx_BCAAA], Fm[idx_AAABC]};
      // Since CBCAB != ABBCC (4 != 2), F(m) already lies outside F_3^5 gamma_6(F_3) for all four m!
      assert(Fm[idx_CBCAB] != Fm[idx_ABBCC]);
      int ell = eval_ell(Fm);
      if (abs(m) == 1) {
        assert((witness == array<uint8_t, 4>{4, 2, 2, 3}) && ell == 0);
      } else {
        assert((witness == array<uint8_t, 4>{4, 2, 3, 2}) && ell == 2);
      }
    }
    cout << "  Verified degree-5 F_5<T,P,Q>/I^6 Magnus obstruction: F(+-1) [4,2,2,3] != F_3^5 "
            "(CBCAB!=ABBCC), ell=0 on F_3^5 & <<F(+-1)>>, ell=2 != 0 on F(+-2) [4,2,3,2]."
         << endl;
  }
  // 3. Exhaustive 624-directive depth-4 1-spinal Aut(T_5) obstruction on L_16 (StarCircuits §9):
  {
    constexpr int NLEAF = 625;  // 5^4 leaves at depth 4
    using Perm = array<uint16_t, NLEAF>;
    Perm id_p{};
    for (int i = 0; i < NLEAF; i++) id_p[i] = uint16_t(i);
    auto comp_p = [](const Perm& f, const Perm& g) {
      Perm h{};
      for (int i = 0; i < NLEAF; i++) h[i] = g[f[i]];
      return h;
    };
    auto inv_p = [](const Perm& f) {
      Perm inv{};
      for (int i = 0; i < NLEAF; i++) inv[f[i]] = uint16_t(i);
      return inv;
    };
    auto is_exp5 = [&](const Perm& f) {
      Perm p2 = comp_p(f, f);
      Perm p4 = comp_p(p2, p2);
      return comp_p(p4, f) == id_p;
    };
    // Root 5-cycle 'a' shifts top-level digit d0 -> (d0 + 1) mod 5 (block size 125):
    Perm perm_a{};
    for (int x = 0; x < NLEAF; x++) {
      int d0 = x / 125, rem = x % 125;
      perm_a[x] = uint16_t(((d0 + 1) % 5) * 125 + rem);
    }
    Perm perm_A = inv_p(perm_a);
    assert(is_exp5(perm_a));

    const vector<string> L16 = {"AB",    "Ab",    "AAB",    "AAb",    "ABB",   "Abb",
                                "AABB",  "AAbb",  "ABAb",   "ABab",   "AAbAB", "AAbaB",
                                "ABaBB", "ABabb", "AABBAB", "AAbbAB"};
    assert(L16.size() == 16);

    int max_l16_sat = 0;
    int g2_pass_count = 0;
    array<int, 4> best_dir = {0, 0, 0, 0};
    for (int mask = 1; mask < 625; mask++) {
      int e[4] = {mask % 5, (mask / 5) % 5, (mask / 25) % 5, (mask / 125) % 5};
      // Build spinal 'b' recursively across depth 4:
      // At the first digit < 4 along the spine (4,4,...,4), apply a^{e[d]} to the remaining digits.
      Perm perm_b = id_p;
      for (int x = 0; x < NLEAF; x++) {
        int digits[4] = {(x / 125) % 5, (x / 25) % 5, (x / 5) % 5, x % 5};
        for (int lvl = 0; lvl < 3; lvl++) {
          if (digits[lvl] < 4) {
            digits[lvl + 1] = (digits[lvl + 1] + e[digits[lvl]]) % 5;
            break;
          }
        }
        perm_b[x] = uint16_t(((digits[0] * 5 + digits[1]) * 5 + digits[2]) * 5 + digits[3]);
      }
      Perm perm_B = inv_p(perm_b);
      assert(is_exp5(perm_b));

      auto eval_perm = [&](const string& w) {
        Perm cur = id_p;
        for (char ch : w) {
          if (ch == 'a') cur = comp_p(cur, perm_a);
          else if (ch == 'A') cur = comp_p(cur, perm_A);
          else if (ch == 'b') cur = comp_p(cur, perm_b);
          else cur = comp_p(cur, perm_B);
        }
        return cur;
      };
      bool pass_AB = is_exp5(eval_perm("AB"));
      bool pass_Ab = is_exp5(eval_perm("Ab"));
      if (pass_AB || pass_Ab) g2_pass_count++;

      int sat = 0;
      for (const string& rw : L16) {
        if (is_exp5(eval_perm(rw))) sat++;
      }
      if (sat > max_l16_sat) {
        max_l16_sat = sat;
        best_dir = {e[0], e[1], e[2], e[3]};
      }
    }
    assert(g2_pass_count == 0 && max_l16_sat == 6);
    cout << "  Verified all 624 nontrivial 1-spinal Aut(T_5) directives at depth 4: 0/624 satisfy "
            "(AB)^5=1 or (Ab)^5=1; max L_16 satisfaction = "
         << max_l16_sat << "/16 (e.g. (" << best_dir[0] << "," << best_dir[1] << "," << best_dir[2]
         << "," << best_dir[3] << "))." << endl;
  }

  cout << "\n=== PART 1: Calibrated C_5 * C_5 Syllable Bridge-and-Tie Search (Unfiltered Exact "
          "Component Exhaustion) ==="
       << endl;
  // First unit-test single-step completeness of enum_syl_moves against brute-force enumeration of
  // ALL m in {2, 4, 6} cyclically reduced alternating roots (both starting factors) across all 36
  // rotations of J2, at both max_growth = 0 and max_growth = 10:
  {
    string w0_j2 = canon_cyc_syl(to_syl(J2));
    for (int test_growth : {0, 10}) {
      unordered_set<string> brute_set, fast_set;
      for (int m : {2, 4, 6}) {
        for (int f0 = 0; f0 <= 1; f0++) {
          auto gen = [&](auto&& self, string& cur_L) -> void {
            if (int(cur_L.size()) == m) {
              string p5 = cur_L + cur_L + cur_L + cur_L + cur_L;
              for (int pos = 0; pos < int(w0_j2.size()); pos++) {
                string rotw = w0_j2.substr(pos) + w0_j2.substr(0, pos);
                string nxt = canon_cyc_syl(mul_syl(p5, rotw));
                if (int(nxt.size()) <= int(w0_j2.size()) + test_growth) {
                  brute_set.insert(nxt);
                }
              }
              return;
            }
            int nf =
                cur_L.empty() ? f0 : (1 - syl_fac(static_cast<unsigned char>(cur_L.back())));
            for (int e = 1; e <= 4; e++) {
              cur_L.push_back(make_syl(nf, e));
              self(self, cur_L);
              cur_L.pop_back();
            }
          };
          string cur_L;
          gen(gen, cur_L);
        }
      }
      enum_syl_moves(w0_j2, test_growth, [&](const string& nxt, int pos, const string& left_r) {
        verify_move_in_c5c5(w0_j2, nxt, pos, left_r);
        fast_set.insert(nxt);
      });
      // Every m <= 6 brute-force neighbor must be in fast_set (fast_set may also contain m >= 8
      // high-overlap neighbors):
      for (const string& s : brute_set) assert(fast_set.count(s) == 1);
    }
    cout << "  Verified enum_syl_moves single-step completeness against brute-force m<=6 (both "
            "factors, all 36 cuts) on J_2 (max_growth=0 & 10), plus n=4 k=n-1 folding control."
         << endl;
    // Also unit-test the n = 4, m = 4, k = n - 1 = 3 stabilizer-folding boundary case (abAb^2):
    string w4 = canon_cyc_syl(to_syl("abAbb"));
    unordered_set<string> brute4, fast4;
    for (int m : {2, 4, 6}) {
      for (int f0 = 0; f0 <= 1; f0++) {
        auto gen4 = [&](auto&& self, string& cur_L) -> void {
          if (int(cur_L.size()) == m) {
            string p5 = cur_L + cur_L + cur_L + cur_L + cur_L;
            for (int pos = 0; pos < int(w4.size()); pos++) {
              string rotw = w4.substr(pos) + w4.substr(0, pos);
              string nxt = canon_cyc_syl(mul_syl(p5, rotw));
              if (int(nxt.size()) <= int(w4.size()) + 8) brute4.insert(nxt);
            }
            return;
          }
          int nf = cur_L.empty() ? f0 : (1 - syl_fac(static_cast<unsigned char>(cur_L.back())));
          for (int e = 1; e <= 4; e++) {
            cur_L.push_back(make_syl(nf, e));
            self(self, cur_L);
            cur_L.pop_back();
          }
        };
        string cur_L;
        gen4(gen4, cur_L);
      }
    }
    enum_syl_moves(w4, 8, [&](const string& nxt, int pos, const string& left_r) {
      verify_move_in_c5c5(w4, nxt, pos, left_r);
      fast4.insert(nxt);
    });
    for (const string& s : brute4) assert(fast4.count(s) == 1);
  }
  {
    cout << "  --- 1A. Exact (cap = 46, up_steps <= 3) components ---" << endl;
    BridgeResult rJ1 = run_bridge_search("J1 (cap=46, up<=3)", J1, 46, 3, 2000000, false, true);
    assert(rJ1.collapsed && rJ1.min_syl == 0);

    BridgeResult rS1 = run_bridge_search("S1_44 (cap=46, up<=3)", S1_44, 46, 3, 2000000, false, true);
    assert(!rS1.collapsed && rS1.exhausted && rS1.min_syl == 36 && rS1.unique_states == 30393);

    BridgeResult r1845 =
        run_bridge_search("#1845 (cap=46, up<=3)", C1845, 46, 3, 2000000, false, true);
    assert(!r1845.collapsed && r1845.exhausted && r1845.min_syl == 36 &&
           r1845.unique_states == 26917);

    BridgeResult r1906 =
        run_bridge_search("#1906 (cap=46, up<=3)", C1906, 46, 3, 2000000, false, true);
    assert(!r1906.collapsed && r1906.exhausted && r1906.min_syl == 36 &&
           r1906.unique_states == 26917);

    BridgeResult rJ2 = run_bridge_search("J2 (cap=46, up<=3)", J2, 46, 3, 2000000, true, true);
    assert(!rJ2.collapsed && rJ2.exhausted && rJ2.min_syl == 36 && rJ2.unique_states == 115248);
    // Regression check for reviewer witness: canonical 0-based cut 5 of J2 multiplied on the left
    // by (ba)^5 has 46 syllables and is reached in EXACTLY 1 up-step:
    {
      string w0_j2 = canon_cyc_syl(to_syl(J2));
      string rot5 = w0_j2.substr(5) + w0_j2.substr(0, 5);
      string ba5 = to_syl(pow_f2("ba", 5));
      string w_ba5_cut5 = canon_cyc_syl(mul_syl(ba5, rot5));
      assert(w_ba5_cut5.size() == 46);
      verify_move_in_c5c5(w0_j2, w_ba5_cut5, 5, to_syl("ba"));
      assert(rJ2.min_up_by_state.at(w_ba5_cut5) == 1);
    }

    BridgeResult rEm = run_bridge_search("E_- (cap=46, up<=3)", E_MINUS, 46, 3, 2000000, false, true);
    assert(!rEm.collapsed && rEm.exhausted && rEm.min_syl == 36 && rEm.unique_states == 17996);

    BridgeResult rL47 = run_bridge_search("L47 (cap=46, up<=3)", L47, 46, 3, 2000000, false, true);
    assert(!rL47.collapsed && rL47.exhausted && rL47.min_syl == 36 && rL47.unique_states == 77995);

    cout << "  --- 1B. Parameter-free unbounded-oscillation (cap = 46, no up_steps limit) "
            "forward-reachable sets ---"
         << endl;
    BridgeResult uJ1 =
        run_bridge_search("J1 (unbounded cap=46)", J1, 46, 1000, 2000000, false, true);
    assert(uJ1.collapsed && uJ1.min_syl == 0);
    BridgeResult uS1 =
        run_bridge_search("S1_44 (unbounded cap=46)", S1_44, 46, 1000, 2000000, false, true);
    assert(!uS1.collapsed && uS1.exhausted && uS1.min_syl == 36 && uS1.unique_states == 31615);
    BridgeResult u1845 =
        run_bridge_search("#1845 (unbounded cap=46)", C1845, 46, 1000, 2000000, false, true);
    assert(!u1845.collapsed && u1845.exhausted && u1845.min_syl == 36 &&
           u1845.unique_states == 27270);
    BridgeResult u1906 =
        run_bridge_search("#1906 (unbounded cap=46)", C1906, 46, 1000, 2000000, false, true);
    assert(!u1906.collapsed && u1906.exhausted && u1906.min_syl == 36 &&
           u1906.unique_states == 27270);
    BridgeResult uJ2 =
        run_bridge_search("J2 (unbounded cap=46)", J2, 46, 1000, 2000000, true, true);
    assert(!uJ2.collapsed && uJ2.exhausted && uJ2.min_syl == 36 && uJ2.unique_states == 115572);
    // Directedness check (codex-79bc witness): y = canon_cyc_syl((ab)^5 * aa * x * AA) (46 syl)
    // transitions forward y -> x via (BA)^5 at cut 0, whereas reversing x -> y requires the
    // sub-syllable hair-conjugated root Abaa (not cyclically reduced), so y is not in J2's
    // forward-reachable set under cyclically reduced roots at whole-syllable cuts:
    {
      string x_j2 = canon_cyc_syl(to_syl(J2));
      string y_wit =
          to_syl("ababababAAbabABBABaBabAABabbabAbbABaabABABaBBabAbABAb");
      assert(y_wit == canon_cyc_syl(y_wit) && y_wit.size() == 46);
      verify_move_in_c5c5(y_wit, x_j2, 0, to_syl("BA"));
      assert(uJ2.min_up_by_state.count(y_wit) == 0);
    }
    BridgeResult uEm =
        run_bridge_search("E_- (unbounded cap=46)", E_MINUS, 46, 1000, 2000000, false, true);
    assert(!uEm.collapsed && uEm.exhausted && uEm.min_syl == 36 && uEm.unique_states == 19105);
    BridgeResult uL47 =
        run_bridge_search("L47 (unbounded cap=46)", L47, 46, 1000, 2000000, false, true);
    assert(!uL47.collapsed && uL47.exhausted && uL47.min_syl == 36 && uL47.unique_states == 78639);
  }

  cout << "\n=== PART 2: Two-Syllable Decagon Partial Stallings Classification & Direct Table "
          "Verification ==="
       << endl;
  {
    const set<string> g2 = {"ab", "aB"};
    const set<string> g2_diag = {"ab", "aB", "aabb", "aaBB"};
    const set<string> all8 = {"ab", "aB", "aab", "aaB", "abb", "aBB", "aabb", "aaBB"};

    DecagonRunOutcome o_g2_5 = run_and_verify_decagon_stallings(g2, 5, 15000);
    assert(o_g2_5.closed_free && o_g2_5.live_states == 136 && o_g2_5.matched_prefixes == 80);
    cout << "  G_2 (min_syl=5): FREE_CLOSED at " << o_g2_5.live_states << " states, "
         << o_g2_5.matched_prefixes << " prefixes (matches Geometry.mjs)." << endl;

    DecagonRunOutcome o_g2_4 = run_and_verify_decagon_stallings(g2, 4, 15000);
    assert(o_g2_4.closed_free && o_g2_4.live_states == 1168);
    cout << "  G_2 (min_syl=4): FREE_CLOSED at " << o_g2_4.live_states << " states." << endl;

    DecagonRunOutcome o_diag_4 = run_and_verify_decagon_stallings(g2_diag, 4, 20000);
    assert(!o_diag_4.closed_free && o_diag_4.hit_cap && o_diag_4.conflict.empty());
    cout << "  G_{2,diag} (min_syl=4, 5 exposed edges): hits 20,000-state cap (0 F_5 conflicts)."
         << endl;

    DecagonRunOutcome o_diag_5 = run_and_verify_decagon_stallings(g2_diag, 5, 15000);
    assert(o_diag_5.closed_free && o_diag_5.live_states == 364 && o_diag_5.matched_prefixes == 320);
    cout << "  G_{2,diag} = G_2 + {aabb, aaBB} (min_syl=5, 6 exposed edges): table closes at "
         << o_diag_5.live_states << " states, " << o_diag_5.matched_prefixes << " prefixes."
         << endl;

    DecagonRunOutcome o_all8_6 = run_and_verify_decagon_stallings(all8, 6, 15000);
    assert(o_all8_6.closed_free && o_all8_6.live_states == 240 && o_all8_6.matched_prefixes == 240);
    cout << "  G_{2-syl} (all 8 two-syllable decagons, min_syl=6): FREE_CLOSED at "
         << o_all8_6.live_states << " states, " << o_all8_6.matched_prefixes << " prefixes."
         << endl;

    DecagonRunOutcome o_21_5 = run_and_verify_decagon_stallings({"ab", "aB", "aab", "aaB"}, 5, 15000);
    assert(o_21_5.closed_free && o_21_5.live_states == 2136);
    DecagonRunOutcome o_12_5 = run_and_verify_decagon_stallings({"ab", "aB", "abb", "aBB"}, 5, 15000);
    assert(o_12_5.closed_free && o_12_5.live_states == 4998);
    DecagonRunOutcome o_diag_aab =
        run_and_verify_decagon_stallings({"ab", "aB", "aabb", "aaBB", "aab"}, 5, 15000);
    assert(o_diag_aab.closed_free && o_diag_aab.live_states == 607);
    DecagonRunOutcome o_diag_abb =
        run_and_verify_decagon_stallings({"ab", "aB", "aabb", "aaBB", "abb"}, 5, 15000);
    assert(o_diag_abb.closed_free && o_diag_abb.live_states == 1938);
    cout << "  Maximal symmetric/5-class min_syl=5 closures verified: G_2+{aab,aaB}="
         << o_21_5.live_states << ", G_2+{abb,aBB}=" << o_12_5.live_states
         << ", G_{2,diag}+aab=" << o_diag_aab.live_states
         << ", G_{2,diag}+abb=" << o_diag_abb.live_states << "." << endl;
  }

  if (deep_mode) {
    cout << "\n=== PART 2B (--deep): Full 64-Subset Two-Syllable Decagon min_syl=5 Classification "
            "(cap=20,000) ==="
         << endl;
    {
      const vector<string> extras = {"aab", "aaB", "abb", "aBB", "aabb", "aaBB"};
      vector<pair<int, string>> finite_5;
      int cap_count = 0;
      mutex mtx;
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : cap_count)
#endif
      for (int mask = 0; mask < 64; mask++) {
        set<string> sub = {"ab", "aB"};
        string lbl = "G2";
        for (int b = 0; b < 6; b++) {
          if ((mask >> b) & 1) {
            sub.insert(extras[b]);
            lbl += "+" + extras[b];
          }
        }
        DecagonRunOutcome oc = run_and_verify_decagon_stallings(sub, 5, 20000);
        assert(oc.conflict.empty());
        if (oc.closed_free) {
          lock_guard<mutex> lk(mtx);
          finite_5.emplace_back(oc.live_states, lbl);
        } else {
          cap_count++;
        }
      }
      sort(finite_5.begin(), finite_5.end());
      cout << "  Classified all 64 two-syllable extensions of G_2 at min_syl=5 (cap=20,000): "
           << finite_5.size() << " FREE_CLOSED, " << cap_count << " exceed cap, 0 F_5 conflicts."
           << endl;
      for (const auto& [st_cnt, lbl] : finite_5) {
        cout << "    " << st_cnt << " states : " << lbl << endl;
      }
    }
    cout << "\n=== PART 3 (--deep): Filtered All-Rotation m <= 8 Syllable Bridge + Capped "
            "Tie-Cascade Screen ==="
         << endl;
    TieCascadeSummary tcJ1 = run_all_rotation_tie_cascade("J1 (control)", J1, 8, 512);
    assert(tcJ1.drop_bridges > 0 && tcJ1.collapse_bridges > 0 && tcJ1.global_min_syl == 0);

    TieCascadeSummary tcS1 = run_all_rotation_tie_cascade("S1_44 (pos60Q)", S1_44, 8, 512);
    TieCascadeSummary tc1845 = run_all_rotation_tie_cascade("#1845", C1845, 8, 512);
    TieCascadeSummary tc1906 = run_all_rotation_tie_cascade("#1906", C1906, 8, 512);
    TieCascadeSummary tcJ2 = run_all_rotation_tie_cascade("J2", J2, 8, 512);
    TieCascadeSummary tcL47 = run_all_rotation_tie_cascade("L47", L47, 8, 512);
    TieCascadeSummary tcEm = run_all_rotation_tie_cascade("E_-", E_MINUS, 8, 512);
    assert(tcS1.drop_bridges == 0 && tc1845.drop_bridges == 0 && tc1906.drop_bridges == 0 &&
           tcJ2.drop_bridges == 0 && tcL47.drop_bridges == 0 && tcEm.drop_bridges == 0);
  }

  if (deep_mode || part4_mode) {
    cout << "\n=== PART 4 (--deep/--part4): Unbounded-Oscillation Cap-48 Search (cap_states=2.5M) ==="
         << endl;
    BridgeResult uJ1 =
        run_bridge_search("J1 (unbounded cap=48)", J1, 48, 1000, 2500000, false, true);
    assert(uJ1.collapsed && uJ1.min_syl == 0);
    BridgeResult uS1 =
        run_bridge_search("S1_44 (unbounded cap=48)", S1_44, 48, 1000, 2500000, false, true);
    BridgeResult u1845 =
        run_bridge_search("#1845 (unbounded cap=48)", C1845, 48, 1000, 2500000, false, true);
    BridgeResult u1906 =
        run_bridge_search("#1906 (unbounded cap=48)", C1906, 48, 1000, 2500000, false, true);
    BridgeResult uJ2 =
        run_bridge_search("J2 (unbounded cap=48)", J2, 48, 1000, 2500000, false, true);
    BridgeResult uEm =
        run_bridge_search("E_- (unbounded cap=48)", E_MINUS, 48, 1000, 2500000, false, true);
    BridgeResult uL47 =
        run_bridge_search("L47 (unbounded cap=48)", L47, 48, 1000, 2500000, false, true);
    assert(!uS1.collapsed && uS1.exhausted && uS1.min_syl == 36 && uS1.unique_states == 197463);
    assert(!u1845.collapsed && u1845.exhausted && u1845.min_syl == 36 &&
           u1845.unique_states == 173433);
    assert(!u1906.collapsed && u1906.exhausted && u1906.min_syl == 36 &&
           u1906.unique_states == 173433);
    assert(!uJ2.collapsed && uJ2.exhausted && uJ2.min_syl == 36 && uJ2.unique_states == 698324);
    assert(!uEm.collapsed && uEm.exhausted && uEm.min_syl == 36 && uEm.unique_states == 119307);
    assert(!uL47.collapsed && uL47.exhausted && uL47.min_syl == 36 && uL47.unique_states == 477997);
  }

  cout << "\nALL SYLLABLE BRIDGE & DECAGON STALLINGS AUDITS PASSED." << endl;
  return 0;
}
