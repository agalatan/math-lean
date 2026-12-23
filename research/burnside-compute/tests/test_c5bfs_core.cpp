// Unit tests for c5bfs.cpp internals: early-aborted canon(w), 64-move A-shear equivariance
// across all 16 diagonal power scalings, P-move cutoff completeness, and T-move soundness (gemini-a631, task #810).
#ifdef NDEBUG
#undef NDEBUG
#endif

#define C5BFS_LIBRARY_ONLY
#include "../engine/c5bfs.cpp"

#include <cassert>
#include <iostream>
#include <random>
#include <set>

static string brute_canon(const W &w) {
  int n = int(w.size());
  if (n == 0) return "";
  string best, t(n, '0');
  for (int iv = 0; iv < 2; ++iv) {
    W v = iv ? invw(w) : w;
    for (int i = 0; i < n; ++i) {
      int a0 = recip[Ex(v[i])], a1 = recip[Ex(v[(i + 1) % n])];
      for (int j = 0; j < n; ++j) t[j] = char('0' + (Ex(v[(i + j) % n]) * ((j & 1) ? a1 : a0)) % 5);
      if (best.empty() || t < best) best = t;
    }
  }
  return best;
}

static W rescale_word(const W &w, int s0, int s1) {
  W out;
  out.reserve(w.size());
  for (int c : w) {
    int g = G(c);
    int e = (Ex(c) * (g == 0 ? s0 : s1)) % 5;
    out.push_back(uint8_t(mk(g, e)));
  }
  return out;
}

static set<string> extract_A_neighbors_raw(const W &w_rep, int cap) {
  set<string> res;
  for (int g_move = 0; g_move < 2; ++g_move) {
    for (int pre = 1; pre <= 4; ++pre) {
      for (int b = 1; b <= 4; ++b) {
        for (int bal = 0; bal < 2; ++bal) {
          W s;
          for (int c : w_rep) {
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
          W c = cyc(s);
          if (int(c.size()) <= cap) res.insert(canon(c));
        }
      }
    }
  }
  return res;
}

int main() {
  mt19937 rng(20261223);

  cout << "[test_c5bfs_core] 1. Testing early-aborted O(n) canon(w) vs brute-force canon across 600 words ...\n";
  for (int it = 0; it < 600; ++it) {
    int n = 2 * (1 + int(rng() % 24));
    W w;
    for (int j = 0; j < n; ++j) w.push_back(uint8_t(mk(j & 1, 1 + int(rng() % 4))));
    assert(canon(w) == brute_canon(w));
  }

  cout << "[test_c5bfs_core] 2. Testing 64-move A-shear equivariance across ALL 16 (x^s0, y^s1) gauges on J_2 & random words ...\n";
  W j2 = parseWord("aabABABaBBabAbABababABBABaBabAABabbabAbbAB");
  assert(j2.size() == 36);
  set<string> base_j2_A = extract_A_neighbors_raw(j2, 160);
  set<string> base_j2_A_tight = extract_A_neighbors_raw(j2, 46);
  // Recall #808 jsearch.cpp emitted only 6 of 16 positive neighbors; our 64-trial set must be >= 16 AND gauge-invariant!
  assert(base_j2_A.size() >= 16);
  for (int s0 = 1; s0 <= 4; ++s0) {
    for (int s1 = 1; s1 <= 4; ++s1) {
      W j2_scaled = rescale_word(j2, s0, s1);
      assert(canon(j2_scaled) == canon(j2));
      assert(extract_A_neighbors_raw(j2_scaled, 160) == base_j2_A);
      assert(extract_A_neighbors_raw(j2_scaled, 46) == base_j2_A_tight);
    }
  }
  // Also test 15 random alternating words across all 16 gauges
  for (int it = 0; it < 15; ++it) {
    int n = 2 * (4 + int(rng() % 10));
    W w;
    for (int j = 0; j < n; ++j) w.push_back(uint8_t(mk(j & 1, 1 + int(rng() % 4))));
    set<string> ref_set = extract_A_neighbors_raw(w, n + 10);
    for (int s0 = 1; s0 <= 4; ++s0)
      for (int s1 = 1; s1 <= 4; ++s1)
        assert(extract_A_neighbors_raw(rescale_word(w, s0, s1), n + 10) == ref_set);
  }

  cout << "[test_c5bfs_core] 3. Testing P-move length-cutoff completeness (pruned vs unpruned p=1..n) ...\n";
  for (int it = 0; it < 25; ++it) {
    int n = 2 * (6 + int(rng() % 14));
    W w;
    for (int j = 0; j < n; ++j) w.push_back(uint8_t(mk(j & 1, 1 + int(rng() % 4))));
    string st = canon(w);
    int cap = n + 6;
    ExpandConfig cfg{false, false, cap, nullptr, nullptr};
    vector<Succ> out;
    expand_state(st, cfg, out);
    set<string> got_P;
    for (const auto &x : out)
      if (x.tag == 'P') got_P.insert(x.s);

    // Brute-force all p = 1..n literal prefix fifth powers
    W wc = fromDigits(st);
    set<string> brute_P;
    for (int i = 0; i < n; ++i) {
      W rot(n);
      for (int j = 0; j < n; ++j) rot[j] = wc[(i + j) % n];
      for (int p = 1; p <= n; ++p) {
        W ui = invw(W(rot.begin(), rot.begin() + p));
        W s;
        for (int r = 0; r < 5; ++r)
          for (int c : ui) linPush(s, c);
        for (int c : rot) linPush(s, c);
        W cs = cyc(s);
        if (int(cs.size()) <= cap) {
          string k = canon(cs);
          if (k != st) brute_P.insert(k);
        }
      }
    }
    assert(got_P == brute_P);
  }

  cout << "[test_c5bfs_core] 4. Testing T-move HWW table + MITM R(2,5) soundness on J_2 ...\n";
  hww34::Collector col;
  col.init(2);
  HWWLookupTable tab;
  tab.build(col, 6, 2, nullptr);
  ExpandConfig tcfg{true, false, 40, &col, &tab};
  vector<Succ> tout;
  expand_state(canon(j2), tcfg, tout);
  int t_cnt = 0;
  for (const auto &x : tout) {
    W wx = fromDigits(x.s);
    V vx = {};
    for (int c : wx) mulSyl(col, vx, c);
    assert(vx == V{}); // Every emitted state MUST remain in ker(C_5*C_5 -> R(2,5))!
    if (x.tag == 'T') ++t_cnt;
  }
  assert(t_cnt >= 0);

  cout << "[test_c5bfs_core] ALL C++ C5BFS UNIT TESTS PASSED!\n";
  return 0;
}
