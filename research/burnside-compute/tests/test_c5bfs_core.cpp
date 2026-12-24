// Unit tests for c5bfs.cpp internals & regressions:
//   1. Early-aborted O(n) canon(w) vs brute-force canon across 600 words.
//   2. 64-move A-shear equivariance across all 16 diagonal power scalings (x^s0, y^s1).
//   3. Untruncated p=1..n literal prefix P-moves (including codex-2f29's 50-syllable p=24 cascade)
//      plus --exact-p 1-syllable partial boundary merges and 3-syllable stemmed powers
//      (codex-2f29's (b^2 a^3 b^2)^5 on 1111111111@20, codex-8e3d's (a b a b^3)^-5 on 1111111111@22
//      and (a b a b^2)^-5 on J_2@48).
//   4. Non-vacuous T-move HWW table edge assertion (t_cnt >= 1) + R(2,5) kernel soundness + validWord checks.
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

// Reference P generator: multiply all five copies literally and check the
// ordered first witness of each distinct neighbor, including at the cap.
static void check_ordered_p(const string &st, int cap, bool exact) {
  vector<Succ> out;
  expand_state(st, {false, exact, cap, nullptr, nullptr}, out);
  set<string> seen{st};
  size_t next = 0;
  W rot = fromDigits(st);
  const int n = int(rot.size());
  for (int i = 0; i < n; ++i) {
    auto try_root = [&](const W &root) {
      W s;
      for (int k = 0; k < 5; ++k)
        for (int c : root) linPush(s, c);
      for (int c : rot) linPush(s, c);
      W reduced = cyc(s);
      if (int(reduced.size()) > cap) return;
      string key = canon(reduced);
      if (!seen.insert(key).second) return;
      assert(next < out.size());
      const auto &edge = out[next++];
      assert(edge.tag == 'P' && edge.s == key);
      assert(edge.witness == "rot=" + to_string(i) + " mult=(" + sylsToF2(root) + ")^5");
    };
    for (int p = 1; p <= n; ++p) {
      W root(rot.begin(), rot.begin() + p);
      try_root(invw(root));
      if (!exact || p == 1) continue;
      for (int e = 1; e <= 4; ++e) {
        if (e == Ex(rot[p - 1])) continue;
        root.back() = uint8_t(mk(G(rot[p - 1]), e));
        try_root(invw(root));
      }
    }
    if (exact) {
      for (int len = 2; len <= (cap >= n + 6 ? 3 : 2); ++len)
        for (int g = 0; g < 2; ++g)
          for (int a = 1; a <= 4; ++a)
            for (int b = 1; b <= 4; ++b) {
              W root{uint8_t(mk(g, a)), uint8_t(mk(1 - g, b))};
              if (len == 2) try_root(root);
              else
                for (int c = 1; c <= 4; ++c)
                  if ((a + c) % 5) try_root({root[0], root[1], uint8_t(mk(g, c))});
            }
    }
    rotate(rot.begin(), rot.begin() + 1, rot.end());
  }
  for (; next < out.size(); ++next) assert(out[next].tag != 'P');
}

int main() {
  mt19937 rng(20261223);

  cout << "[test_c5bfs_core] 1. Testing early-aborted O(n) canon(w) & single-alphabet validWord/parseWord ...\n";
  for (int it = 0; it < 600; ++it) {
    int n = 2 * (1 + int(rng() % 24));
    W w;
    for (int j = 0; j < n; ++j) w.push_back(uint8_t(mk(j & 1, 1 + int(rng() % 4))));
    assert(canon(w) == brute_canon(w));
  }
  assert(validWord("aabAB"));
  assert(validWord("xxyXY"));
  assert(validWord("1234"));
  assert(!validWord(""));
  assert(!validWord("0"));
  assert(!validWord("abxY"));
  assert(!validWord("100aA"));
  W j2_ab = parseWord("AABabbabAbbABaabABABaBBabAbABababABBABaBab");
  W j2_xy = parseWord("XXYxyyxyXyyXYxxyXYXYxYYxyXyXYxyxyXYYXYxYxy");
  assert(j2_ab.size() == 36 && j2_xy.size() == 36);
  assert(canon(j2_ab) == canon(j2_xy));

  cout << "[test_c5bfs_core] 2. Testing 64-move A-shear equivariance across ALL 16 (x^s0, y^s1) gauges on J_2 & random words ...\n";
  W j2 = parseWord("aabABABaBBabAbABababABBABaBabAABabbabAbbAB");
  assert(j2.size() == 36);
  set<string> base_j2_A = extract_A_neighbors_raw(j2, 160);
  set<string> base_j2_A_tight = extract_A_neighbors_raw(j2, 46);
  assert(base_j2_A.size() >= 16);
  for (int s0 = 1; s0 <= 4; ++s0) {
    for (int s1 = 1; s1 <= 4; ++s1) {
      W j2_scaled = rescale_word(j2, s0, s1);
      assert(canon(j2_scaled) == canon(j2));
      assert(extract_A_neighbors_raw(j2_scaled, 160) == base_j2_A);
      assert(extract_A_neighbors_raw(j2_scaled, 46) == base_j2_A_tight);
    }
  }

  cout << "[test_c5bfs_core] 3. Testing untruncated P-moves + exact-P cascade/partial-merge/stemmed regressions ...\n";
  // (a) Exhaust all prefixes of even words up to six syllables, including
  // the n=4,k=n-1 folding boundary in SyllableBridgeAndDecagonAudit.cpp.
  for (int n : {2, 4, 6})
    for (int bits = 0; bits < (1 << (2 * n)); ++bits) {
      W rot;
      for (int j = 0; j < n; ++j) rot.push_back(uint8_t(mk(j & 1, 1 + ((bits >> (2 * j)) & 3))));
      for (int p = 2; p <= n; ++p)
        for (int e = 1; e <= 4; ++e) {
          W root(rot.begin(), rot.begin() + p);
          root.back() = uint8_t(mk(G(rot[p - 1]), e));
          W s, inverse = invw(root);
          for (int k = 0; k < 5; ++k)
            for (int c : inverse) linPush(s, c);
          for (int c : rot) linPush(s, c);
          W reduced = cyc(s);
          if (reduced != rot) assert(!skip_prefix(rot, p, root.back(), int(reduced.size())));
        }
    }

  for (int it = 0; it < 25; ++it) {
    int n = 2 * (6 + int(rng() % 14));
    W w;
    for (int j = 0; j < n; ++j) w.push_back(uint8_t(mk(j & 1, 1 + int(rng() % 4))));
    check_ordered_p(canon(w), n + 6, false);
  }
  for (int slack : {0, 5, 6, 8, 10, 12}) check_ordered_p(canon(j2), 36 + slack, true);
  check_ordered_p("1111111111", 22, true);
  check_ordered_p("11441144114411441144", 26, true);

  // (b) Regression 1 (codex-2f29 & codex-8e3d): 50-syllable p=24 cyclic cascade at cap 56
  {
    const string st50 = "11111111122244444444412311111111122422444444444123";
    const string want50 = "11111111122244444444412311111111122244444444412423";
    assert(st50.size() == 50);
    for (bool ep : {false, true}) {
      check_ordered_p(st50, 56, ep);
      ExpandConfig cfg{false, ep, 56, nullptr, nullptr};
      vector<Succ> out;
      expand_state(st50, cfg, out);
      bool hit = false;
      for (const auto &x : out)
        if (x.s == want50) hit = true;
      assert(hit);
    }
  }

  // (c) Regression 2 (codex-2f29): 3-syllable stemmed root (b^2 a^3 b^2)^5 on 1111111111 at cap 20
  {
    ExpandConfig cfg{false, true, 20, nullptr, nullptr};
    vector<Succ> out;
    expand_state("1111111111", cfg, out);
    bool hit = false;
    for (const auto &x : out)
      if (x.s == "11111111122424242423") hit = true;
    assert(hit);
  }

  // (d) Regression 3 (codex-8e3d): 1-syllable partial boundary merge on 1111111111@22 and J_2@48
  {
    ExpandConfig cfg22{false, true, 22, nullptr, nullptr};
    vector<Succ> out22;
    expand_state("1111111111", cfg22, out22);
    bool hit22 = false;
    for (const auto &x : out22)
      if (x.s == "1111134442444244424443") hit22 = true;
    assert(hit22);

    ExpandConfig cfg48{false, true, 48, nullptr, nullptr};
    vector<Succ> out48;
    expand_state("111142441411444412114144214344131134", cfg48, out48);
    bool hit48 = false;
    for (const auto &x : out48)
      if (x.s == "111112111211121113244241121431141443411114414113") hit48 = true;
    assert(hit48);
  }

  cout << "[test_c5bfs_core] 4. Testing non-vacuous T-move emission (t_cnt >= 1) & R(2,5) kernel soundness ...\n";
  hww34::Collector col;
  col.init(2);
  HWWLookupTable tab;
  tab.build(col, 6, 2, nullptr);

  // Build an explicit R(2,5)-trivial word with a guaranteed T-edge at table depth m=6:
  // J_1 * (ab)^5 has (ab)^3 (6 syllables) replaceable by non-fifth-power R(2,5)-equivalent 6-syllable words,
  // or test J_2 at m=6 cap=52 where length-increasing |u|+|u'|<=34 replacements emit genuine T-edges!
  ExpandConfig tcfg{true, false, 52, &col, &tab};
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
  assert(t_cnt >= 1);

  // A 30 -> 0 window is allowed by |u|+|u'| <= 34. This is a T edge
  // even though our independent construction uses three ordinary fifths.
  {
    const string part = "ababababab";
    const string start = canon(parseWord(part + "aBaBaBaBaB" + part +
                                         "aabABABaBBabAbABababABBABaBabAABabbabAbbAB"));
    assert(start.size() == 66);
    vector<Succ> next;
    expand_state(start, {true, false, 66, &col, &tab}, next);
    const string goal = canon(j2);
    assert(any_of(next.begin(), next.end(), [&](const Succ &x) { return x.tag == 'T' && x.s == goal; }));
  }

  cout << "[test_c5bfs_core] ALL C++ C5BFS UNIT TESTS PASSED! (emitted " << t_cnt << " verified T-edges)\n";
  return 0;
}
