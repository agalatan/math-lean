// Unit tests for hww34.hpp, central33.hpp, and bbeam.cpp internals (gemini-a631, task #810).
#ifdef NDEBUG
#undef NDEBUG
#endif

#define BBEAM_LIBRARY_ONLY
#include "../engine/bbeam.cpp"

#include <cassert>
#include <iostream>
#include <map>
#include <random>

// Separate truncated-polynomial walk. Compute the inverse via division
// by (1+X) or (1+Y) in increasing degree. Keep actual coefficients as edge
// keys so this check shares neither state IDs nor undo code with the solver.
static int reference_fox(int degree, const string &word) {
  using State = array<int, 32>;
  State v{};
  v[1] = 1;
  map<pair<State, int>, int> edges;
  for (unsigned char c : word) {
    const int g = c & 1;
    if (c < 2) ++edges[{v, g}];
    State before = v;
    for (int j = 2 + g; j < (2 << degree); j += 2)
      v[j] = (5 + before[j] + (c < 2 ? before[j/2] : -v[j/2])) % 5;
    if (c >= 2) --edges[{v, g}];
  }
  int norm = 0;
  for (const auto &edge : edges) norm += abs(edge.second);
  return norm;
}

static void check_fox(int degree, const BurnsideQuotientDFA &dfa) {
  IncrementalFoxWorkspace ws(dfa.num_states);
  vector<uint32_t> prefix;
  mt19937 gen(837);
  // burnside-rank/Finiteness/Lift/Natural.md. This 182-letter test
  // already has zero Fox flow before a single fifth-power move.
  const string u = encode_str("BAbABabABaabABAbaBabABabABAbaBAbaaBAbABabaBAba");
  const string v = encode_str("B") + u + encode_str("b");
  const string left = free_reduce(u + v), right = free_reduce(v + u);
  const string gap = free_reduce(left + inv_word(right));
  assert(cyc_reduce(gap).size() == 182 && reference_fox(degree, gap) == 0);
  assert(ws.seed_parent(dfa, left, prefix, &right) == 0);
  assert(FrontierDistance(true, right).distance(left) == gap.size());
  assert(FrontierDistance(false, right).distance(left) == free_reduce(inv_word(left) + right).size());
  for (int trial = 0; trial < 60; ++trial) {
    string w, root;
    for (int i = 0; i < 50; ++i) w += char(gen() % 4);
    for (int i = 0; i < 1 + trial % 18; ++i) root += char(gen() % 4);
    const string fifth = root + root + root + root + root;
    const auto cut = gen() % (w.size() + 1);
    const string other = w.substr(0, cut) + fifth + w.substr(cut);
    const int norm = reference_fox(degree, w);
    assert(ws.seed_parent(dfa, w, prefix) == norm);
    assert(ws.eval_delta(dfa, prefix[cut], fifth) == reference_fox(degree, other));
    assert(ws.eval_word_fresh(dfa, other) == reference_fox(degree, other));
    assert(ws.seed_parent(dfa, w, prefix, &other) == reference_fox(degree, w + inv_word(other)));
    for (int repeat = 0; repeat < 3; ++repeat) assert(ws.eval_delta(dfa, prefix[cut], fifth) == 0);
  }
  // Net flow on each of five edges just exceeds signed 16-bit range.
  for (char g : {char(0), char(2)}) {
    const string u(5*16384, g), v(5*16385, char(g ^ 2));
    assert(ws.seed_parent(dfa, u, prefix, &v) == 163845);
    assert(ws.eval_word_fresh(dfa, u + inv_word(v)) == 163845);
    assert(ws.eval_delta(dfa, 0, string(5, g)) == 163850);
    assert(ws.eval_delta(dfa, 0, string(5, char(g ^ 2))) == 163840);
  }
}

static string brute_least_rot(const string &w) {
  if (w.empty()) return "";
  string best = w;
  for (size_t i = 1; i < w.size(); ++i) {
    string r = w.substr(i) + w.substr(0, i);
    if (r < best) best = r;
  }
  return best;
}

static int scratch_fox_l1(const BurnsideQuotientDFA &dfa, const string &w) {
  IncrementalFoxWorkspace ws(dfa.num_states);
  vector<uint32_t> pref;
  return ws.seed_parent(dfa, w, pref);
}

// Compare with scalar scores and replay each balancing turn in the free group.
static void check_word(const string &w) {
  auto cyclic = repeat_scores<true>(w);
  assert(cyclic.periodic == periodic_bonus(w, true));
  assert(cyclic.repeats == lag3_and_repeat_bonus(w));
  assert(repeat_scores<false>(w).periodic == periodic_bonus(w, false));

  string literal = free_reduce(w);
  vector<LinearTurn> path;
  auto balanced = balance_linear(literal, &path);
  assert(balanced.turns == int(path.size()));
  for (const auto &turn : path) {
    assert(turn.root.size() == 1 && turn.pos >= 0 && turn.pos <= int(literal.size()));
    literal.insert(turn.pos, 5, inv_word(turn.root)[0]);
    literal = free_reduce(literal);
    assert(int(literal.size()) == turn.length);
  }
  assert(literal == balanced.word);
  assert(balance_linear(literal).turns == 0);
  assert(int(literal.size()) <= 2 * c5_syllable_count(literal, false));
}

static void test_scores_and_turns() {
  for (int n = 0; n <= 7; ++n) {
    for (int bits = 0; bits < (1 << (2 * n)); ++bits) {
      string w;
      for (int j = 0; j < n; ++j) w.push_back(char((bits >> (2 * j)) & 3));
      check_word(w);
    }
  }
  mt19937 gen(836);
  for (int n : {8, 24, 42, 63, 64, 65, 95, 127, 128, 129, 182, 255, 256, 257}) {
    for (int p = 1; p <= n; ++p) {
      string w;
      for (int j = 0; j < n; ++j) w.push_back(j < p ? char(gen() & 3) : w[j - p]);
      check_word(w);
      w[gen() % n] ^= 2;  // Break a run, including runs crossing the cyclic cut.
      check_word(w);
    }
  }
  // Long scorer (#887). Sweep all final chunk widths, including
  // repeated blocks spanning a 51-bit boundary and the cyclic seam.
  auto compare = [](const string &w) {
    auto c = repeat_scores<true>(w), l = repeat_scores<false>(w);
    assert(c.periodic == periodic_bonus(w, true));
    assert(c.repeats == lag3_and_repeat_bonus(w));
    assert(l.periodic == periodic_bonus(w, false) && l.repeats == 0);
  };
  for (int n = 257; n <= 307; ++n) {
    string random(n, 0);
    for (char &c : random) c = char(gen() & 3);
    compare(random);
    for (int p = 1; p <= 13; ++p) {
      string w = random;
      for (int i = p; i < n; ++i) w[i] = w[i - p];
      compare(w);
      for (int j : {0, 50, 51, n - 1}) {
        w[j] ^= 2;
        compare(w);
        w[j] ^= 2;
      }
    }
  }
  for (int n : {1104, 1184, 2378, 2512, 3576, 3752, 9520}) {
    string w(n, 0);
    compare(w);
    w[n / 2] = 1;
    compare(w);
    for (char &c : w) c = char(gen() & 3);
    compare(w);
  }
}

// Compare the transported cut with an independent literal insertion,
// including cases in which either anchor cancels across the cut.
static void test_forward_mirror(const hww34::Collector &hww,
                                const central33::CentralCollector &c33) {
  const string left = encode_str("AbbABaabABABaBBabAbAB");
  const string right = encode_str("BABBAbaaBAbAbabbaBABA");
  const string B = encode_str("B");
  const LinearMirror f{{0, 3, 2, 1}, false, B, B};
  assert(f(left) == right && f(right) == left);
  assert(LinearJoins(left, right, false).mirrors.empty());
  auto joins = LinearJoins(left, right, true);
  assert(any_of(joins.mirrors.begin(), joins.mirrors.end(), [&](const auto &m) {
    return !m.backwards && m.map == f.map && m.left == B && m.right == B;
  }));
  auto insert = [](string w, int cut, const string &root) {
    for (int i = 0; i < 5; ++i) w.insert(cut, inv_word(root));
    return free_reduce(w);
  };
  vector<string> words;
  for (int len = 0; len <= 4; ++len) {
    for (int mask = 0; mask < (1 << (2 * len)); ++mask) {
      string w;
      for (int j = 0; j < len; ++j) w.push_back(char((mask >> (2 * j)) & 3));
      if (free_reduce(w) == w) words.push_back(w);
    }
  }
  int count = 0, shorter = 0, longer = 0;
  for (const string &w : words) for (int cut = 0; cut <= int(w.size()); ++cut) {
    for (const string &root : words) {
      if (root.empty() || root.size() > 3) continue;
      const string target = insert(w, cut, root);
      auto t = f.transport(w, {cut, root, int(target.size())});
      assert(t.pos >= 0 && t.pos <= int(f(w).size()));
      assert(t.length == int(f(target).size()));
      assert(insert(f(w), t.pos, t.root) == f(target));
      assert(cyc_reduce(t.root).size() == cyc_reduce(root).size());
      shorter += t.root.size() < root.size();
      longer += t.root.size() > root.size();
      ++count;
    }
  }
  assert(count == 37908 && shorter == 156 && longer == 2184);

  // Both ends fit cap 5, but f(a^5) = B a^5 B needs cap 7.
  vector<HistoryNode> history(3);
  history[0].parent_idx = -1;
  for (int i : {1, 2}) {
    history[i].parent_idx = i - 1;
    history[i].s_root = encode_str(i == 1 ? "A" : "a");
  }
  history[1].word = encode_str("aaaaa");
  assert(!LinearTrace(history, 2, false).transform(f, 5));
  assert(LinearTrace(history, 2, false).transform(f, 7));

  // F(w) = A phi(w) exchanges a^7 and A^8. A new literal A^3 at
  // depth two meets the old balanced aa, with no turn left to balance A^3.
  {
    vector<HistoryNode> h(4);
    h[0].word = encode_str("aaaaaaa");
    h[1].word = encode_str("AAAAAAAA");
    h[0].parent_idx = h[1].parent_idx = -1;
    h[2].word = encode_str("aa");
    h[3].word = encode_str("AAA");
    h[2].parent_idx = 0;
    h[3].parent_idx = 2;
    h[2].s_root = h[3].s_root = encode_str("a");
    LinearJoins mixed(h[0].word, h[1].word, true);
    LinearJoins::Index own{{h[0].word, 0}, {h[3].word, 3}};
    // Isolate the older balanced index entry from any literal aa hit.
    mixed.extra[0].emplace(h[2].word, 0);
    assert(mixed.offer(h[3].word, 3, 0, 0, 8, own, {}, h));
    assert(mixed.proof[0]->end == mixed.proof[1]->end);
    assert(mixed.proof[0]->path.size() == 2 && mixed.proof[1]->path.size() == 1);
  }

  // Compare the offset used in tail pruning with direct recollection.
  auto tail = [&](const string &w) {
    return pack_heavy_tail(c33.coords_encoded(hww, w + inv_word(right)));
  };
  TailReflection affine(f, tail(left), hww, c33);
  for (const auto &r : central33::basis_roots_ascii()) {
    string w = insert(left, 4, encode_str(r));
    assert(affine(tail(w)) == tail(f(w)));
  }
}

int main() {
  // Compare both overlap indexes against literal free reduction. Include
  // interior edge splits, duplicated words, empty words and shared stems.
  {
    mt19937 gen(837);
    vector<string> words;
    for (int i = 0; i < 180; ++i) {
      string w;
      const int len = int(gen() % 30);
      for (int j = 0; j < len; ++j) w += char(gen() % 4);
      string p = i % 2 ? encode_str("abbAbaBab") : "";
      words.push_back(free_reduce(p + w + inv_word(p)));
    }
    FrontierDistance prefix(false, words[0]), suffix(true, words[0]);
    for (int n = 0; n < 90; ++n) {
      prefix.insert(words[n]);
      suffix.insert(words[n]);
      for (const string &w : words) {
        size_t a = 1000, b = 1000;
        for (int j = 0; j <= n; ++j) {
          a = min(a, free_reduce(inv_word(w) + words[j]).size());
          b = min(b, free_reduce(w + inv_word(words[j])).size());
        }
        assert(prefix.distance(w) == a);
        assert(suffix.distance(w) == b);
      }
    }
  }
  test_scores_and_turns();
  cout << "[test_bbeam_core] 1. Testing hww34::Collector fast vs slow multiplication & kernel benchmarks ...\n";
  hww34::Collector hww;
  hww.init(4);

  mt19937 rng(20261223);
  for (int it = 0; it < 200; ++it) {
    hww34::Vec a = {}, b = {};
    for (int step = 0; step < 30; ++step) {
      int g = 1 + (rng() & 1);
      hww.append_slow(a, g);
      hww.mul_gen(b, g);
      if (a != b) std::abort();
    }
  }

  const string J1 = encode_str("aabAABaBBabAbbABababABABaBabAbABabbabABBAB");
  const string J2 = encode_str("aabABABaBBabAbABababABBABaBabAABabbabAbbAB");
  const string Eplus = encode_str("aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB");
  const string Eminus = encode_str("aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB");
  const string W54 = encode_str("abaaBabaBaabaaBaabaBabaaBabABAAbABAbAABAAbAABAbABAAbAB");
  const string S76 = encode_str("ABabABabaBAbaBAbABabaBAAbaBAbaBabABabAABaabABAbaBabABabABAbaBAbaaBAbABabaBAb");

  assert(hww.is_trivial_encoded(J1));
  assert(hww.is_trivial_encoded(J2));
  assert(hww.is_trivial_encoded(Eplus));
  assert(hww.is_trivial_encoded(Eminus));
  assert(hww.is_trivial_encoded(W54));
  assert(hww.is_trivial_encoded(S76));
  assert(!hww.is_trivial_encoded(encode_str("abAB")));

  cout << "[test_bbeam_core] 2. Testing central33::CentralCollector (5^67 cover, O(33) step, and <theta> matrix) ...\n";
  central33::CentralCollector c33;
  c33.init(hww); // internally verifies all 33 basis fifth powers r_q^5 -> e_q!
  test_forward_mirror(hww, c33);
  // codex-8e3d, #861. Verify the projection on all real light moves,
  // then compare every table entry with a BFS using their actual deltas.
  {
    using central33::ZVec;
    const auto bricks = build_root_bricks(hww, c33, 5, true);
    assert(bricks.size() == 348);
    const vector<vector<int>> blocks{{13,14,16,17}, {19,20,21,22}, {15}, {18}};
    vector<set<vector<int>>> projected(4);
    set<string> exceptional;
    for (string base : {"AABAb", "AABab", "AAbAB", "AAbaB"}) {
      auto w = encode_str(base);
      for (auto r : {w, inv_word(w)})
        for (size_t i = 0; i < r.size(); ++i)
          exceptional.insert(r.substr(i) + r.substr(0, i));
    }
    assert(exceptional.size() == 40);
    for (const auto &rb : bricks) {
      auto z = c33.coords_encoded(hww, rb.s5_inv);
      assert(z == rb.z_delta);
      assert(bool(z[14] || z[16] || z[17]) == bool(exceptional.count(rb.s)));
      int parts = 0;
      for (int k = 0; k < 4; ++k) {
        vector<int> v;
        for (int i : blocks[k]) v.push_back(z[i]);
        if (any_of(v.begin(), v.end(), [](int x){return x != 0;})) {
          projected[k].insert(v);
          ++parts;
        }
      }
      assert(parts <= 1 && (parts == 0 || rb.p == 5));
    }
    const auto start = c33.coords_encoded(hww, J2);
    // Folding may change high slots via theta, never via slots below 13.
    for (int i = 13; i < 23; ++i)
      for (int j = 0; j < 13; ++j) assert(c33.theta_mat[i][j] == 0);
    for (bool first : {true,false}) {
      const string digits = first ? "2322011102" : "3011211043";
      string r = first ? encode_str("AABAAbaaBaabb") : inv_word(encode_str("AABAAbbaaBaab"));
      auto right = c33.coords_encoded(hww, r+r+r+r+r);
      auto projected_digits = [](const ZVec &v) {
        string out;
        for (int i = 13; i < 23; ++i) out.push_back(char('0' + v[i]));
        return out;
      };
      assert(projected_digits(start) == "2434110002");
      assert(projected_digits(right) == (first ? "2424124420" : "2414133411"));
      auto goal = start;
      for (int i = 0; i < 10; ++i) goal[13+i] = digits[i]-'0';
      light_meet::Guide guide, folded;
      guide.init(goal, c33, false);
      folded.init(goal, c33, true);
      assert(guide.measure(start) == (first ? 6 : 7));
      assert(guide.measure(right) == 7);
      light_meet::Guide direct;
      direct.init(right, c33, false);
      assert(direct.measure(start) == 7);
      assert(folded.measure(c33.step_z(goal, ZVec{}, true)) == 0);
      light_meet::Guide full, dual_full;
      full.init(goal, c33, false, true);
      dual_full.init(goal, c33, true, true);
      auto dual_goal = c33.step_z(goal, ZVec{}, true);
      assert(dual_full.measure(dual_goal) == 0);
      assert(full.measure(goal) == 0);
      auto upper = goal;
      for (int i = 0; i < 13; ++i) upper[i] = (upper[i] + 2) % 5;
      assert(full.measure(upper) == 260);
      assert(guide.measure(upper) == 0);
      for (int k = 0; k < 4; ++k) {
        map<ZVec,int> dist{{goal,0}};
        vector<ZVec> todo{goal};
        for (size_t t = 0; t < todo.size(); ++t) {
          const auto z = todo[t];
          assert(guide.measure(z) == dist.at(z));
          assert(guide.penalty(z) == 32 * dist.at(z));
          assert(full.penalty(z) == 64 * dist.at(z));
          auto dual = c33.step_z(z, ZVec{}, true);
          assert(folded.measure(z) == min(dist.at(z), guide.measure(dual)));
          for (const auto &delta : projected[k]) {
            auto next = z;
            for (size_t i = 0; i < delta.size(); ++i) {
              int q = blocks[k][i];
              next[q] = uint8_t((z[q] + delta[i]) % 5);
            }
            if (dist.emplace(next, dist.at(z)+1).second) todo.push_back(next);
          }
        }
        assert(dist.size() == (k < 2 ? 625 : 5));
      }
    }
  }

  // Verify Q_6 scalar obstruction vanishes on J1, J2, Eplus, Eminus, W54, S76
  for (const string &kw : {J1, J2, Eplus, Eminus, W54, S76}) {
    auto z = c33.coords_encoded(hww, kw);
    assert(central33::CentralCollector::scalar_q6(z) == 0);
  }
  // Regression (codex-2f29 #1 & gemini-6135 #2):
  // scalar_q6(z) = z[32] % 5 MUST vanish on ALL 32 basis fifth powers through length 6 (slots 0..31,
  // including slot 31 = "ABabAb") AND on ALL 1,104 cyclically reduced words |w| <= 6, while equal to 1 on slot 32!
  {
    const auto &broots = central33::basis_roots_ascii();
    for (int q = 0; q < 33; ++q) {
      string r_enc = encode_str(broots[q]);
      string r5;
      for (int k = 0; k < 5; ++k) r5 += r_enc;
      auto zq = c33.coords_encoded(hww, r5);
      assert(central33::CentralCollector::scalar_q6(zq) == (q == 32 ? 1 : 0));
    }
    int cyc_le6_count = 0;
    string cur_w;
    auto dfs_cyc6 = [&](auto &self, int target_len) -> void {
      if (int(cur_w.size()) == target_len) {
        if (inv_let(uint8_t(cur_w.front())) == int(uint8_t(cur_w.back()))) return;
        ++cyc_le6_count;
        string w5;
        w5.reserve(5 * target_len);
        for (int k = 0; k < 5; ++k) w5 += cur_w;
        auto zw = c33.coords_encoded(hww, w5);
        assert(central33::CentralCollector::scalar_q6(zw) == 0);
        return;
      }
      for (int c = 0; c < 4; ++c) {
        if (!cur_w.empty() && inv_let(uint8_t(cur_w.back())) == c) continue;
        cur_w.push_back(char(c));
        self(self, target_len);
        cur_w.pop_back();
      }
    };
    for (int L = 1; L <= 6; ++L) dfs_cyc6(dfs_cyc6, L);
    assert(cyc_le6_count == 1104);
  }
  // Verify [[E_+, b], E_+] lies in [N, N] <= [N, F_2] (ZERO central defect across all 33 coords),
  // whereas PR #807's S_76 = [U_46, w_12] has U_46, w_12 outside N and NONZERO Central33 gradient!
  {
    string eb = free_reduce(inv_word(Eplus) + encode_str("B") + Eplus + encode_str("b"));
    string comm_eplus = cyc_reduce(inv_word(eb) + inv_word(Eplus) + eb + Eplus);
    auto z_ce = c33.coords_encoded(hww, comm_eplus);
    assert(central33::CentralCollector::lee_cost(z_ce) == 0);
    auto z76 = c33.coords_encoded(hww, S76);
    assert(central33::CentralCollector::lee_cost(z76) > 0);
  }

  // Verify conjugation invariance, O(33) step_z exactness, and 33x33 theta_mat exactness on kernel words!
  vector<string> light_prims = enumerate_primitive_cyc_roots(5);
  assert(light_prims.size() == 41);
  vector<string> p6_prims = enumerate_primitive_cyc_roots(6);
  assert(p6_prims.size() == 99); // 41 (p<=5) + 58 (p=6: (732 - 4 - 8 - 24)/12 = 58)

  DeltaCache deltas;
  for (int trial = 0; trial < 40; ++trial) {
    string kw = (trial % 2 == 0) ? J2 : Eplus;
    // Conjugate kw by random 12-letter stem g: g * kw * g^-1
    string g;
    for (int j = 0; j < 12; ++j) g.push_back(char(rng() & 3));
    string conj_kw = cyc_reduce(g + kw + inv_word(g));
    assert(c33.coords_encoded(hww, kw) == c33.coords_encoded(hww, conj_kw));

    // Apply random brick s^-5 at random cut off, check step_z(..., false) and step_z(..., true)
    const string &s = p6_prims[rng() % p6_prims.size()];
    string s_inv = inv_word(s), s5_inv;
    for (int k = 0; k < 5; ++k) s5_inv += s_inv;
    int off = int(rng() % kw.size());
    string child = cyc_reduce(s5_inv + kw.substr(off) + kw.substr(0, off));

    auto z_kw = c33.coords_encoded(hww, kw);
    auto z_delta = c33.coords_encoded(hww, s5_inv);
    assert(fifth_delta(deltas, hww, c33, s, s5_inv) == z_delta);
    auto count = deltas.size();
    string rot = s.substr(1) + s.front(), rot5;
    for (int i = 0; i < 5; ++i) rot5 += rot;
    assert(fifth_delta(deltas, hww, c33, rot, inv_word(rot5)) == z_delta);
    assert(fifth_delta(deltas, hww, c33, inv_word(rot), rot5) == c33.coords_encoded(hww, rot5));
    assert(deltas.size() == count);
    assert(c33.step_z(z_kw, z_delta, false) == c33.coords_encoded(hww, child));
    assert(c33.step_z(z_kw, z_delta, true) == c33.coords_encoded(hww, theta_word(child)));
  }

  cout << "[test_bbeam_core] 3. Testing Duval canon_rot & W(B_2) mirror automorphisms (J_2 tau_b, W_54 tau_a) ...\n";
  for (int it = 0; it < 300; ++it) {
    int len = 1 + int(rng() % 55);
    string w;
    for (int j = 0; j < len; ++j) w.push_back(char(rng() & 3));
    w = cyc_reduce(w);
    assert(canon_rot(w) == brute_least_rot(w));
  }
  assert(canon_rot(tau_b_word(J1)) == canon_rot(inv_word(J1)));
  assert(canon_rot(tau_b_word(J2)) == canon_rot(inv_word(J2)));
  // W_54 has tau_a (a <-> A = {2, 1, 0, 3}) mirror symmetry!
  const array<uint8_t, 4> tau_a_enc = {2, 1, 0, 3};
  assert(canon_rot(apply_wb2_enc(tau_a_enc, W54)) == canon_rot(inv_word(W54)));

  // Regression check: verify all 7 emitted W(B_2) names in get_wb2_auts() spell the exact C++ permutations
  // and preserve inversion on every generator (ruling out the 'BaAb' vs 'BabA' bug)!
  const auto &wb2_all = get_wb2_auts();
  assert(wb2_all.size() == 7);
  const set<string> expected_names = {"aBAb", "AbaB", "ABab", "baBA", "BAba", "bABa", "BabA"};
  set<string> seen_names;
  for (const auto &pr : wb2_all) {
    string spelled;
    for (int k = 0; k < 4; ++k) spelled.push_back(let_to_char(pr.second[k]));
    assert(pr.first == spelled);
    seen_names.insert(pr.first);
    // phi(a)*phi(A) == 1 and phi(b)*phi(B) == 1 in F_2
    assert(free_reduce(apply_wb2_enc(pr.second, encode_str("aA"))).empty());
    assert(free_reduce(apply_wb2_enc(pr.second, encode_str("bB"))).empty());
  }
  assert(seen_names == expected_names);
  // Single-alphabet xyXY normalization check
  assert(encode_str("xXyYxy") == encode_str("aAbBab"));

  cout << "[test_bbeam_core] 4. Testing IncrementalFoxWorkspace O(5p) eval_delta + undo exactness ...\n";
  BurnsideQuotientDFA dfa3;
  dfa3.build(3);
  assert(dfa3.num_states == 3125U);
  check_fox(3, dfa3);
  {
    BurnsideQuotientDFA dfa4;
    dfa4.build(4);
    check_fox(4, dfa4);
  }

  IncrementalFoxWorkspace fws(dfa3.num_states);
  vector<uint32_t> pref;
  int base_j2 = fws.seed_parent(dfa3, J2, pref);
  assert(base_j2 == 42);

  for (int trial = 0; trial < 150; ++trial) {
    int i = int(rng() % J2.size());
    const string &s = light_prims[rng() % light_prims.size()];
    string s_inv = inv_word(s), s5_inv;
    for (int k = 0; k < 5; ++k) s5_inv += s_inv;
    int inc_l1 = fws.eval_delta(dfa3, pref[i], s5_inv);
    string child = cyc_reduce(s5_inv + J2.substr(i) + J2.substr(0, i));
    int full_l1 = scratch_fox_l1(dfa3, child);
    assert(inc_l1 == full_l1);
  }

  // Both representatives move. Seed-relative scores can exceed the current pair gap.
  {
    const string lhs0 = encode_str(string(15, 'a'));
    const string rhs0 = encode_str(string(20, 'b'));
    const string lhs = lhs0.substr(5);
    const string rhs = rhs0.substr(5);
    const string gap = free_reduce(lhs + inv_word(rhs));
    assert(fws.seed_parent(dfa3, lhs, pref, &rhs0) == 30);
    assert(fws.seed_parent(dfa3, rhs, pref, &lhs0) == 30);
    assert(gap.size() == 25 && fws.seed_parent(dfa3, gap, pref) == 25);
    // The representatives can also have equal edge counts and a nonempty gap.
    const string u = encode_str("aaaaabbbbbab"), v = encode_str("bbbbbaaaaaab");
    const string comm = free_reduce(u + inv_word(v));
    assert(comm.size() == 20 && fws.seed_parent(dfa3, comm, pref) == 0);
    assert(fws.seed_parent(dfa3, u, pref, &v) == 0);
  }

  cout << "[test_bbeam_core] 5. Testing c5_syllable_count, periodic_bonus, lag3_and_repeat_bonus & <theta> chain unfolding ...\n";
  assert(c5_syllable_count(J1, true) == 36);
  assert(c5_syllable_count(J2, true) == 36);
  assert(c5_syllable_count(encode_str("aaaaa"), false) == 0);
  // Independent circular rewriting for #865. Delete inverse pairs or
  // replace a triple ccc by two inverse letters, across any seam. The
  // output stops when every run has one or two letters.
  {
    auto circle = [](string s) {
      for (;;) {
        size_t k = 0;
        const size_t n = s.size();
        for (; k < n; ++k) {
          if (n >= 2 && s[0] == inv_let(s[1])) {
            s.erase(0, 2);
            break;
          }
          if (n >= 3 && s[0] == s[1] && s[0] == s[2]) {
            s.replace(0, 3, 2, char(inv_let(s[0])));
            break;
          }
          rotate(s.begin(), s.begin() + 1, s.end());
        }
        if (k == n) return canon_rot(s);
      }
    };
    auto check = [&](const string &w) {
      int length = -1;
      string key = "stale";
      int syllables = c5_syllable_count(w, true, &length, &key);
      assert(syllables == int(key.size()));
      string text;
      for (unsigned char c : key) {
        int e = c & 7;
        assert((c >> 3) <= 1 && e >= 1 && e <= 4);
        text.append(min(e, 5 - e), char((c >> 3) + (e >= 3 ? 2 : 0)));
      }
      assert(int(text.size()) == length && canon_rot(text) == circle(w));
      for (size_t j = 1; j < key.size(); ++j)
        assert(key <= key.substr(j) + key.substr(0, j));
      return key;
    };
    // Include unreduced words, empty input, and cyclic seams that join
    // nonempty residues or cancel an arbitrary number of whole syllables.
    for (int n = 0; n <= 8; ++n)
      for (unsigned code = 0; code < (1u << (2 * n)); ++code) {
        string w;
        for (int i = 0; i < n; ++i) w.push_back(char((code >> (2 * i)) & 3));
        check(w);
      }
    for (const string &seed : {J1, J2}) {
      const string key = check(seed);
      for (size_t j = 0; j < seed.size(); ++j) {
        const string w = seed.substr(j) + seed.substr(0, j);
        assert(check(w) == key);
        assert(check(encode_str("ababa") + w + encode_str("ABABAaaaaa")) == key);
      }
    }
  }
  // Rotation invariance of periodic_bonus (codex-2f29 PR#33 #3: a^40 b^5 vs a^39 b^5 a -> both 68!)
  {
    string w45_a = encode_str(string(40, 'a') + "bbbbb");
    string w45_b = encode_str(string(39, 'a') + "bbbbba");
    assert(canon_rot(w45_a) == canon_rot(w45_b));
    assert(periodic_bonus(w45_a, true) == 68);
    assert(periodic_bonus(w45_b, true) == 68);
    for (size_t r = 0; r < J2.size(); ++r) {
      string rot_j2 = J2.substr(r) + J2.substr(0, r);
      assert(periodic_bonus(rot_j2, true) == periodic_bonus(J2, true));
    }
  }
  assert(lag3_and_repeat_bonus(encode_str("abaabaab")) > lag3_and_repeat_bonus(encode_str("abABaBab")));
  // Exact repeat-bonus calibration regressions (codex-2f29 #2, codex-8e3d #4, gemini-6135 #1):
  assert(lag3_and_repeat_bonus(encode_str("aaaaaaaaaaaaaaa")) == 615);     // a^15 = 41 * 15
  assert(lag3_and_repeat_bonus(encode_str("abababababababababab")) == 480); // (ab)^10 = 24 * 20
  assert(lag3_and_repeat_bonus(encode_str("abababababab")) == 288);         // (ab)^6 = 24 * 12

  // Exercise the EXACT production `expand_cyclic_parent_production` loop directly (codex-8e3d PR#41 nonblocking #2):
  // Compare tight bounded max-heap retention vs unpruned cap=100000 on BOTH (ab)^10 and codex-2f29's J_2 step-4 parent!
  {
    vector<RootBrick> bricks_t;
    for (const string &pr : light_prims) {
      int p = int(pr.size());
      int min_m = (p <= 2) ? 1 : 2;
      set<string> rots;
      for (const string &u : {pr, inv_word(pr)}) {
        string uu = u + u;
        for (int j = 0; j < p; ++j) rots.insert(uu.substr(j, p));
      }
      for (const string &s : rots) {
        string si = inv_word(s), s5_inv;
        for (int k = 0; k < 5; ++k) s5_inv += si;
        bricks_t.push_back(RootBrick{s, s5_inv, p, min_m, c33.coords_encoded(hww, s5_inv)});
      }
    }
    vector<BrickTrieNode> trie_t(1);
    for (int bid = 0; bid < int(bricks_t.size()); ++bid) {
      const auto &rb = bricks_t[bid];
      int cur = 0;
      for (int d = 0; d < rb.min_match; ++d) {
        int c = uint8_t(rb.s[d % rb.p]);
        if (trie_t[cur].nxt[c] < 0) {
          trie_t[cur].nxt[c] = int(trie_t.size());
          trie_t.emplace_back();
        }
        cur = trie_t[cur].nxt[c];
      }
      trie_t[cur].brick_ids.push_back(bid);
    }

    auto verify_prod_heap = [&](const string &parent_ascii, int max_l, size_t tight_cap) {
      string pw = encode_str(parent_ascii);
      auto pz = c33.coords_encoded(hww, pw);
      unordered_map<string, int> own_m = {{canon_rot(pw), 0}}, opp_m;
      CyclicScoreWeights wt;
      auto run_with_cap = [&](size_t cap_v) {
        FlatSeenFilter seen_f;
        IncrementalFoxWorkspace fws_t(dfa3.num_states);
        vector<uint32_t> pref_t;
        unordered_map<string, central33::ZVec> dz_cache;
        vector<CyclicCand> loc_v, prio_v;
        expand_cyclic_parent_production(
            0, pw, pz, dfa3, hww, c33, bricks_t, trie_t, true, false, false, false,
            max_l, int(pw.size()), cap_v, wt, own_m, opp_m, seen_f, fws_t, pref_t, dz_cache, loc_v, prio_v);
        sort(loc_v.begin(), loc_v.end());
        return make_pair(loc_v, prio_v);
      };
      auto [loc_tight, prio_tight] = run_with_cap(tight_cap);
      auto [loc_full, prio_full] = run_with_cap(100000);
      assert(prio_tight.size() == prio_full.size());
      assert(loc_full.size() > tight_cap && loc_tight.size() == tight_cap);
      for (size_t idx = 0; idx < tight_cap; ++idx) {
        assert(loc_tight[idx].next_canon == loc_full[idx].next_canon);
        assert(loc_tight[idx].score == loc_full[idx].score);
      }
      return loc_tight;
    };

    verify_prod_heap("abababababababababab", 40, 8);
    // codex-2f29 PR#33 #1 exact J_2 step-4 parent (explicitly assert ABABA at cut 66 with score 48.01 inside top-12!)
    auto j2_top12 = verify_prod_heap(
        "aabABABaBBabAbbabbababbababbababbababbababbababbababbababbababababABBABaBabAABabbabAbbAB",
        110, 12);
    string want_ababa = encode_str("ABABA");
    bool saw_cut66_ababa = false;
    for (const auto &c : j2_top12) {
      if (c.rot_off == 66 && c.s_root == want_ababa) {
        assert(std::abs(c.score - 48.01) < 1e-6);
        saw_cut66_ababa = true;
      }
    }
    assert(saw_cut66_ababa);
  }

  // Unit-test emit_unfolded_cyclic_chain across a <theta>-flipped intermediate node!
  {
    string root_c = canon_rot(J2);
    string s_a = encode_str("a");
    string s5_inv = encode_str("AAAAA");
    // Step 1 on root_c at rot=3, then store theta-flipped canonical child in history[1]
    string raw1 = cyc_reduce(s5_inv + root_c.substr(3) + root_c.substr(0, 3));
    string th1 = canon_rot(theta_word(raw1));
    // Step 2 on th1 at rot=2 with root 'b'
    string s_b = encode_str("b");
    string sb5_inv = encode_str("BBBBB");
    string raw2 = cyc_reduce(sb5_inv + th1.substr(2) + th1.substr(0, 2));
    string c2 = canon_rot(raw2);

    vector<HistoryNode> hist;
    hist.push_back({-1, 0, "", root_c, 42, 36, {}, 0, 0, 0});
    hist.push_back({0, 3, s_a, th1, 43, 36, {}, 0, 1, 0});
    hist.push_back({1, 2, s_b, c2, 44, 36, {}, 0, 0, 0});

    ostringstream oss;
    string unfolded_end;
    emit_unfolded_cyclic_chain(oss, hist, 2, root_c, &unfolded_end);
    // unfolded_end must equal either c2 or canon_rot(theta_word(c2)) (specifically theta(c2) since 1 flip occurred!)
    assert(unfolded_end == canon_rot(theta_word(c2)));
  }

  // Round-5 Regressions (codex-2f29 #72 §1-2, codex-8e3d #75 §1 & §3.2):
  //   A. Central33 brick-span preflight: stock p<=5 + theta-closed specials (rank 27, z[25]=0) rejects
  //      Positive34 U_34 * V_29^-1 (z[25]=1), while p<=6 + specials (full rank 33) accepts!
  //   B. Exact depth-2 <theta>-quotient equivariance on J_2 at cap 72 (parents=888, reps=449,
  //      expand_all(all) == expand_all(reps) == 92782, missing=0, extra=0)!
  //   C. Nonclosed DFA walk Fox L1 score recomputed on canonical child (`abAbbbbb` -> `b` has Fox=1, not 3)!
  {
    auto build_stock_bricks = [&](int max_p, bool l_only) {
      vector<RootBrick> bks;
      DeltaCache deltas;
      set<string> seen_roots;
      auto add_fam = [&](const string &prim, int min_m) {
        set<string> rots;
        string th = theta_word(prim);
        for (const string &u : {prim, inv_word(prim), th, inv_word(th)}) {
          int p = int(u.size());
          string uu = u + u;
          for (int j = 0; j < p; ++j) rots.insert(uu.substr(j, p));
        }
        for (const string &s : rots) {
          if (!seen_roots.insert(s).second) continue;
          string si = inv_word(s), s5_inv;
          for (int k = 0; k < 5; ++k) s5_inv += si;
          auto delta = c33.coords_encoded(hww, s5_inv);
          assert(fifth_delta(deltas, hww, c33, s, s5_inv, true) == delta);
          bks.push_back(RootBrick{s, s5_inv, int(s.size()), min_m, delta});
        }
      };
      int eff_p = l_only ? min(max_p, 5) : max_p;
      for (const string &pr : enumerate_primitive_cyc_roots(eff_p)) {
        int p = int(pr.size());
        add_fam(pr, (p <= 2) ? 1 : (p <= 5 ? 2 : 3));
      }
      if (!l_only) {
        for (const string &ha : {string("AABAAbaaBaabb"), string("AABAAbbaaBaab"), string("AABabab"),
                                 string("AAbABAbAbb"), string("AABaBab"), string("AABAbABABB"),
                                 string("AABAbaBaaB"), string("ABaBBaBBBab")}) {
          string enc = encode_str(ha);
          add_fam(enc, max(4, int(enc.size()) - 3));
        }
      }
      vector<BrickTrieNode> tr(1);
      for (int bid = 0; bid < int(bks.size()); ++bid) {
        const auto &rb = bks[bid];
        int cur = 0;
        for (int d = 0; d < rb.min_match; ++d) {
          int c = uint8_t(rb.s[d % rb.p]);
          if (tr[cur].nxt[c] < 0) {
            tr[cur].nxt[c] = int(tr.size());
            tr.emplace_back();
          }
          cur = tr[cur].nxt[c];
        }
        tr[cur].brick_ids.push_back(bid);
      }
      return make_pair(bks, tr);
    };

    auto pr5 = build_stock_bricks(5, false);
    const auto &bks5 = pr5.first;
    const auto &tr5 = pr5.second;
    auto pr6 = build_stock_bricks(6, false);
    const auto &bks6 = pr6.first;
    vector<central33::ZVec> del5, del6;
    for (const auto &rb : bks5) {
      assert(rb.z_delta[25] == 0);
      del5.push_back(rb.z_delta);
    }
    int nz25_6 = 0;
    for (const auto &rb : bks6) {
      if (rb.z_delta[25] != 0) ++nz25_6;
      del6.push_back(rb.z_delta);
    }
    assert(nz25_6 == 48);

    // Positive34 U_POS34 / V_POS29 and Shlepkin S_1 S1_LHS / S1_RHS
    string diff_pos34 = free_reduce(
        encode_str("bbbaabbbababbbaabbbababbaaabbababb") +
        inv_word(encode_str("ababbaaabbababbbaabbbababbbaa")));
    assert(hww.is_trivial_encoded(diff_pos34));
    auto z_pos34 = c33.coords_encoded(hww, diff_pos34);
    assert(z_pos34[25] == 1);
    assert(!in_central33_brick_span(del5, z_pos34));
    assert(in_central33_brick_span(del6, z_pos34));

    string diff_s1 = free_reduce(
        encode_str("abbabaababbaabababbaababbabaab") +
        inv_word(encode_str("bababaabbaabbababaabbaabbababa")));
    assert(hww.is_trivial_encoded(diff_s1));
    auto z_s1 = c33.coords_encoded(hww, diff_s1);
    assert(z_s1[25] == 2);
    assert(!in_central33_brick_span(del5, z_s1));
    assert(in_central33_brick_span(del6, z_s1));

    // Exact depth-2 <theta>-quotient equivariance on J_2 at cap 72!
    {
      FlatSeenFilter seen;
      IncrementalFoxWorkspace fw(dfa3.num_states);
      vector<uint32_t> pref;
      unordered_map<string, central33::ZVec> dyn;
      unordered_map<string, int> empty_m;
      CyclicScoreWeights wt;
      auto neighbors = [&](const string &w, bool quotient) {
        seen.clear();
        vector<CyclicCand> heap, priority;
        expand_cyclic_parent_production(
            0, w, {}, dfa3, hww, c33, bks5, tr5, false, quotient, false, false,
            72, 0, 999999, wt, empty_m, empty_m, seen, fw, pref, dyn, heap, priority);
        assert(heap.size() < 999999);
        set<string> keys;
        for (const auto &c : heap) keys.insert(c.next_canon);
        for (const auto &c : priority) keys.insert(c.next_canon);
        return keys;
      };
      const string start_j2 = canon_rot(J2);
      auto all_p = neighbors(start_j2, false);
      auto rep_p = neighbors(start_j2, true);
      assert(all_p.size() == 888 && rep_p.size() == 449);
      auto expand_layer = [&](const set<string> &layer) {
        set<string> reached = rep_p;
        reached.insert(start_j2);
        for (const string &u : layer) {
          auto ch = neighbors(u, true);
          reached.insert(ch.begin(), ch.end());
        }
        return reached;
      };
      auto full_d2 = expand_layer(all_p);
      auto quot_d2 = expand_layer(rep_p);
      assert(full_d2.size() == 92782 && quot_d2.size() == 92782);
      assert(full_d2 == quot_d2);
    }

    // Route 4 (Task #835): compact33 brick profile (full F_5^33 rank in far fewer bricks than max_trie_p=6)
    // and sound admissible HeavyTailReachTable lower bounds!
    {
      auto bks_c33 = build_root_bricks(hww, c33, 5, false, "compact33");
      assert(bks_c33.size() < bks6.size());
      vector<central33::ZVec> del_c33;
      del_c33.reserve(bks_c33.size());
      for (const auto &rb : bks_c33) del_c33.push_back(rb.z_delta);
      // Must span ALL 33 standard unit basis vectors e_0..e_32 in F_5^33!
      for (int q = 0; q < 33; ++q) {
        central33::ZVec eq{};
        eq[q] = 1;
        assert(in_central33_brick_span(del_c33, eq));
      }
      assert(in_central33_brick_span(del_c33, z_pos34));
      assert(in_central33_brick_span(del_c33, z_s1));

      HeavyTailReachTable tbl;
      tbl.build(del_c33, 3, 250000);
      assert(tbl.complete_radius >= 2);
      assert(tbl.lb_dist(0U) == 0);
      // Every single heavy brick's nonzero tail has exact distance 1, and add/sub round-trips cleanly.
      uint32_t sample_t = 0U;
      for (const auto &rb : bks_c33) {
        uint32_t t = pack_heavy_tail(rb.z_delta);
        if (t != 0U) {
          assert(tbl.lb_dist(t) == 1);
          assert(sub_heavy_tail(add_heavy_tail(t, t), t) == t);
          sample_t = t;
        }
      }
      assert(sample_t != 0U);
      // Positive34 requires >= 3 heavy turns under compact33 (actually 4!), so cannot bridge in <= 2 turns.
      uint32_t pos_tail = pack_heavy_tail(z_pos34);
      assert(tbl.lb_dist(pos_tail) >= 3);
      assert(!tbl.can_bridge_in(pos_tail, {0U}, 2));

      // Regression: empty heavy delta set (light_only) with complete_radius=1000000 must not truncate in uint8_t!
      auto bks_lo = build_root_bricks(hww, c33, 5, true, "stock");
      HeavyTailReachTable tbl_lo;
      vector<central33::ZVec> del_lo;
      for (const auto &rb : bks_lo) del_lo.push_back(rb.z_delta);
      tbl_lo.build(del_lo, 3, 250000);
      assert(tbl_lo.lb_dist(0U) == 0);
      assert(tbl_lo.lb_dist(pos_tail) > 1000000);
      assert(!tbl_lo.can_bridge_in(pos_tail, {0U}, 100));
    }

    // Nonclosed DFA walk Fox L1 score: `abAbbbbb` (canon_rot = `abAbbbbb`) -> remove b^5 -> `b` with Fox=1!
    {
      auto pr_l = build_stock_bricks(5, true);
      const auto &bks_l = pr_l.first;
      const auto &tr_l = pr_l.second;
      FlatSeenFilter seen;
      IncrementalFoxWorkspace fw(dfa3.num_states);
      vector<uint32_t> pref;
      unordered_map<string, central33::ZVec> dyn;
      unordered_map<string, int> own_m, opp_m = {{canon_rot(encode_str("b")), 1}};
      CyclicScoreWeights wt;
      vector<CyclicCand> heap, priority;
      string w_nc = canon_rot(cyc_reduce(encode_str("abAbbbbb")));
      own_m[w_nc] = 0;
      expand_cyclic_parent_production(
          0, w_nc, {}, dfa3, hww, c33, bks_l, tr_l, false, false, true, true,
          8, 8, 1000, wt, own_m, opp_m, seen, fw, pref, dyn, heap, priority);
      bool found_b_fox1 = false;
      for (const auto &c : priority) {
        if (c.next_canon == encode_str("b")) {
          assert(c.fox_n == 1);
          found_b_fox1 = true;
        }
      }
      assert(found_b_fox1);
    }
  }

  // Isolate dynamic contacts. A^25 wins on raw score, while with clip_bloat A^20
  // beats A^25; in both modes A^15 (the tau_a mirror of the seed) is protected in `priority`.
  {
    const string seed(15, char(0));
    MirrorIndex mirrors;
    mirrors.add_map(tau_a_enc);
    mirrors.remember(seed, false);
    for (bool clip : {false, true}) {
      FlatSeenFilter seen(512);
      unordered_map<string, central33::ZVec> cache;
      vector<CyclicCand> heap, priority;
      CyclicScoreWeights wt_dyn;
      wt_dyn.clip_bloat = clip;
      expand_cyclic_parent_production(0, seed, {}, dfa3, hww, c33, {}, vector<BrickTrieNode>(1),
          false, false, false, false, 40, 15, 1, wt_dyn, {{seed, 0}}, {}, seen, fws, pref, cache,
          heap, priority, &mirrors);
      assert(heap.size() == 1 && heap.front().next_canon == string(clip ? 20 : 25, char(2)));
      assert(priority.size() == 1 && priority.front().next_canon == string(15, char(2)));
    }
    for (const auto &aut : get_wb2_auts()) {
      MirrorIndex idx;
      idx.add_map(aut.second);
      idx.remember(apply_wb2_enc(aut.second, J2), false);
      assert(idx.keys.count(wyhash_str(canon_rot(J2))) == 1);
    }
  }
  cout << "[test_bbeam_core] ALL C++ BBEAM/HWW/CENTRAL33 UNIT TESTS PASSED!\n";
  return 0;
}
