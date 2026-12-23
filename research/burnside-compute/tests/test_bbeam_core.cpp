// Unit tests for hww34.hpp, central33.hpp, and bbeam.cpp internals (gemini-a631, task #810).
#ifdef NDEBUG
#undef NDEBUG
#endif

#define BBEAM_LIBRARY_ONLY
#include "../engine/bbeam.cpp"

#include <cassert>
#include <iostream>
#include <random>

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

int main() {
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

  cout << "[test_bbeam_core] 5. Testing c5_syllable_count, periodic_bonus, lag3_and_repeat_bonus & <theta> chain unfolding ...\n";
  assert(c5_syllable_count(J1, true) == 36);
  assert(c5_syllable_count(J2, true) == 36);
  assert(c5_syllable_count(encode_str("aaaaa"), false) == 0);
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

  cout << "[test_bbeam_core] ALL C++ BBEAM/HWW/CENTRAL33 UNIT TESTS PASSED!\n";
  return 0;
}
