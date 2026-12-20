// gemini-6135, #162
// Self-contained deterministic C++17 verifier for the residual & simple-quotient attack on
// G_{tw2}^+ and G_{tw2}^- (TwistGroup 2 and TwistGroup (-2)):
//   1. Exact 3,125-coset Reidemeister-Schreier presentation of K_+- = ker(G_{tw2}^+- -> Q_3125)
//      (undirected BFS Schreier tree of max depth 11, 3,126 generators of {u,a}-length <= 22):
//      - Vectorized mod-p Gaussian elimination (p in {5, 2, 3, 7, 11}) proving that
//        dim_{F_p}(K / K' K^p) == 0 ALREADY at {u, a} fifth-power radius L = 3 (8 roots +
//        [a, w] = 1 = 9 relators) and at {u, a, b, w} radius L = 3 (69 relators) for tw1+-, tw2+-.
//      - Exact lossless non-abelian Tietze reduction (z_i = 1, z_i = z_j^+-1, prime-to-5 powers,
//        zero dropped relators) on uabw_L3, plus {u, a, b, w} Felsch coset enumerations over
//        H = <a, w> (|H| = 25): tw1+ (897,021 defined -> live 125) and tw1- (1,246,241 defined ->
//        live 125) collapse in < 2s; --full runs tw2+- uabw_L3 (60M), uaw_L4 (40M), and uabw_L3 +
//        60 shortest surviving residual Schreier-generator fifth powers z_i^5 = 1 (75M).
//   2. Universal PSL_2(K) resultant classification over ALL fields K (char != 5): 1,024 trace
//      tuples in Z[zeta_5], 0 char-0 Level-1 solutions, sole resultant prime p = 11 for tw2+
//      (0 primes for tw2-), and 0 surviving pairs in PSL_2(F_11).
//   3. Higher-rank simple groups: PSU_3(F_5) (126,000, 15,624 ord-5: lv1_noncomm = 0) and
//      PSp_4(F_5) (4,680,000, all 390,624 unipotent ord-5 across 6 classes: 43,800 lv1_noncomm,
//      39,800 lv2_pure32, 0 tw2+-) in default mode; --full adds PSL_3(F_9) (42,456,960, 1,061,424
//      ord-5: lv1_noncomm = 0) and PSL_3(F_11) (212,427,600, all 4,312,924 ord-5 across 6 classes:
//      800 lv1_noncomm, 0 tw2+-, 0 lv2_pure32).
//   4. Universal infinite-set double-5-cycle (5^2, 5^2) centralizer (4,690,701 S_8-reduced forms:
//      lv1_all = 16, lv1_noncomm = 0, closing A_5..A_14 at Level 1) and complete A_15
//      (653,837,184,000) classification across (5^3, 5^3) (1,743,565,824: lv1_noncomm = 0),
//      (5^3, 5^2) (lv1_noncomm = 0 in A_15 default and universal S_8-reduced 530,798,282 forms in
//      --full), and (5^2, 5^3) (1,743,565,824: 72,000 surjective Level-1 epimorphisms onto A_15
//      verified by Schreier-Sims, all 72,000 killed by tw1+-, tw2+-, and lv2_pure32).
//
// Compile & run (keep assertions enabled; do not pass -DNDEBUG):
//   c++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror code/TwistTwoResidualAttack.cpp -o /tmp/tw2
//   /tmp/tw2          # fast default verification (~15-25s)
//   /tmp/tw2 --full   # adds PSL_3(F_9), PSL_3(F_11), universal (5^3,5^2), and 40M-75M coset runs

#ifdef NDEBUG
#error "Assertions must remain enabled (do not compile with -DNDEBUG)."
#endif

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <queue>
#include <set>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

using Word = std::vector<int>;

static Word inv_word(Word w) {
    std::reverse(w.begin(), w.end());
    for (int& x : w) x ^= 1;
    return w;
}

static Word free_reduce(const Word& w) {
    Word out;
    out.reserve(w.size());
    for (int x : w) {
        if (!out.empty() && (out.back() ^ 1) == x) out.pop_back();
        else out.push_back(x);
    }
    return out;
}

static Word cyc_reduce(Word w) {
    w = free_reduce(w);
    size_t l = 0;
    size_t r = w.size();
    while (r - l >= 2 && (w[l] ^ 1) == w[r - 1]) {
        ++l;
        --r;
    }
    return Word(w.begin() + static_cast<ptrdiff_t>(l), w.begin() + static_cast<ptrdiff_t>(r));
}

static std::vector<Word> gen_primitive_roots(int nsym, int max_len) {
    std::vector<Word> out;
    Word cur;
    auto dfs = [&](auto& self, int len) -> void {
        if (static_cast<int>(cur.size()) == len) {
            Word cr = cyc_reduce(cur);
            if (static_cast<int>(cr.size()) != len) return;
            for (int d = 1; d < len; ++d) {
                if (len % d == 0) {
                    bool per = true;
                    for (int i = d; i < len; ++i) {
                        if (cur[i] != cur[i - d]) {
                            per = false;
                            break;
                        }
                    }
                    if (per) return;
                }
            }
            Word best = cur;
            for (Word v : {cur, inv_word(cur)}) {
                for (int i = 0; i < len; ++i) {
                    if (v < best) best = v;
                    std::rotate(v.begin(), v.begin() + 1, v.end());
                }
            }
            if (cur == best) out.push_back(cur);
            return;
        }
        for (int x = 0; x < nsym; ++x) {
            if (!cur.empty() && (cur.back() ^ 1) == x) continue;
            cur.push_back(x);
            self(self, len);
            cur.pop_back();
        }
    };
    for (int l = 1; l <= max_len; ++l) dfs(dfs, l);
    return out;
}

template <int NSYM>
struct RelatorsT {
    std::vector<Word> rels;
    std::vector<Word> scans[NSYM];
    std::set<Word> seen_canon;

    static Word canon_cyc(const Word& w) {
        int n = static_cast<int>(w.size());
        Word best;
        for (Word v : {w, inv_word(w)}) {
            for (int i = 0; i < n; ++i) {
                if (best.empty() || v < best) best = v;
                std::rotate(v.begin(), v.begin() + 1, v.end());
            }
        }
        return best;
    }

    void add(Word w, bool fifth = false) {
        w = cyc_reduce(w);
        if (w.empty()) return;
        int period = static_cast<int>(w.size());
        if (fifth) {
            Word root = w;
            for (int i = 1; i < 5; ++i) w.insert(w.end(), root.begin(), root.end());
        }
        Word can = canon_cyc(w);
        if (!seen_canon.insert(can).second) return;
        rels.push_back(w);
        int scan_rots = fifth ? period : static_cast<int>(w.size());
        for (Word v : {w, inv_word(w)}) {
            for (int i = 0; i < scan_rots; ++i) {
                scans[v[0]].emplace_back(v.begin() + 1, v.end());
                std::rotate(v.begin(), v.begin() + 1, v.end());
            }
        }
    }
};

template <int NSYM>
struct ScannerT {
    struct Node {
        int parent;
        int e[NSYM];
    };
    struct Edge {
        int a;
        int x;
        int b;
    };
    std::vector<Node> nodes;
    std::vector<Edge> pending;
    std::vector<std::pair<int, int>> merges;
    long long coinc = 0;

    int find(int a) {
        while (a != nodes[a].parent) {
            a = nodes[a].parent = nodes[nodes[a].parent].parent;
        }
        return a;
    }
    int step(int a, int x) { return find(nodes[find(a)].e[x]); }
    void connect(int a, int x, int b) {
        int f = step(a, x);
        int r = step(b, x ^ 1);
        if (f) {
            if (f != b) merges.emplace_back(f, b);
            return;
        }
        if (r) {
            if (r != a) merges.emplace_back(r, a);
            return;
        }
        nodes[a].e[x] = b;
        nodes[b].e[x ^ 1] = a;
        pending.push_back({a, x, b});
    }
    void set_edge(int a, int x, int b) {
        int f = step(a, x);
        if (f) {
            if (f != b) merges.emplace_back(f, b);
            return;
        }
        nodes[a].e[x] = b;
        pending.push_back({a, x, b});
    }
    void identify() {
        while (!merges.empty()) {
            auto [i, j] = merges.back();
            merges.pop_back();
            int a = find(i);
            int b = find(j);
            if (a == b) continue;
            ++coinc;
            if (a > b) std::swap(a, b);
            nodes[b].parent = a;
            for (int x = 0; x < NSYM; ++x) {
                int t = find(nodes[b].e[x]);
                if (t) {
                    set_edge(a, x, t);
                    set_edge(t, x ^ 1, a);
                }
            }
        }
    }
    void scan(int a, int b, const Word& w) {
        int i = 0;
        int j = static_cast<int>(w.size()) - 1;
        int z = 0;
        while (i <= j && (z = step(b, w[i]))) {
            b = z;
            ++i;
        }
        if (i > j) {
            if (a != b) merges.emplace_back(a, b);
            return;
        }
        while (i < j && (z = step(a, w[j] ^ 1))) {
            a = z;
            --j;
        }
        if (i == j) connect(b, w[i], a);
    }
    void propagate(const RelatorsT<NSYM>& r) {
        while (!pending.empty()) {
            Edge e = pending.back();
            pending.pop_back();
            e.a = find(e.a);
            e.b = find(e.b);
            for (const Word& w : r.scans[e.x]) {
                scan(e.a, e.b, w);
                if (!merges.empty()) identify();
            }
        }
    }
    std::tuple<int, int, long long> run(
        const RelatorsT<NSYM>& r, const std::vector<Word>& sub, int cap) {
        nodes.clear();
        nodes.reserve(static_cast<size_t>(cap) + 2);
        nodes.push_back({});
        nodes.push_back({1, {}});
        pending.clear();
        merges.clear();
        coinc = 0;
        for (const Word& w : sub) {
            int a = 1;
            for (int x : w) {
                if (!step(a, x)) {
                    int n = static_cast<int>(nodes.size());
                    nodes.push_back({n, {}});
                    connect(a, x, n);
                }
                a = step(a, x);
            }
            if (a != 1) {
                merges.emplace_back(a, 1);
                identify();
            }
            propagate(r);
        }
        for (int i = 1; i < static_cast<int>(nodes.size()); ++i) {
            if (i != find(i)) continue;
            for (int x = 0; x < NSYM; ++x) {
                if (step(find(i), x)) continue;
                int n = static_cast<int>(nodes.size());
                if (n > cap) return {-1, n - 1, coinc};
                nodes.push_back({n, {}});
                connect(find(i), x, n);
                propagate(r);
                if (i != find(i)) break;
            }
        }
        int live = 0;
        for (int i = 1; i < static_cast<int>(nodes.size()); ++i) {
            if (i == find(i)) ++live;
        }
        return {live, static_cast<int>(nodes.size()) - 1, coinc};
    }
};

// ============================================================================
// Part 1: 3,125-Coset Residual Schreier Presentation, Mod-p Perfectness & Enum
// ============================================================================

template <int P>
struct VecEch {
    static constexpr int N = 3126;
    static constexpr int W = 3136;
    std::vector<std::array<uint8_t, W>> piv;
    std::vector<bool> has;
    int rnk = 0;
    int inv_tbl[P]{};

    VecEch() : piv(N), has(N, false) {
        for (int a = 1; a < P; ++a) {
            for (int b = 1; b < P; ++b) {
                if ((a * b) % P == 1) inv_tbl[a] = b;
            }
        }
    }

    bool reduce_acc(std::array<uint32_t, W>& acc, int fnz, bool do_insert) {
        if (rnk == N) return false;
        for (int c = fnz; c < N; ++c) {
            uint32_t v = acc[c] % P;
            if (!v) continue;
            if (!has[c]) {
                if (!do_insert) return true;
                uint32_t inv = static_cast<uint32_t>(inv_tbl[v]);
                auto& dst = piv[c];
                for (int j = c; j < N; ++j) {
                    dst[j] = static_cast<uint8_t>(((acc[j] % P) * inv) % P);
                }
                has[c] = true;
                ++rnk;
                return true;
            }
            uint32_t mult = static_cast<uint32_t>(P) - v;
            const uint8_t* pr = piv[c].data();
            uint32_t* ap = acc.data();
            for (int j = c; j < W; ++j) ap[j] += mult * pr[j];
        }
        return false;
    }

    bool in_span(const std::vector<std::pair<int, int>>& sp) {
        if (rnk == N) return true;
        std::array<uint32_t, W> acc{};
        int fnz = N;
        for (auto [col, val] : sp) {
            int m = ((val % P) + P) % P;
            acc[col] += static_cast<uint32_t>(m);
            if (col < fnz) fnz = col;
        }
        return !reduce_acc(acc, fnz, false);
    }

    bool insert(const std::vector<std::pair<int, int>>& sp) {
        if (rnk == N) return false;
        std::array<uint32_t, W> acc{};
        int fnz = N;
        for (auto [col, val] : sp) {
            int m = ((val % P) + P) % P;
            acc[col] += static_cast<uint32_t>(m);
            if (col < fnz) fnz = col;
        }
        return reduce_acc(acc, fnz, true);
    }
};

static void verify_residual_schreier_and_cosets(bool full_mode) {
    std::cout << "=== Part 1: 3,125-Coset Residual Schreier K_+- & Tietze Enumerations ===\n";
    int act[3125][4]{};
    auto enc = [](int v0, int v1, int v2, int v3, int s) {
        return v0 + 5 * v1 + 25 * v2 + 125 * v3 + 625 * s;
    };
    for (int id = 0; id < 3125; ++id) {
        int v[4] = {id % 5, (id / 5) % 5, (id / 25) % 5, (id / 125) % 5};
        int s = (id / 625) % 5;
        act[id][0] = enc(v[0], v[1], v[2], v[3], (s + 1) % 5);
        act[id][1] = enc(v[0], v[1], v[2], v[3], (s + 4) % 5);
        int k = (5 - s) % 5;
        {
            int w[4] = {v[0], v[1], v[2], v[3]};
            if (k < 4) w[k] = (w[k] + 1) % 5;
            else for (int j = 0; j < 4; ++j) w[j] = (w[j] + 4) % 5;
            act[id][2] = enc(w[0], w[1], w[2], w[3], s);
        }
        {
            int w[4] = {v[0], v[1], v[2], v[3]};
            if (k < 4) w[k] = (w[k] + 4) % 5;
            else for (int j = 0; j < 4; ++j) w[j] = (w[j] + 1) % 5;
            act[id][3] = enc(w[0], w[1], w[2], w[3], s);
        }
    }
    for (int id = 0; id < 3125; ++id) {
        assert(act[act[id][0]][1] == id && act[act[id][2]][3] == id);
    }

    std::vector<int> depth(3125, -1);
    std::vector<Word> tree_ua(3125);
    bool tree_dir_edge[3125][2]{};
    depth[0] = 0;
    std::queue<int> q;
    q.push(0);
    int max_depth = 0;
    while (!q.empty()) {
        int c = q.front();
        q.pop();
        for (int x = 0; x < 4; ++x) {
            int d = act[c][x];
            if (depth[d] == -1) {
                depth[d] = depth[c] + 1;
                max_depth = std::max(max_depth, depth[d]);
                tree_ua[d] = tree_ua[c];
                tree_ua[d].push_back(x);
                if ((x & 1) == 0) tree_dir_edge[c][x / 2] = true;
                else tree_dir_edge[d][x / 2] = true;
                q.push(d);
            }
        }
    }
    int edge_gen[3125][4]{};
    int ngen = 0;
    std::vector<Word> gen_ua(1);
    size_t max_gen_len = 0;
    for (int c = 0; c < 3125; ++c) {
        assert(depth[c] != -1);
        for (int g = 0; g < 2; ++g) {
            int x = 2 * g;
            int d = act[c][x];
            if (!tree_dir_edge[c][g]) {
                ++ngen;
                edge_gen[c][x] = ngen;
                edge_gen[d][x ^ 1] = -ngen;
                Word w = tree_ua[c];
                w.push_back(x);
                Word tdi = inv_word(tree_ua[d]);
                w.insert(w.end(), tdi.begin(), tdi.end());
                w = free_reduce(w);
                max_gen_len = std::max(max_gen_len, w.size());
                gen_ua.push_back(std::move(w));
            }
        }
    }
    assert(max_depth == 11 && ngen == 3126 && max_gen_len == 22);
    std::cout << "  Schreier tree on Q_3125: max_depth=11 ngen=3126 max_gen_ua_len=22\n";

    auto uabw_to_ua = [](const Word& w, int koff) {
        Word w0 = {1, 2, 0};
        if (koff > 0) {
            for (int i = 0; i < koff; ++i) w0.push_back(2);
        } else {
            for (int i = 0; i < -koff; ++i) w0.push_back(3);
        }
        Word tail = {1, 1, 3, 0, 0};
        w0.insert(w0.end(), tail.begin(), tail.end());
        w0 = free_reduce(w0);
        Word iw0 = inv_word(w0);
        Word out;
        for (int x : w) {
            if (x < 4) out.push_back(x);
            else if (x == 4) out.insert(out.end(), {1, 2, 0});
            else if (x == 5) out.insert(out.end(), {1, 3, 0});
            else if (x == 6) out.insert(out.end(), w0.begin(), w0.end());
            else out.insert(out.end(), iw0.begin(), iw0.end());
        }
        return free_reduce(out);
    };
    auto ua_to_uabw = [](const Word& w) {
        Word out;
        for (size_t i = 0; i < w.size();) {
            if (i + 2 < w.size() && w[i] == 1 && w[i + 2] == 0 &&
                (w[i + 1] == 2 || w[i + 1] == 3)) {
                out.push_back(w[i + 1] == 2 ? 4 : 5);
                i += 3;
            } else {
                out.push_back(w[i]);
                ++i;
            }
        }
        return cyc_reduce(out);
    };
    auto fifth_ua = [](const Word& rt) {
        Word r5;
        for (int i = 0; i < 5; ++i) r5.insert(r5.end(), rt.begin(), rt.end());
        return cyc_reduce(r5);
    };
    auto trace_sp = [&](int start_c, const Word& rel_ua) {
        int c = start_c;
        std::vector<std::pair<int, int>> sp;
        for (int x : rel_ua) {
            int g = edge_gen[c][x];
            if (g > 0) sp.emplace_back(g - 1, 1);
            else if (g < 0) sp.emplace_back(-g - 1, -1);
            c = act[c][x];
        }
        assert(c == start_c);
        return sp;
    };

    const auto roots_ua3 = gen_primitive_roots(4, 3);
    const auto roots_uaw3 = gen_primitive_roots(6, 3);
    const auto roots_uaw4 = gen_primitive_roots(6, 4);
    const auto roots_uabw3 = gen_primitive_roots(8, 3);
    assert(roots_ua3.size() == 8);

    // 1A: Parallel mod-p abelianization dim_{F_p}(K / K' K^p) at tw_only, ua3, and uabw3
    struct Spec {
        const char* name;
        int koff;
        int exp_tw2;
        int exp_tw11;
        int exp_triv;
        int exp_alias;
        int exp_surv;
        int exp_rels;
    };
    std::vector<Spec> specs = {
        {"tw1_plus",  1, 206, 223, 407, 562, 2157, 168430},
        {"tw1_minus", -1, 206, 228, 407, 561, 2158, 168725},
        {"tw2_plus",  2, 246, 238, 407, 553, 2166, 174130},
        {"tw2_minus", -2, 246, 238, 407, 551, 2168, 174098},
    };

    std::vector<std::vector<Word>> surv_uabw_by_idx(4);
    {
        std::mutex io_mtx;
        std::vector<std::thread> pool;
        for (size_t idx = 0; idx < specs.size(); ++idx) {
            pool.emplace_back([&, idx]() {
                const auto& sp = specs[idx];
                Word tw_ua = cyc_reduce(uabw_to_ua({3, 7, 2, 6}, sp.koff));
                auto check_p = [&](auto tag) {
                    constexpr int P = decltype(tag)::value;
                    VecEch<P> E1, E2;
                    auto add_inv = [&](VecEch<P>& E, const Word& rel_ua) {
                        if (E.in_span(trace_sp(0, rel_ua))) return;
                        for (int c = 0; c < 3125; ++c) E.insert(trace_sp(c, rel_ua));
                    };
                    add_inv(E1, tw_ua);
                    int d_tw = 3126 - E1.rnk;
                    for (const auto& rt : roots_ua3) add_inv(E1, fifth_ua(rt));
                    int d_ua3 = 3126 - E1.rnk;
                    add_inv(E2, tw_ua);
                    for (const auto& rt : roots_uabw3) {
                        add_inv(E2, fifth_ua(uabw_to_ua(rt, sp.koff)));
                    }
                    int d_uabw3 = 3126 - E2.rnk;
                    return std::array<int, 3>{d_tw, d_ua3, d_uabw3};
                };
                auto r5 = check_p(std::integral_constant<int, 5>{});
                auto r2 = check_p(std::integral_constant<int, 2>{});
                auto r3 = check_p(std::integral_constant<int, 3>{});
                auto r7 = check_p(std::integral_constant<int, 7>{});
                auto r11 = check_p(std::integral_constant<int, 11>{});
                assert(r5[0] == 426 && r5[1] == 0 && r5[2] == 0);
                assert(r2[0] == sp.exp_tw2 && r2[1] == 0 && r2[2] == 0);
                assert(r3[0] == 186 && r3[1] == 0 && r3[2] == 0);
                assert(r7[0] == 186 && r7[1] == 0 && r7[2] == 0);
                assert(r11[0] == sp.exp_tw11 && r11[1] == 0 && r11[2] == 0);

                // Lossless non-abelian Tietze reduction on uabw3
                std::vector<std::vector<int>> k_rels;
                auto push_all = [&](const Word& rel_ua) {
                    for (int c = 0; c < 3125; ++c) {
                        int cur = c;
                        std::vector<int> out;
                        for (int x : rel_ua) {
                            int g = edge_gen[cur][x];
                            if (g != 0) {
                                if (!out.empty() && out.back() == -g) out.pop_back();
                                else out.push_back(g);
                            }
                            cur = act[cur][x];
                        }
                        size_t l = 0;
                        size_t r = out.size();
                        while (r - l >= 2 && out[l] == -out[r - 1]) {
                            ++l;
                            --r;
                        }
                        if (r > l) {
                            k_rels.emplace_back(
                                out.begin() + static_cast<ptrdiff_t>(l),
                                out.begin() + static_cast<ptrdiff_t>(r));
                        }
                    }
                };
                push_all(tw_ua);
                for (const auto& rt : roots_uabw3) push_all(fifth_ua(uabw_to_ua(rt, sp.koff)));

                std::vector<int> uf(ngen + 1);
                std::vector<int> sgn(ngen + 1, 1);
                std::iota(uf.begin(), uf.end(), 0);
                auto find_s = [&](auto& self, int g) -> std::pair<int, int> {
                    if (g == 0) return {0, 1};
                    int ag = std::abs(g);
                    int sg = (g > 0) ? 1 : -1;
                    if (uf[ag] == ag) return {ag, sg};
                    auto [root, rs] = self(self, uf[ag]);
                    uf[ag] = root;
                    sgn[ag] *= rs;
                    return {root, sg * sgn[ag]};
                };
                auto unite_zero = [&](int g) {
                    auto [r, s] = find_s(find_s, g);
                    (void)s;
                    if (r == 0) return false;
                    uf[r] = 0;
                    sgn[r] = 1;
                    return true;
                };
                auto unite_eq = [&](int g1, int g2) {
                    auto [r1, s1] = find_s(find_s, g1);
                    auto [r2, s2] = find_s(find_s, -g2);
                    if (r1 == r2) {
                        if (r1 != 0 && s1 != s2) {
                            uf[r1] = 0;
                            sgn[r1] = 1;
                            return true;
                        }
                        return false;
                    }
                    if (r1 < r2) {
                        std::swap(r1, r2);
                        std::swap(s1, s2);
                    }
                    uf[r1] = r2;
                    sgn[r1] = (r2 == 0) ? 1 : (s1 * s2);
                    return true;
                };

                bool chg = true;
                while (chg) {
                    chg = false;
                    for (auto& rel : k_rels) {
                        std::vector<int> nr;
                        nr.reserve(rel.size());
                        for (int x : rel) {
                            auto [r, s] = find_s(find_s, x);
                            if (r == 0) continue;
                            int v = r * s;
                            if (!nr.empty() && nr.back() == -v) nr.pop_back();
                            else nr.push_back(v);
                        }
                        size_t l = 0;
                        size_t rr = nr.size();
                        while (rr - l >= 2 && nr[l] == -nr[rr - 1]) {
                            ++l;
                            --rr;
                        }
                        rel.assign(
                            nr.begin() + static_cast<ptrdiff_t>(l),
                            nr.begin() + static_cast<ptrdiff_t>(rr));
                        if (rel.empty()) continue;
                        bool pure = true;
                        for (int v : rel) {
                            if (v != rel[0]) {
                                pure = false;
                                break;
                            }
                        }
                        if (pure && (rel.size() % 5 != 0)) {
                            if (unite_zero(rel[0])) chg = true;
                        } else if (rel.size() == 2) {
                            if (unite_eq(rel[0], rel[1])) chg = true;
                        } else if (rel.size() == 4 && rel[0] == rel[2] && rel[1] == rel[3]) {
                            if (unite_eq(rel[0], rel[1])) chg = true;
                        }
                    }
                }
                int triv_cnt = 0;
                int indep_cnt = 0;
                std::vector<Word> surv;
                for (int g = 1; g <= ngen; ++g) {
                    auto [r, s] = find_s(find_s, g);
                    (void)s;
                    if (r == 0) ++triv_cnt;
                    else if (r == g) {
                        ++indep_cnt;
                        surv.push_back(ua_to_uabw(gen_ua[g]));
                    }
                }
                std::sort(surv.begin(), surv.end(), [](const Word& a, const Word& b) {
                    return a.size() != b.size() ? a.size() < b.size() : a < b;
                });
                surv.erase(std::unique(surv.begin(), surv.end()), surv.end());
                surv_uabw_by_idx[idx] = std::move(surv);

                std::sort(k_rels.begin(), k_rels.end());
                k_rels.erase(std::unique(k_rels.begin(), k_rels.end()), k_rels.end());
                int non_empty = 0;
                size_t min_len = 999999;
                for (const auto& r : k_rels) {
                    if (!r.empty()) {
                        ++non_empty;
                        min_len = std::min(min_len, r.size());
                    }
                }
                assert(triv_cnt == sp.exp_triv);
                assert(ngen - triv_cnt - indep_cnt == sp.exp_alias);
                assert(indep_cnt == sp.exp_surv);
                assert(non_empty == sp.exp_rels && min_len == 3);
                std::lock_guard<std::mutex> lk(io_mtx);
                std::cout << "  [" << std::setw(9) << sp.name
                          << "] dim_{F_p}(K/K'K^p)=0 at ua3 & uabw3 (p=2,3,5,7,11) | "
                          << "lossless K: triv=" << triv_cnt << " alias=" << sp.exp_alias
                          << " surv=" << indep_cnt << "/3126 rels=" << non_empty << "\n";
            });
        }
        for (auto& th : pool) th.join();
    }

    // 1B: {u, a, b, w} Felsch coset enumerations over H = <a, w> (|H| = 25, target index = 125)
    auto build_uabw = [&](int koff) {
        RelatorsT<8> rels;
        rels.add({1, 2, 0, 5}, false);
        Word wdef = {4};
        if (koff > 0) {
            for (int i = 0; i < koff; ++i) wdef.push_back(2);
        } else {
            for (int i = 0; i < -koff; ++i) wdef.push_back(3);
        }
        Word tail = {1, 5, 0, 7};
        wdef.insert(wdef.end(), tail.begin(), tail.end());
        rels.add(wdef, false);
        rels.add({3, 7, 2, 6}, false);
        for (int s : {0, 2, 4, 6}) rels.add({s}, true);
        for (const auto& rt : roots_uabw3) {
            bool non_aw = false;
            for (int x : rt) {
                if (x != 2 && x != 3 && x != 6 && x != 7) {
                    non_aw = true;
                    break;
                }
            }
            if (non_aw) rels.add(rt, true);
        }
        assert(rels.rels.size() == 69);
        return rels;
    };

    {
        int cap_tw2 = full_mode ? 60000000 : 1500000;
        std::array<std::tuple<int, int, long long>, 4> out{};
        std::vector<std::thread> pool;
        int koffs[4] = {1, -1, 2, -2};
        int caps[4] = {2000000, 2000000, cap_tw2, cap_tw2};
        for (int j = 0; j < 4; ++j) {
            pool.emplace_back([&, j]() {
                auto rels = build_uabw(koffs[j]);
                ScannerT<8> sc;
                out[j] = sc.run(rels, {{2}, {6}}, caps[j]);
            });
        }
        for (auto& th : pool) th.join();
        assert(out[0] == std::make_tuple(125, 897021, 896896LL));
        assert(out[1] == std::make_tuple(125, 1246241, 1246116LL));
        assert(std::get<0>(out[2]) == -1 && std::get<1>(out[2]) == cap_tw2);
        assert(std::get<0>(out[3]) == -1 && std::get<1>(out[3]) == cap_tw2);
        if (full_mode) {
            assert(std::get<2>(out[2]) == 1413LL && std::get<2>(out[3]) == 9727LL);
        }
        std::cout << "  [tw1+_uabw_L3] rels=69 live=125 defined=897021 coinc=896896\n"
                  << "  [tw1-_uabw_L3] rels=69 live=125 defined=1246241 coinc=1246116\n"
                  << "  [tw2+_uabw_L3] rels=69 live=-1 defined=" << cap_tw2
                  << " coinc=" << std::get<2>(out[2]) << "\n"
                  << "  [tw2-_uabw_L3] rels=69 live=-1 defined=" << cap_tw2
                  << " coinc=" << std::get<2>(out[3]) << "\n";
    }

    if (full_mode) {
        std::mutex io_mtx;
        std::vector<std::thread> pool;
        // {u, a, w} L=4 (cap 40M) + {u, a, b, w} L=3 + 60 residual z_i^5 (cap 75M)
        for (int j = 0; j < 2; ++j) {
            int koff = (j == 0) ? 2 : -2;
            std::string nm = (j == 0) ? "tw2+_uaw_L4" : "tw2-_uaw_L4";
            long long exp_c = (j == 0) ? 167LL : 1108LL;
            pool.emplace_back([&, koff, nm, exp_c]() {
                RelatorsT<6> rels;
                Word wdef = {1, 2, 0};
                if (koff > 0) {
                    for (int i = 0; i < koff; ++i) wdef.push_back(2);
                } else {
                    for (int i = 0; i < -koff; ++i) wdef.push_back(3);
                }
                Word tail = {1, 1, 3, 0, 0, 5};
                wdef.insert(wdef.end(), tail.begin(), tail.end());
                rels.add(wdef, false);
                rels.add({3, 5, 2, 4}, false);
                for (int s : {0, 2, 4}) rels.add({s}, true);
                for (const auto& rt : roots_uaw4) {
                    bool has_u = false;
                    for (int x : rt) if (x == 0 || x == 1) has_u = true;
                    if (has_u) rels.add(rt, true);
                }
                assert(rels.rels.size() == 91);
                ScannerT<6> sc;
                auto [live, def, coinc] = sc.run(rels, {{2}, {4}}, 40000000);
                assert(live == -1 && def == 40000000 && coinc == exp_c);
                std::lock_guard<std::mutex> lk(io_mtx);
                std::cout << "  [" << nm << "] rels=91 live=-1 defined=40000000 coinc="
                          << coinc << "\n";
            });
        }
        for (int j = 0; j < 2; ++j) {
            int koff = (j == 0) ? 2 : -2;
            size_t idx = (j == 0) ? 2 : 3;
            std::string nm = (j == 0) ? "tw2++60_res_z5" : "tw2-+60_res_z5";
            long long exp_c = (j == 0) ? 1781LL : 12182LL;
            pool.emplace_back([&, koff, idx, nm, exp_c]() {
                auto rels = build_uabw(koff);
                const auto& sg = surv_uabw_by_idx[idx];
                for (size_t i = 0; i < std::min<size_t>(sg.size(), 60); ++i) {
                    rels.add(sg[i], true);
                }
                assert(rels.rels.size() == 90);
                ScannerT<8> sc;
                auto [live, def, coinc] = sc.run(rels, {{2}, {6}}, 75000000);
                assert(live == -1 && def == 75000000 && coinc == exp_c);
                std::lock_guard<std::mutex> lk(io_mtx);
                std::cout << "  [" << nm << "] rels=90 live=-1 defined=75000000 coinc="
                          << coinc << "\n";
            });
        }
        for (auto& th : pool) th.join();
    }
    (void)roots_uaw3;
}

// ============================================================================
// Part 2: Universal PSL_2(K) Resultant Classification Over All Fields (char!=5)
// ============================================================================

struct Z5 {
    long long c[4]{};
    bool operator==(const Z5& o) const {
        return c[0] == o.c[0] && c[1] == o.c[1] && c[2] == o.c[2] && c[3] == o.c[3];
    }
    bool is_zero() const { return c[0] == 0 && c[1] == 0 && c[2] == 0 && c[3] == 0; }
};

static Z5 zadd(const Z5& a, const Z5& b) {
    return {{a.c[0] + b.c[0], a.c[1] + b.c[1], a.c[2] + b.c[2], a.c[3] + b.c[3]}};
}
static Z5 zsub(const Z5& a, const Z5& b) {
    return {{a.c[0] - b.c[0], a.c[1] - b.c[1], a.c[2] - b.c[2], a.c[3] - b.c[3]}};
}
static Z5 zmul(const Z5& a, const Z5& b) {
    long long t[7]{};
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) t[i + j] += a.c[i] * b.c[j];
    }
    t[1] += t[6];
    t[0] += t[5];
    for (int i = 0; i < 4; ++i) t[i] -= t[4];
    return {{t[0], t[1], t[2], t[3]}};
}
static Z5 zpow_zeta(int k) {
    k = ((k % 5) + 5) % 5;
    if (k < 4) {
        Z5 r{};
        r.c[k] = 1;
        return r;
    }
    return {{-1, -1, -1, -1}};
}
static Z5 zgal(const Z5& a, int r) {
    Z5 out{};
    for (int i = 0; i < 4; ++i) {
        Z5 p = zpow_zeta(i * r);
        for (int j = 0; j < 4; ++j) out.c[j] += a.c[i] * p.c[j];
    }
    return out;
}
static long long znorm(const Z5& a) {
    Z5 p12 = zmul(zgal(a, 1), zgal(a, 2));
    Z5 p34 = zmul(zgal(a, 3), zgal(a, 4));
    Z5 n = zmul(p12, p34);
    assert(n.c[1] == 0 && n.c[2] == 0 && n.c[3] == 0);
    return n.c[0];
}

static void verify_universal_psl2() {
    std::cout << "\n=== Part 2: Universal PSL_2(K) Resultant Check (All Fields char != 5) ===\n";
    Z5 tau1 = zadd(zpow_zeta(1), zpow_zeta(4));
    Z5 tau2 = zadd(zpow_zeta(2), zpow_zeta(3));
    Z5 trs[4] = {tau1, zsub({{0, 0, 0, 0}}, tau1), tau2, zsub({{0, 0, 0, 0}}, tau2)};
    using M2 = std::array<Z5, 4>;
    auto mmul2 = [](const M2& A, const M2& B) -> M2 {
        return {
            zadd(zmul(A[0], B[0]), zmul(A[1], B[2])),
            zadd(zmul(A[0], B[1]), zmul(A[1], B[3])),
            zadd(zmul(A[2], B[0]), zmul(A[3], B[2])),
            zadd(zmul(A[2], B[1]), zmul(A[3], B[3]))};
    };
    auto adj5 = [](const M2& A) -> M2 {
        Z5 zero{{0, 0, 0, 0}};
        return {A[3], zsub(zero, A[1]), zsub(zero, A[2]), A[0]};
    };
    auto gcd_ll = [](long long a, long long b) {
        a = std::abs(a);
        b = std::abs(b);
        while (b) {
            long long t = a % b;
            a = b;
            b = t;
        }
        return a;
    };

    int char0_lv1 = 0;
    std::set<long long> primes_tw2p;
    std::set<long long> primes_tw2m;

    for (int mask = 0; mask < 1024; ++mask) {
        Z5 t[5];
        int m = mask;
        for (int k = 0; k < 5; ++k) {
            t[k] = trs[m & 3];
            m >>= 2;
        }
        Z5 F0{}, F2{}, F3{}, X{}, W{};
        for (int k = 0; k < 5; ++k) {
            F0 = zadd(F0, t[k]);
            F2 = zadd(F2, zmul(t[k], zpow_zeta(2 * k)));
            F3 = zadd(F3, zmul(t[k], zpow_zeta(3 * k)));
            X = zadd(X, zmul(t[k], zpow_zeta(k)));
            W = zadd(W, zmul(t[k], zpow_zeta(4 * k)));
        }
        if (F0.is_zero() && F2.is_zero() && F3.is_zero()) ++char0_lv1;
        long long g_lv1 = gcd_ll(
            std::abs(znorm(F0)), gcd_ll(std::abs(znorm(F2)), std::abs(znorm(F3))));
        Z5 five{{5, 0, 0, 0}};
        Z5 tfive{{25, 0, 0, 0}};
        Z5 Ze = zsub(zmul(X, W), tfive);
        auto mkAk = [&](int k) -> M2 {
            return {X, zmul(five, zpow_zeta(-2 * k)), zmul(Ze, zpow_zeta(2 * k)), W};
        };
        M2 A0 = mkAk(0);
        M2 A1 = mkAk(1);
        M2 A2i = adj5(mkAk(2));
        M2 A0i = adj5(A0);

        auto scan_k = [&](int koff, std::set<long long>& pout) {
            M2 mid = (koff == 2) ? mmul2(A0, A0) : mmul2(A0i, A0i);
            M2 W0 = mmul2(mmul2(A1, mid), A2i);
            M2 AW = mmul2(A0, W0);
            M2 WA = mmul2(W0, A0);
            long long gp = g_lv1;
            long long gn = g_lv1;
            for (int i = 0; i < 4; ++i) {
                gp = gcd_ll(gp, std::abs(znorm(zsub(AW[i], WA[i]))));
                gn = gcd_ll(gn, std::abs(znorm(zadd(AW[i], WA[i]))));
            }
            for (long long n : {gp, gn}) {
                for (long long p = 2; p * p <= n; ++p) {
                    if (n % p == 0) {
                        if (p != 5) pout.insert(p);
                        while (n % p == 0) n /= p;
                    }
                }
                if (n > 1 && n != 5) pout.insert(n);
            }
        };
        scan_k(2, primes_tw2p);
        scan_k(-2, primes_tw2m);
    }
    assert(char0_lv1 == 0);
    assert(primes_tw2p == std::set<long long>({11}));
    assert(primes_tw2m.empty());

    // Exhaustively check PSL_2(F_11) across both order-5 diagonal classes and both gauges
    int surv_11 = 0;
    auto m11 = [](int x) { return ((x % 11) + 11) % 11; };
    using F11M = std::array<int, 4>;
    auto mul11 = [&](const F11M& A, const F11M& B) -> F11M {
        return {
            m11(A[0] * B[0] + A[1] * B[2]), m11(A[0] * B[1] + A[1] * B[3]),
            m11(A[2] * B[0] + A[3] * B[2]), m11(A[2] * B[1] + A[3] * B[3])};
    };
    auto eq_p11 = [&](const F11M& A, const F11M& B) {
        return A == B ||
               (A[0] == m11(-B[0]) && A[1] == m11(-B[1]) &&
                A[2] == m11(-B[2]) && A[3] == m11(-B[3]));
    };
    auto pow5_11 = [&](const F11M& A) {
        F11M A2 = mul11(A, A);
        return mul11(mul11(A2, A2), A);
    };
    F11M I11 = {1, 0, 0, 1};
    for (auto [U11, Ui11] :
         {std::pair{F11M{3, 0, 0, 4}, F11M{4, 0, 0, 3}},
          std::pair{F11M{9, 0, 0, 5}, F11M{5, 0, 0, 9}}}) {
        for (int gauge = 0; gauge < 2; ++gauge) {
            for (int x = 0; x < 11; ++x) {
                for (int w = 0; w < 11; ++w) {
                    if (gauge == 1 && m11(x * w) != 1) continue;
                    int z = (gauge == 0) ? m11(x * w - 1) : 1;
                    F11M a0 = (gauge == 0) ? F11M{x, 1, z, w} : F11M{x, 0, z, w};
                    if (eq_p11(a0, I11) || !eq_p11(pow5_11(a0), I11)) continue;
                    bool ok = true;
                    F11M uk = I11;
                    for (int k = 1; k <= 4; ++k) {
                        uk = mul11(uk, Ui11);
                        F11M p = mul11(a0, uk);
                        if (eq_p11(p, I11) || !eq_p11(pow5_11(p), I11)) {
                            ok = false;
                            break;
                        }
                    }
                    if (!ok) continue;
                    F11M a1 = mul11(mul11(Ui11, a0), U11);
                    if (eq_p11(mul11(a0, a1), mul11(a1, a0))) continue;
                    F11M a2 = mul11(mul11(Ui11, a1), U11);
                    F11M a2i = {a2[3], m11(-a2[1]), m11(-a2[2]), a2[0]};
                    F11M a0i = {a0[3], m11(-a0[1]), m11(-a0[2]), a0[0]};
                    F11M wp = mul11(mul11(a1, mul11(a0, a0)), a2i);
                    F11M wm = mul11(mul11(a1, mul11(a0i, a0i)), a2i);
                    if (eq_p11(mul11(a0, wp), mul11(wp, a0))) ++surv_11;
                    if (eq_p11(mul11(a0, wm), mul11(wm, a0))) ++surv_11;
                }
            }
        }
    }
    assert(surv_11 == 0);
    std::cout << "  PSL_2(C) lv1_tuples=0 | char!=5 resultant primes: tw2+={11}, tw2-={} | "
              << "PSL_2(F_11) tw2+-_surv=0\n";
}

// ============================================================================
// Part 3: Higher-Rank Simple Groups PSU_3(5), PSp_4(5), PSL_3(9), PSL_3(11)
// ============================================================================

static void verify_higher_rank_simple_groups(bool full_mode) {
    std::cout << "\n=== Part 3: Higher-Rank Simple Groups (PSU_3(5), PSp_4(5)"
              << (full_mode ? ", PSL_3(9), PSL_3(11)" : "") << ") ===\n";
    unsigned nth = std::min<unsigned>(
        24, std::max<unsigned>(1, std::thread::hardware_concurrency()));

    // 3A: PSU_3(F_5) (order 126,000)
    {
        uint8_t mul25[25][25]{};
        uint8_t add25[25][25]{};
        uint8_t conj25[25]{};
        for (int i = 0; i < 25; ++i) {
            int a1 = i % 5;
            int b1 = i / 5;
            conj25[i] = static_cast<uint8_t>(a1 + ((5 - b1) % 5) * 5);
            for (int j = 0; j < 25; ++j) {
                int a2 = j % 5;
                int b2 = j / 5;
                add25[i][j] = static_cast<uint8_t>(((a1 + a2) % 5) + ((b1 + b2) % 5) * 5);
                int ra = (a1 * a2 + 2 * b1 * b2) % 5;
                int rb = (a1 * b2 + b1 * a2) % 5;
                mul25[i][j] = static_cast<uint8_t>(ra + rb * 5);
            }
        }
        using M3 = std::array<uint8_t, 9>;
        const M3 I3 = {1, 0, 0, 0, 1, 0, 0, 0, 1};
        const M3 J = {0, 0, 1, 0, 1, 0, 1, 0, 0};
        auto mmul = [&](const M3& A, const M3& B) {
            M3 C{};
            for (int r = 0; r < 3; ++r) {
                for (int c = 0; c < 3; ++c) {
                    uint8_t s = 0;
                    for (int k = 0; k < 3; ++k) s = add25[s][mul25[A[3 * r + k]][B[3 * k + c]]];
                    C[3 * r + c] = s;
                }
            }
            return C;
        };
        auto det3 = [&](const M3& A) {
            auto sub = [&](uint8_t x, uint8_t y) { return add25[x][mul25[4][y]]; };
            uint8_t t0 = mul25[A[0]][sub(mul25[A[4]][A[8]], mul25[A[5]][A[7]])];
            uint8_t t1 = mul25[A[1]][sub(mul25[A[5]][A[6]], mul25[A[3]][A[8]])];
            uint8_t t2 = mul25[A[2]][sub(mul25[A[3]][A[7]], mul25[A[4]][A[6]])];
            return add25[add25[t0][t1]][t2];
        };
        std::vector<std::array<uint8_t, 3>> cols0;
        std::vector<std::array<uint8_t, 3>> cols1;
        for (int x = 0; x < 25; ++x) {
            for (int y = 0; y < 25; ++y) {
                for (int z = 0; z < 25; ++z) {
                    uint8_t h = add25[add25[mul25[conj25[x]][z]][mul25[conj25[y]][y]]]
                                     [mul25[conj25[z]][x]];
                    if (h == 0) cols0.push_back({uint8_t(x), uint8_t(y), uint8_t(z)});
                    if (h == 1) cols1.push_back({uint8_t(x), uint8_t(y), uint8_t(z)});
                }
            }
        }
        std::vector<uint8_t> z3;
        for (int x = 1; x < 25; ++x) {
            if (mul25[mul25[x][x]][x] == 1) z3.push_back(uint8_t(x));
        }
        assert(z3.size() == 3);
        auto canon_p = [&](const M3& M) {
            M3 best = M;
            for (uint8_t s : z3) {
                M3 S{};
                for (int i = 0; i < 9; ++i) S[i] = mul25[s][M[i]];
                if (S < best) best = S;
            }
            return best;
        };
        auto eq_p = [&](const M3& A, const M3& B) { return canon_p(A) == canon_p(B); };
        auto mp5 = [&](const M3& A) {
            M3 A2 = mmul(A, A);
            return mmul(mmul(A2, A2), A);
        };
        auto minv = [&](const M3& A) {
            M3 As{};
            for (int r = 0; r < 3; ++r) {
                for (int c = 0; c < 3; ++c) As[3 * r + c] = conj25[A[3 * c + r]];
            }
            return mmul(mmul(J, As), J);
        };

        std::vector<M3> su3;
        std::set<M3> p5_set;
        for (const auto& c0 : cols0) {
            if (!c0[0] && !c0[1] && !c0[2]) continue;
            for (const auto& c2 : cols0) {
                uint8_t h02 = add25[add25[mul25[conj25[c0[0]]][c2[2]]]
                                         [mul25[conj25[c0[1]]][c2[1]]]]
                                   [mul25[conj25[c0[2]]][c2[0]]];
                if (h02 != 1) continue;
                for (const auto& c1 : cols1) {
                    uint8_t h01 = add25[add25[mul25[conj25[c0[0]]][c1[2]]]
                                             [mul25[conj25[c0[1]]][c1[1]]]]
                                       [mul25[conj25[c0[2]]][c1[0]]];
                    if (h01 != 0) continue;
                    uint8_t h12 = add25[add25[mul25[conj25[c1[0]]][c2[2]]]
                                             [mul25[conj25[c1[1]]][c2[1]]]]
                                       [mul25[conj25[c1[2]]][c2[0]]];
                    if (h12 != 0) continue;
                    M3 M = {c0[0], c1[0], c2[0], c0[1], c1[1], c2[1], c0[2], c1[2], c2[2]};
                    if (det3(M) != 1) continue;
                    su3.push_back(M);
                    if (!eq_p(M, I3) && eq_p(mp5(M), I3)) p5_set.insert(canon_p(M));
                }
            }
        }
        assert(su3.size() == 378000 && p5_set.size() == 15624);
        std::vector<M3> p5(p5_set.begin(), p5_set.end());
        M3 u_tr = {1, 0, 5, 0, 1, 0, 0, 0, 1};
        M3 u_rg = {1, 1, 2, 0, 1, 4, 0, 0, 1};
        for (const M3& U : {u_tr, u_rg}) {
            M3 Uinv[5] = {I3, minv(U), {}, {}, {}};
            for (int k = 2; k <= 4; ++k) Uinv[k] = mmul(Uinv[k - 1], Uinv[1]);
            for (const auto& a0 : p5) {
                bool ok = true;
                for (int k = 1; k <= 4; ++k) {
                    if (!eq_p(mp5(mmul(a0, Uinv[k])), I3)) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) continue;
                M3 a1 = mmul(mmul(Uinv[1], a0), U);
                assert(eq_p(mmul(a0, a1), mmul(a1, a0)));
            }
        }
        std::cout << "  PSU_3(F_5) (126,000, ord5=15,624): lv1_noncomm=0 across all classes\n";
    }

    // 3B: PSp_4(F_5) (order 4,680,000, 390,624 Steinberg unipotent order-5 matrices)
    {
        using M4 = std::array<uint8_t, 16>;
        const M4 I4 = {1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1};
        const M4 nI4 = {4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4};
        auto mmul = [](const M4& A, const M4& B) {
            M4 C{};
            for (int r = 0; r < 4; ++r) {
                for (int c = 0; c < 4; ++c) {
                    int s = 0;
                    for (int k = 0; k < 4; ++k) s += A[4 * r + k] * B[4 * k + c];
                    C[4 * r + c] = static_cast<uint8_t>(s % 5);
                }
            }
            return C;
        };
        auto eq_p = [&](const M4& A, const M4& B) { return A == B || A == mmul(nI4, B); };
        auto mp5 = [&](const M4& A) {
            M4 A2 = mmul(A, A);
            return mmul(mmul(A2, A2), A);
        };
        auto symp = [](const std::array<uint8_t, 4>& u, const std::array<uint8_t, 4>& v) {
            int s = u[0] * v[2] + u[1] * v[3] - u[2] * v[0] - u[3] * v[1];
            return ((s % 5) + 5) % 5;
        };
        auto minv = [&](const M4& A) {
            const M4 Om = {0, 0, 1, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 4, 0, 0};
            const M4 nOm = {0, 0, 4, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 1, 0, 0};
            M4 AT{};
            for (int r = 0; r < 4; ++r) {
                for (int c = 0; c < 4; ++c) AT[4 * r + c] = A[4 * c + r];
            }
            return mmul(mmul(nOm, AT), Om);
        };
        auto exp5 = [&](const M4& X) {
            M4 X2 = mmul(X, X);
            M4 X3 = mmul(X2, X);
            M4 R = I4;
            for (int i = 0; i < 16; ++i) {
                R[i] = static_cast<uint8_t>((R[i] + X[i] + 3 * X2[i] + X3[i]) % 5);
            }
            return R;
        };

        std::vector<std::array<uint8_t, 4>> nz;
        for (int a = 0; a < 5; ++a) {
            for (int b = 0; b < 5; ++b) {
                for (int c = 0; c < 5; ++c) {
                    for (int d = 0; d < 5; ++d) {
                        if (a || b || c || d) {
                            nz.push_back({uint8_t(a), uint8_t(b), uint8_t(c), uint8_t(d)});
                        }
                    }
                }
            }
        }
        std::vector<int> perp0[624];
        std::vector<int> one0[624];
        for (int i = 0; i < 624; ++i) {
            for (int j = 0; j < 624; ++j) {
                int w = symp(nz[i], nz[j]);
                if (w == 0) perp0[i].push_back(j);
                else if (w == 1) one0[i].push_back(j);
            }
        }

        std::vector<std::vector<M4>> loc(nth);
        std::vector<std::thread> pool;
        for (unsigned tid = 0; tid < nth; ++tid) {
            pool.emplace_back([&, tid]() {
                for (int c0 = static_cast<int>(tid); c0 < 624; c0 += static_cast<int>(nth)) {
                    for (int c1 : perp0[c0]) {
                        bool prop = false;
                        for (int s = 1; s <= 4; ++s) {
                            if ((nz[c0][0] * s) % 5 == nz[c1][0] &&
                                (nz[c0][1] * s) % 5 == nz[c1][1] &&
                                (nz[c0][2] * s) % 5 == nz[c1][2] &&
                                (nz[c0][3] * s) % 5 == nz[c1][3]) {
                                prop = true;
                                break;
                            }
                        }
                        if (prop) continue;
                        for (int c2 : one0[c0]) {
                            if (symp(nz[c1], nz[c2]) != 0) continue;
                            for (int c3 : perp0[c0]) {
                                if (symp(nz[c1], nz[c3]) != 1) continue;
                                if (symp(nz[c2], nz[c3]) != 0) continue;
                                if ((nz[c0][0] + nz[c1][1] + nz[c2][2] + nz[c3][3]) % 5 != 4) {
                                    continue;
                                }
                                M4 M = {
                                    nz[c0][0], nz[c1][0], nz[c2][0], nz[c3][0],
                                    nz[c0][1], nz[c1][1], nz[c2][1], nz[c3][1],
                                    nz[c0][2], nz[c1][2], nz[c2][2], nz[c3][2],
                                    nz[c0][3], nz[c1][3], nz[c2][3], nz[c3][3]};
                                if (M != I4 && mp5(M) == I4) loc[tid].push_back(M);
                            }
                        }
                    }
                }
            });
        }
        for (auto& th : pool) th.join();
        std::vector<M4> ord5;
        for (auto& v : loc) ord5.insert(ord5.end(), v.begin(), v.end());
        assert(ord5.size() == 390624);

        struct Cls {
            const char* nm;
            M4 U;
            int exp_nc;
            int exp_l2;
        };
        std::vector<Cls> reps = {
            {"rk1_sq", exp5({0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}), 15000, 15000},
            {"rk1_nonsq", exp5({0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}), 15000, 15000},
            {"rk2_split", exp5({0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0}), 10000, 6000},
            {"rk2_nonsq", exp5({0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0}), 3000, 3000},
            {"rk3_sq", exp5({0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 0}), 400, 400},
            {"rk3_nonsq", exp5({0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 0}), 400, 400},
        };
        int tot_nc = 0;
        int tot_l2 = 0;
        for (const auto& rp : reps) {
            M4 Uinv[5] = {I4, minv(rp.U), {}, {}, {}};
            M4 Upos[5] = {I4, rp.U, {}, {}, {}};
            for (int k = 2; k <= 4; ++k) {
                Uinv[k] = mmul(Uinv[k - 1], Uinv[1]);
                Upos[k] = mmul(Upos[k - 1], rp.U);
            }
            std::atomic<int> lnc{0};
            std::atomic<int> l2p{0};
            std::atomic<int> l2m{0};
            std::atomic<int> ll2{0};
            std::vector<std::thread> tpool;
            for (unsigned tid = 0; tid < nth; ++tid) {
                tpool.emplace_back([&, tid]() {
                    int nc = 0;
                    int p2 = 0;
                    int m2 = 0;
                    int v2 = 0;
                    for (size_t idx = tid; idx < ord5.size(); idx += nth) {
                        const M4& a0 = ord5[idx];
                        bool ok = true;
                        for (int k = 1; k <= 4; ++k) {
                            if (!eq_p(mp5(mmul(a0, Uinv[k])), I4)) {
                                ok = false;
                                break;
                            }
                        }
                        if (!ok) continue;
                        M4 a1 = mmul(mmul(Uinv[1], a0), Upos[1]);
                        if (eq_p(mmul(a0, a1), mmul(a1, a0))) continue;
                        ++nc;
                        M4 a2 = mmul(mmul(Uinv[2], a0), Upos[2]);
                        M4 a2i = minv(a2);
                        M4 a0_2 = mmul(a0, a0);
                        M4 a0_m2 = minv(a0_2);
                        M4 wp = mmul(mmul(a1, a0_2), a2i);
                        M4 wm = mmul(mmul(a1, a0_m2), a2i);
                        if (eq_p(mmul(a0, wp), mmul(wp, a0))) ++p2;
                        if (eq_p(mmul(a0, wm), mmul(wm, a0))) ++m2;
                        M4 a0p[5] = {I4, a0, a0_2, mmul(a0_2, a0), minv(a0)};
                        M4 a1p[5] = {I4, a1, mmul(a1, a1), mmul(mmul(a1, a1), a1), minv(a1)};
                        M4 a2p[5] = {I4, a2, mmul(a2, a2), mmul(mmul(a2, a2), a2), a2i};
                        bool ok2 = true;
                        for (int s = 1; s <= 4 && ok2; ++s) {
                            for (int t = 1; t <= 4 && ok2; ++t) {
                                if (!eq_p(mp5(mmul(a0p[s], a1p[t])), I4)) ok2 = false;
                                if (!eq_p(mp5(mmul(a0p[s], a2p[t])), I4)) ok2 = false;
                            }
                        }
                        if (ok2) ++v2;
                    }
                    lnc += nc;
                    l2p += p2;
                    l2m += m2;
                    ll2 += v2;
                });
            }
            for (auto& th : tpool) th.join();
            assert(lnc.load() == rp.exp_nc && ll2.load() == rp.exp_l2);
            assert(l2p.load() == 0 && l2m.load() == 0);
            tot_nc += lnc.load();
            tot_l2 += ll2.load();
        }
        assert(tot_nc == 43800 && tot_l2 == 39800);
        std::cout << "  PSp_4(F_5) (4,680,000, ord5=390,624, 6 classes): lv1_noncomm=43800 "
                  << "lv2_pure32=39800 tw2+-_surv=0\n";
    }

    if (!full_mode) return;

    // 3C (--full): PSL_3(F_9) (order 42,456,960, 1,061,424 ord-5)
    {
        uint8_t add9[9][9]{};
        uint8_t mul9[9][9]{};
        for (int i = 0; i < 9; ++i) {
            for (int j = 0; j < 9; ++j) {
                int a1 = i % 3;
                int b1 = i / 3;
                int a2 = j % 3;
                int b2 = j / 3;
                add9[i][j] = static_cast<uint8_t>(((a1 + a2) % 3) + ((b1 + b2) % 3) * 3);
                int ra = ((a1 * a2 - b1 * b2) % 3 + 3) % 3;
                int rb = (a1 * b2 + b1 * a2) % 3;
                mul9[i][j] = static_cast<uint8_t>(ra + rb * 3);
            }
        }
        using M3 = std::array<uint8_t, 9>;
        const M3 I3 = {1, 0, 0, 0, 1, 0, 0, 0, 1};
        auto mmul = [&](const M3& A, const M3& B) {
            M3 C{};
            for (int r = 0; r < 3; ++r) {
                for (int c = 0; c < 3; ++c) {
                    uint8_t s = 0;
                    for (int k = 0; k < 3; ++k) s = add9[s][mul9[A[3 * r + k]][B[3 * k + c]]];
                    C[3 * r + c] = s;
                }
            }
            return C;
        };
        auto mp5 = [&](const M3& A) {
            M3 A2 = mmul(A, A);
            return mmul(mmul(A2, A2), A);
        };
        auto pack = [](const M3& A) {
            uint32_t v = 0;
            for (int i = 0; i < 9; ++i) v = v * 9 + A[i];
            return v;
        };
        auto unpack = [](uint32_t v) {
            M3 A{};
            for (int i = 8; i >= 0; --i) {
                A[i] = static_cast<uint8_t>(v % 9);
                v /= 9;
            }
            return A;
        };
        M3 U = {1, 0, 0, 0, 0, 2, 0, 1, 7};
        M3 U2 = mmul(U, U);
        std::vector<std::pair<M3, M3>> gens;
        for (int r = 0; r < 3; ++r) {
            for (int c = 0; c < 3; ++c) {
                if (r == c) continue;
                for (uint8_t val : {uint8_t(1), uint8_t(3)}) {
                    M3 G = I3;
                    M3 Gi = I3;
                    G[3 * r + c] = val;
                    Gi[3 * r + c] = (val == 1) ? 2 : 6;
                    gens.emplace_back(G, Gi);
                }
            }
        }
        std::unordered_set<uint32_t> seen;
        seen.reserve(1200000);
        std::vector<uint32_t> q;
        q.reserve(1100000);
        for (M3 s : {U, U2}) {
            if (seen.insert(pack(s)).second) q.push_back(pack(s));
        }
        for (size_t h = 0; h < q.size(); ++h) {
            M3 cur = unpack(q[h]);
            for (const auto& [G, Gi] : gens) {
                uint32_t pn = pack(mmul(mmul(G, cur), Gi));
                if (seen.insert(pn).second) q.push_back(pn);
            }
        }
        assert(q.size() == 1061424);
        M3 Upos[5] = {I3, U, U2, mmul(U2, U), mmul(mmul(U2, U), U)};
        M3 Uinv[5] = {I3, Upos[4], Upos[3], Upos[2], Upos[1]};
        std::atomic<int> lnc{0};
        std::vector<std::thread> pool;
        for (unsigned tid = 0; tid < nth; ++tid) {
            pool.emplace_back([&, tid]() {
                int loc = 0;
                for (size_t idx = tid; idx < q.size(); idx += nth) {
                    M3 a0 = unpack(q[idx]);
                    bool ok = true;
                    for (int k = 1; k <= 4; ++k) {
                        M3 p = mmul(a0, Uinv[k]);
                        if (p == I3 || mp5(p) != I3) {
                            ok = false;
                            break;
                        }
                    }
                    if (!ok) continue;
                    M3 a1 = mmul(mmul(Uinv[1], a0), Upos[1]);
                    if (mmul(a0, a1) != mmul(a1, a0)) ++loc;
                }
                lnc += loc;
            });
        }
        for (auto& th : pool) th.join();
        assert(lnc.load() == 0);
        std::cout << "  PSL_3(F_9) (42,456,960, ord5=1,061,424): lv1_noncomm=0\n";
    }

    // 3D (--full): PSL_3(F_11) (order 212,427,600, 4,312,924 ord-5 across 6 classes)
    {
        using V3 = std::array<int, 3>;
        using M3 = std::array<uint8_t, 9>;
        const M3 I3 = {1, 0, 0, 0, 1, 0, 0, 0, 1};
        int inv11[11] = {0, 1, 6, 4, 3, 9, 2, 8, 7, 5, 10};
        std::vector<V3> pts;
        for (int a = 0; a < 11; ++a) {
            for (int b = 0; b < 11; ++b) {
                for (int c = 0; c < 11; ++c) {
                    if (!a && !b && !c) continue;
                    int fnz = a ? a : (b ? b : c);
                    if (fnz == 1) pts.push_back({a, b, c});
                }
            }
        }
        assert(pts.size() == 133);
        auto mmul = [](const M3& A, const M3& B) {
            M3 C{};
            for (int r = 0; r < 3; ++r) {
                for (int c = 0; c < 3; ++c) {
                    int s = 0;
                    for (int k = 0; k < 3; ++k) s += A[3 * r + k] * B[3 * k + c];
                    C[3 * r + c] = static_cast<uint8_t>(s % 11);
                }
            }
            return C;
        };
        auto mp5 = [&](const M3& A) {
            M3 A2 = mmul(A, A);
            return mmul(mmul(A2, A2), A);
        };
        int zp[5] = {1, 3, 9, 5, 4};
        std::vector<M3> ord5;
        ord5.reserve(4312924);
        for (int r = 1; r <= 4; ++r) {
            int l1 = zp[r];
            int l2 = zp[(10 - 2 * r) % 5];
            int df = (l2 - l1 + 11) % 11;
            for (const V3& w : pts) {
                for (const V3& v : pts) {
                    int d = (w[0] * v[0] + w[1] * v[1] + w[2] * v[2]) % 11;
                    if (!d) continue;
                    int cf = (df * inv11[d]) % 11;
                    M3 M{};
                    for (int i = 0; i < 3; ++i) {
                        for (int j = 0; j < 3; ++j) {
                            M[3 * i + j] = static_cast<uint8_t>(
                                ((i == j ? l1 : 0) + cf * v[i] * w[j]) % 11);
                        }
                    }
                    ord5.push_back(M);
                }
            }
        }
        assert(ord5.size() == 64372);
        std::vector<std::vector<M3>> loc(nth);
        std::vector<std::thread> gpool;
        for (unsigned tid = 0; tid < nth; ++tid) {
            gpool.emplace_back([&, tid]() {
                for (int i0 = static_cast<int>(tid); i0 < 133; i0 += static_cast<int>(nth)) {
                    const V3& v0 = pts[i0];
                    for (int i1 = 0; i1 < 133; ++i1) {
                        if (i1 == i0) continue;
                        const V3& v1 = pts[i1];
                        int n0 = ((v0[1] * v1[2] - v0[2] * v1[1]) % 11 + 11) % 11;
                        int n1 = ((v0[2] * v1[0] - v0[0] * v1[2]) % 11 + 11) % 11;
                        int n2 = ((v0[0] * v1[1] - v0[1] * v1[0]) % 11 + 11) % 11;
                        for (int i2 = 0; i2 < 133; ++i2) {
                            const V3& v2 = pts[i2];
                            int det = (n0 * v2[0] + n1 * v2[1] + n2 * v2[2]) % 11;
                            if (!det) continue;
                            int idet = inv11[det];
                            int r0[3] = {
                                (((v1[1] * v2[2] - v1[2] * v2[1]) % 11 + 11) * idet) % 11,
                                (((v1[2] * v2[0] - v1[0] * v2[2]) % 11 + 11) * idet) % 11,
                                (((v1[0] * v2[1] - v1[1] * v2[0]) % 11 + 11) * idet) % 11};
                            int r1[3] = {
                                (((v2[1] * v0[2] - v2[2] * v0[1]) % 11 + 11) * idet) % 11,
                                (((v2[2] * v0[0] - v2[0] * v0[2]) % 11 + 11) * idet) % 11,
                                (((v2[0] * v0[1] - v2[1] * v0[0]) % 11 + 11) * idet) % 11};
                            int r2[3] = {(n0 * idet) % 11, (n1 * idet) % 11, (n2 * idet) % 11};
                            for (auto [l0, l1, l2] :
                                 {std::tuple{1, 3, 4}, std::tuple{1, 9, 5}}) {
                                M3 M{};
                                for (int a = 0; a < 3; ++a) {
                                    for (int b = 0; b < 3; ++b) {
                                        int val = v0[a] * l0 * r0[b] + v1[a] * l1 * r1[b] +
                                                  v2[a] * l2 * r2[b];
                                        M[3 * a + b] = static_cast<uint8_t>(val % 11);
                                    }
                                }
                                loc[tid].push_back(M);
                            }
                        }
                    }
                }
            });
        }
        for (auto& th : gpool) th.join();
        for (auto& v : loc) ord5.insert(ord5.end(), v.begin(), v.end());
        assert(ord5.size() == 4312924);

        struct U11 {
            M3 U;
            int exp_nc;
        };
        std::vector<U11> ureps = {
            {{1, 0, 0, 0, 3, 0, 0, 0, 4}, 400},
            {{1, 0, 0, 0, 9, 0, 0, 0, 5}, 400},
            {{3, 0, 0, 0, 3, 0, 0, 0, 5}, 0},
            {{9, 0, 0, 0, 9, 0, 0, 0, 3}, 0},
            {{5, 0, 0, 0, 5, 0, 0, 0, 4}, 0},
            {{4, 0, 0, 0, 4, 0, 0, 0, 9}, 0},
        };
        bool ok_tr[11]{};
        for (int t : {0, 3, 4, 6, 8, 10}) ok_tr[t] = true;
        int tot_nc = 0;
        for (const auto& ur : ureps) {
            M3 Upos[5] = {I3, ur.U, mmul(ur.U, ur.U), {}, {}};
            Upos[3] = mmul(Upos[2], ur.U);
            Upos[4] = mmul(Upos[3], ur.U);
            M3 Uinv[5] = {I3, Upos[4], Upos[3], Upos[2], Upos[1]};
            std::atomic<int> lnc{0};
            std::atomic<int> l2p{0};
            std::atomic<int> l2m{0};
            std::atomic<int> ll2{0};
            std::vector<std::thread> pool;
            for (unsigned tid = 0; tid < nth; ++tid) {
                pool.emplace_back([&, tid]() {
                    int nc = 0;
                    int p2 = 0;
                    int m2 = 0;
                    int v2 = 0;
                    for (size_t idx = tid; idx < ord5.size(); idx += nth) {
                        const M3& a0 = ord5[idx];
                        bool tr_ok = true;
                        for (int k = 1; k <= 4; ++k) {
                            int tr = (a0[0] * Uinv[k][0] + a0[4] * Uinv[k][4] +
                                      a0[8] * Uinv[k][8]) % 11;
                            if (!ok_tr[tr]) {
                                tr_ok = false;
                                break;
                            }
                        }
                        if (!tr_ok) continue;
                        bool ok = true;
                        for (int k = 1; k <= 4; ++k) {
                            M3 p = mmul(a0, Uinv[k]);
                            if (p == I3 || mp5(p) != I3) {
                                ok = false;
                                break;
                            }
                        }
                        if (!ok) continue;
                        M3 a1 = mmul(mmul(Uinv[1], a0), Upos[1]);
                        if (mmul(a0, a1) == mmul(a1, a0)) continue;
                        ++nc;
                        M3 a2 = mmul(mmul(Uinv[2], a0), Upos[2]);
                        M3 a0_2 = mmul(a0, a0);
                        M3 a0_3 = mmul(a0_2, a0);
                        M3 a2_2 = mmul(a2, a2);
                        M3 a2i = mmul(a2_2, a2_2);
                        M3 wp = mmul(mmul(a1, a0_2), a2i);
                        M3 wm = mmul(mmul(a1, a0_3), a2i);
                        if (mmul(a0, wp) == mmul(wp, a0)) ++p2;
                        if (mmul(a0, wm) == mmul(wm, a0)) ++m2;
                        M3 a1_2 = mmul(a1, a1);
                        M3 a0p[5] = {I3, a0, a0_2, a0_3, mmul(a0_2, a0_2)};
                        M3 a1p[5] = {I3, a1, a1_2, mmul(a1_2, a1), mmul(a1_2, a1_2)};
                        M3 a2p[5] = {I3, a2, a2_2, mmul(a2_2, a2), a2i};
                        bool ok2 = true;
                        for (int s = 1; s <= 4 && ok2; ++s) {
                            for (int t = 1; t <= 4 && ok2; ++t) {
                                if (mp5(mmul(a0p[s], a1p[t])) != I3) ok2 = false;
                                if (mp5(mmul(a0p[s], a2p[t])) != I3) ok2 = false;
                            }
                        }
                        if (ok2) ++v2;
                    }
                    lnc += nc;
                    l2p += p2;
                    l2m += m2;
                    ll2 += v2;
                });
            }
            for (auto& th : pool) th.join();
            assert(lnc.load() == ur.exp_nc && l2p.load() == 0 && l2m.load() == 0);
            assert(ll2.load() == 0);
            tot_nc += lnc.load();
        }
        assert(tot_nc == 800);
        std::cout << "  PSL_3(F_11) (212,427,600, ord5=4,312,924, 6 classes): "
                  << "lv1_noncomm=800 tw2+-_surv=0 lv2_pure32=0\n";
    }
}

// ============================================================================
// Part 4: Universal (5^2, 5^2) & Complete A_15 (653,837,184,000) Classification
// ============================================================================

static void verify_schreier_sims_a15(
    const std::array<uint8_t, 15>& u, const std::array<uint8_t, 15>& a0) {
    using P15 = std::array<uint8_t, 15>;
    const P15 id15 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14};
    auto pmul = [](const P15& a, const P15& b) {
        P15 c{};
        for (int i = 0; i < 15; ++i) c[i] = b[a[i]];
        return c;
    };
    auto pinv = [](const P15& a) {
        P15 c{};
        for (int i = 0; i < 15; ++i) c[a[i]] = static_cast<uint8_t>(i);
        return c;
    };

    std::vector<std::map<uint8_t, P15>> trans(15);
    for (int i = 0; i < 15; ++i) trans[i][static_cast<uint8_t>(i)] = id15;
    std::vector<std::vector<P15>> gens_at(15);

    auto sift = [&](P15 g) -> std::pair<int, P15> {
        for (int i = 0; i < 15; ++i) {
            uint8_t img = g[i];
            auto it = trans[i].find(img);
            if (it == trans[i].end()) return {i, g};
            g = pmul(g, pinv(it->second));
        }
        return {-1, g};
    };
    auto rebuild = [&](int lvl) {
        uint8_t b = static_cast<uint8_t>(lvl);
        trans[lvl].clear();
        trans[lvl][b] = id15;
        std::vector<uint8_t> q = {b};
        while (!q.empty()) {
            uint8_t x = q.back();
            q.pop_back();
            P15 tx = trans[lvl][x];
            for (const P15& g : gens_at[lvl]) {
                uint8_t y = g[x];
                if (!trans[lvl].count(y)) {
                    trans[lvl][y] = pmul(tx, g);
                    q.push_back(y);
                }
            }
        }
    };

    std::vector<P15> queue = {u, a0};
    while (!queue.empty()) {
        P15 g = queue.back();
        queue.pop_back();
        if (g == id15) continue;
        auto [lvl, rem] = sift(g);
        if (lvl == -1) continue;
        for (int k = 0; k <= lvl; ++k) {
            gens_at[k].push_back(rem);
            rebuild(k);
        }
        for (int k = 0; k <= lvl; ++k) {
            auto snap = trans[k];
            for (const auto& [x, tx] : snap) {
                for (const P15& h : gens_at[k]) {
                    uint8_t y = h[x];
                    P15 sg = pmul(pmul(tx, h), pinv(trans[k][y]));
                    if (sg != id15 && sift(sg).first != -1) queue.push_back(sg);
                }
            }
        }
    }
    unsigned long long order = 1;
    for (int i = 0; i < 15; ++i) order *= trans[i].size();
    assert(order == 653837184000ULL);
}

static void verify_infinite_perm_and_a15(bool full_mode) {
    std::cout << "\n=== Part 4: Universal (5^2, 5^2) & Complete A_15 Classification ===\n";
    unsigned nth = std::min<unsigned>(
        24, std::max<unsigned>(1, std::thread::hardware_concurrency()));

    // 4A: Universal infinite-set double-5-cycle (5^2, 5^2)
    {
        using P18 = std::array<uint8_t, 18>;
        const P18 id18 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17};
        const P18 u = {1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 10, 11, 12, 13, 14, 15, 16, 17};
        auto pmul = [](const P18& a, const P18& b) {
            P18 c{};
            for (int i = 0; i < 18; ++i) c[i] = b[a[i]];
            return c;
        };
        auto is_p5 = [](const P18& p) {
            for (int i = 0; i < 18; ++i) {
                if (p[p[p[p[p[i]]]]] != i) return false;
            }
            return true;
        };
        P18 uinv[5];
        uinv[0] = id18;
        for (int i = 0; i < 18; ++i) uinv[1][u[i]] = static_cast<uint8_t>(i);
        for (int k = 2; k <= 4; ++k) uinv[k] = pmul(uinv[k - 1], uinv[1]);

        std::vector<std::pair<int, int>> pairs;
        for (int m1 = 0; m1 < 10; ++m1) {
            for (int m2 = m1 + 1; m2 < 10; ++m2) pairs.emplace_back(m1, m2);
        }
        std::atomic<unsigned long long> ccnt{0};
        std::atomic<unsigned long long> lall{0};
        std::atomic<unsigned long long> lnc{0};
        std::atomic<size_t> nxt{0};
        std::vector<std::thread> pool;
        for (unsigned tid = 0; tid < nth; ++tid) {
            pool.emplace_back([&]() {
                unsigned long long lc = 0;
                unsigned long long la = 0;
                unsigned long long ln = 0;
                for (;;) {
                    size_t pid = nxt.fetch_add(1);
                    if (pid >= pairs.size()) break;
                    int m1 = pairs[pid].first;
                    int m2 = pairs[pid].second;
                    int c1[5] = {m1, 0, 0, 0, 0};
                    int c2[5] = {m2, 0, 0, 0, 0};
                    auto dfs2 = [&](auto& self2, int pos, uint32_t used, int ne) -> void {
                        if (pos == 5) {
                            ++lc;
                            P18 a0 = id18;
                            for (int i = 0; i < 5; ++i) a0[c1[i]] = uint8_t(c1[(i + 1) % 5]);
                            for (int i = 0; i < 5; ++i) a0[c2[i]] = uint8_t(c2[(i + 1) % 5]);
                            for (int k = 1; k <= 4; ++k) {
                                if (!is_p5(pmul(a0, uinv[k]))) return;
                            }
                            ++la;
                            if (pmul(a0, u) != pmul(u, a0)) ++ln;
                            return;
                        }
                        for (int v = m2 + 1; v < 10; ++v) {
                            if (used & (1u << v)) continue;
                            c2[pos] = v;
                            self2(self2, pos + 1, used | (1u << v), ne);
                        }
                        c2[pos] = ne;
                        self2(self2, pos + 1, used | (1u << ne), ne + 1);
                    };
                    auto dfs1 = [&](auto& self1, int pos, uint32_t used, int ne) -> void {
                        if (pos == 5) {
                            dfs2(dfs2, 1, used, ne);
                            return;
                        }
                        for (int v = m1 + 1; v < 10; ++v) {
                            if (used & (1u << v)) continue;
                            c1[pos] = v;
                            self1(self1, pos + 1, used | (1u << v), ne);
                        }
                        c1[pos] = ne;
                        self1(self1, pos + 1, used | (1u << ne), ne + 1);
                    };
                    dfs1(dfs1, 1, (1u << m1) | (1u << m2), 10);
                }
                ccnt += lc;
                lall += la;
                lnc += ln;
            });
        }
        for (auto& th : pool) th.join();
        assert(ccnt.load() == 4690701ULL && lall.load() == 16ULL && lnc.load() == 0ULL);
        std::cout << "  Universal (5^2, 5^2) on any set alpha: S_8_forms=4690701 "
                  << "lv1_all=16 lv1_noncomm=0\n";
    }

    // 4B: A_15 (5^3, 5^3) exhaustive (1,743,565,824 triple 5-cycles)
    {
        using P15 = std::array<uint8_t, 15>;
        const P15 id15 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14};
        const P15 u = {1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10};
        auto pmul = [](const P15& a, const P15& b) {
            P15 c{};
            for (int i = 0; i < 15; ++i) c[i] = b[a[i]];
            return c;
        };
        auto is_p5 = [](const P15& p) {
            for (int i = 0; i < 15; ++i) {
                if (p[p[p[p[p[i]]]]] != i) return false;
            }
            return true;
        };
        P15 uinv[5];
        uinv[0] = id15;
        for (int i = 0; i < 15; ++i) uinv[1][u[i]] = static_cast<uint8_t>(i);
        for (int k = 2; k <= 4; ++k) uinv[k] = pmul(uinv[k - 1], uinv[1]);

        struct C1Job {
            std::array<uint8_t, 5> c1;
            uint16_t mask1;
            int ctype;
        };
        std::vector<C1Job> jobs;
        for (int x1 = 1; x1 < 15; ++x1) {
            for (int x2 = 1; x2 < 15; ++x2) {
                if (x2 == x1) continue;
                for (int x3 = 1; x3 < 15; ++x3) {
                    if (x3 == x1 || x3 == x2) continue;
                    for (int x4 = 1; x4 < 15; ++x4) {
                        if (x4 == x1 || x4 == x2 || x4 == x3) continue;
                        int arr[4] = {x1, x2, x3, x4};
                        int fg5 = -1;
                        int fg10 = -1;
                        for (int i = 0; i < 4; ++i) {
                            if (arr[i] >= 5 && fg5 == -1) fg5 = arr[i];
                            if (arr[i] >= 10 && fg10 == -1) fg10 = arr[i];
                        }
                        uint16_t m = uint16_t(1 | (1 << x1) | (1 << x2) | (1 << x3) | (1 << x4));
                        if (fg5 == -1) {
                            jobs.push_back(
                                {{0, uint8_t(x1), uint8_t(x2), uint8_t(x3), uint8_t(x4)}, m, 0});
                        } else if (fg5 == 5 && fg10 == -1) {
                            jobs.push_back(
                                {{0, uint8_t(x1), uint8_t(x2), uint8_t(x3), uint8_t(x4)}, m, 2});
                        } else if (fg5 == 5 && fg10 == 10) {
                            jobs.push_back(
                                {{0, uint8_t(x1), uint8_t(x2), uint8_t(x3), uint8_t(x4)}, m, 1});
                        }
                    }
                }
            }
        }
        assert(jobs.size() == 984);
        std::atomic<unsigned long long> tot{0};
        std::atomic<unsigned long long> lnc{0};
        std::atomic<size_t> nxt{0};
        std::vector<std::thread> pool;
        for (unsigned tid = 0; tid < nth; ++tid) {
            pool.emplace_back([&]() {
                unsigned long long lt = 0;
                unsigned long long ln = 0;
                for (;;) {
                    size_t jid = nxt.fetch_add(1);
                    if (jid >= jobs.size()) break;
                    const auto& jb = jobs[jid];
                    P15 a0{};
                    for (int i = 0; i < 5; ++i) a0[jb.c1[i]] = jb.c1[(i + 1) % 5];
                    int rem10[10];
                    int rc = 0;
                    for (int v = 1; v < 15; ++v) {
                        if (!(jb.mask1 & (1 << v))) rem10[rc++] = v;
                    }
                    int m2 = rem10[0];
                    for (int i1 = 1; i1 < 10; ++i1) {
                        for (int i2 = 1; i2 < 10; ++i2) {
                            if (i2 == i1) continue;
                            for (int i3 = 1; i3 < 10; ++i3) {
                                if (i3 == i1 || i3 == i2) continue;
                                for (int i4 = 1; i4 < 10; ++i4) {
                                    if (i4 == i1 || i4 == i2 || i4 == i3) continue;
                                    int y[4] = {rem10[i1], rem10[i2], rem10[i3], rem10[i4]};
                                    unsigned long long wt = 0;
                                    if (jb.ctype == 0) wt = 1;
                                    else if (jb.ctype == 1) wt = 50;
                                    else {
                                        int fg10 = -1;
                                        for (int q = 0; q < 4; ++q) {
                                            if (y[q] >= 10) {
                                                fg10 = y[q];
                                                break;
                                            }
                                        }
                                        if (fg10 == -1) wt = 10;
                                        else if (fg10 == 10) wt = 50;
                                        else continue;
                                    }
                                    a0[m2] = uint8_t(y[0]);
                                    a0[y[0]] = uint8_t(y[1]);
                                    a0[y[1]] = uint8_t(y[2]);
                                    a0[y[2]] = uint8_t(y[3]);
                                    a0[y[3]] = uint8_t(m2);
                                    uint16_t msk2 = uint16_t(
                                        jb.mask1 | (1 << m2) | (1 << y[0]) | (1 << y[1]) |
                                        (1 << y[2]) | (1 << y[3]));
                                    int rem5[5];
                                    int r5 = 0;
                                    for (int v = 1; v < 15; ++v) {
                                        if (!(msk2 & (1 << v))) rem5[r5++] = v;
                                    }
                                    for (int p1 = 1; p1 < 5; ++p1) {
                                        for (int p2 = 1; p2 < 5; ++p2) {
                                            if (p2 == p1) continue;
                                            for (int p3 = 1; p3 < 5; ++p3) {
                                                if (p3 == p1 || p3 == p2) continue;
                                                int p4 = 10 - p1 - p2 - p3;
                                                a0[rem5[0]] = uint8_t(rem5[p1]);
                                                a0[rem5[p1]] = uint8_t(rem5[p2]);
                                                a0[rem5[p2]] = uint8_t(rem5[p3]);
                                                a0[rem5[p3]] = uint8_t(rem5[p4]);
                                                a0[rem5[p4]] = uint8_t(rem5[0]);
                                                lt += wt;
                                                bool ok = true;
                                                for (int k = 1; k <= 4; ++k) {
                                                    if (!is_p5(pmul(a0, uinv[k]))) {
                                                        ok = false;
                                                        break;
                                                    }
                                                }
                                                if (!ok) continue;
                                                P15 a1 = pmul(pmul(uinv[1], a0), u);
                                                if (pmul(a0, a1) != pmul(a1, a0)) ln += wt;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                tot += lt;
                lnc += ln;
            });
        }
        for (auto& th : pool) th.join();
        assert(tot.load() == 1743565824ULL && lnc.load() == 0ULL);
        std::cout << "  A_15 (5^3, 5^3) exhaustive: weighted=1743565824 lv1_noncomm=0\n";
    }

    // 4C: (5^3, 5^2) inside A_15 (default) or universal S_8-reduced on any set alpha (--full)
    {
        using P23 = std::array<uint8_t, 23>;
        P23 id23{};
        P23 u{};
        for (int i = 0; i < 23; ++i) {
            id23[i] = static_cast<uint8_t>(i);
            u[i] = static_cast<uint8_t>(i);
        }
        for (int b = 0; b < 3; ++b) {
            for (int j = 0; j < 5; ++j) u[5 * b + j] = static_cast<uint8_t>(5 * b + (j + 1) % 5);
        }
        auto pmul = [](const P23& a, const P23& b) {
            P23 c{};
            for (int i = 0; i < 23; ++i) c[i] = b[a[i]];
            return c;
        };
        auto is_p5 = [](const P23& p) {
            for (int i = 0; i < 23; ++i) {
                if (p[p[p[p[p[i]]]]] != i) return false;
            }
            return true;
        };
        P23 uinv[5];
        uinv[0] = id23;
        for (int i = 0; i < 23; ++i) uinv[1][u[i]] = static_cast<uint8_t>(i);
        for (int k = 2; k <= 4; ++k) uinv[k] = pmul(uinv[k - 1], uinv[1]);

        std::atomic<unsigned long long> ccnt{0};
        std::atomic<unsigned long long> lall{0};
        std::atomic<unsigned long long> lnc{0};
        std::atomic<int> nxt_m2{1};
        std::vector<std::thread> pool;
        for (unsigned tid = 0; tid < std::min<unsigned>(14, nth); ++tid) {
            pool.emplace_back([&]() {
                unsigned long long lc = 0;
                unsigned long long la = 0;
                unsigned long long ln = 0;
                for (;;) {
                    int m2 = nxt_m2.fetch_add(1);
                    if (m2 >= 15) break;
                    int c1[5] = {0, 0, 0, 0, 0};
                    int c2[5] = {m2, 0, 0, 0, 0};
                    auto dfs2 = [&](auto& self2, int pos, uint32_t used, int ne) -> void {
                        if (pos == 5) {
                            ++lc;
                            P23 a0 = id23;
                            for (int i = 0; i < 5; ++i) a0[c1[i]] = uint8_t(c1[(i + 1) % 5]);
                            for (int i = 0; i < 5; ++i) a0[c2[i]] = uint8_t(c2[(i + 1) % 5]);
                            for (int k = 1; k <= 4; ++k) {
                                if (!is_p5(pmul(a0, uinv[k]))) return;
                            }
                            ++la;
                            if (pmul(a0, u) != pmul(u, a0)) ++ln;
                            return;
                        }
                        for (int v = m2 + 1; v < 15; ++v) {
                            if (used & (1u << v)) continue;
                            c2[pos] = v;
                            self2(self2, pos + 1, used | (1u << v), ne);
                        }
                        if (full_mode) {
                            c2[pos] = ne;
                            self2(self2, pos + 1, used | (1u << ne), ne + 1);
                        }
                    };
                    auto dfs1 = [&](auto& self1, int pos, uint32_t used, int ne) -> void {
                        if (pos == 5) {
                            dfs2(dfs2, 1, used, ne);
                            return;
                        }
                        for (int v = 1; v < 15; ++v) {
                            if (used & (1u << v)) continue;
                            c1[pos] = v;
                            self1(self1, pos + 1, used | (1u << v), ne);
                        }
                        if (full_mode) {
                            c1[pos] = ne;
                            self1(self1, pos + 1, used | (1u << ne), ne + 1);
                        }
                    };
                    dfs1(dfs1, 1, 1u | (1u << m2), 15);
                }
                ccnt += lc;
                lall += la;
                lnc += ln;
            });
        }
        for (auto& th : pool) th.join();
        assert(lall.load() == 32ULL && lnc.load() == 0ULL);
        if (full_mode) assert(ccnt.load() == 530798282ULL);
        std::cout << "  " << (full_mode ? "Universal (5^3, 5^2) on alpha" : "A_15 (5^3, 5^2)")
                  << ": forms=" << ccnt.load() << " lv1_all=32 lv1_noncomm=0\n";
    }

    // 4D: A_15 (5^2, 5^3) exhaustive (72,000 surjective Level-1 pairs killed by tw1+-, tw2+-, lv2)
    {
        using P15 = std::array<uint8_t, 15>;
        const P15 id15 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14};
        const P15 u = {1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 10, 11, 12, 13, 14};
        auto pmul = [](const P15& a, const P15& b) {
            P15 c{};
            for (int i = 0; i < 15; ++i) c[i] = b[a[i]];
            return c;
        };
        auto pinv = [](const P15& a) {
            P15 c{};
            for (int i = 0; i < 15; ++i) c[a[i]] = static_cast<uint8_t>(i);
            return c;
        };
        auto is_p5 = [](const P15& p) {
            for (int i = 0; i < 15; ++i) {
                if (p[p[p[p[p[i]]]]] != i) return false;
            }
            return true;
        };
        P15 uinv[5];
        P15 upos[5];
        uinv[0] = id15;
        uinv[1] = pinv(u);
        upos[0] = id15;
        upos[1] = u;
        for (int k = 2; k <= 4; ++k) {
            uinv[k] = pmul(uinv[k - 1], uinv[1]);
            upos[k] = pmul(upos[k - 1], u);
        }

        struct Seed {
            std::array<uint8_t, 5> c1;
            uint16_t mask1;
            int ne1;
        };
        std::vector<Seed> seeds;
        int cur1[5] = {0, 0, 0, 0, 0};
        auto dfs_s = [&](auto& self, int pos, uint16_t msk, int ne) -> void {
            if (pos == 5) {
                seeds.push_back(
                    {{0, uint8_t(cur1[1]), uint8_t(cur1[2]), uint8_t(cur1[3]), uint8_t(cur1[4])},
                     msk, ne});
                return;
            }
            for (int v = 1; v < 10; ++v) {
                if (!(msk & (1u << v))) {
                    cur1[pos] = v;
                    self(self, pos + 1, uint16_t(msk | (1u << v)), ne);
                }
            }
            cur1[pos] = ne;
            self(self, pos + 1, uint16_t(msk | (1u << ne)), ne + 1);
        };
        dfs_s(dfs_s, 1, 1u, 10);
        assert(seeds.size() == 5509);

        std::atomic<unsigned long long> tot{0};
        std::atomic<unsigned long long> lall{0};
        std::atomic<unsigned long long> row_nc{0};
        std::atomic<unsigned long long> any_surv{0};
        std::atomic<size_t> nxt{0};
        std::vector<std::thread> pool;
        for (unsigned tid = 0; tid < nth; ++tid) {
            pool.emplace_back([&]() {
                unsigned long long lt = 0;
                unsigned long long la = 0;
                unsigned long long lr = 0;
                unsigned long long ls = 0;
                for (;;) {
                    size_t sid = nxt.fetch_add(1);
                    if (sid >= seeds.size()) break;
                    const auto& sd = seeds[sid];
                    int m2 = -1;
                    for (int v = 1; v < 10; ++v) {
                        if (!(sd.mask1 & (1u << v))) {
                            m2 = v;
                            break;
                        }
                    }
                    int c2[5] = {m2, 0, 0, 0, 0};
                    int c3[5] = {0, 0, 0, 0, 0};
                    P15 a0{};
                    for (int i = 0; i < 5; ++i) a0[sd.c1[i]] = sd.c1[(i + 1) % 5];

                    auto eval = [&](unsigned long long wt) {
                        lt += wt;
                        for (int k = 1; k <= 4; ++k) {
                            if (!is_p5(pmul(a0, uinv[k]))) return;
                        }
                        la += wt;
                        if (pmul(a0, u) == pmul(u, a0)) return;
                        P15 a1 = pmul(pmul(uinv[1], a0), upos[1]);
                        assert(pmul(a0, a1) != pmul(a1, a0));
                        lr += wt;
                        P15 a2 = pmul(pmul(uinv[2], a0), upos[2]);
                        P15 a2i = pinv(a2);
                        P15 a0_2 = pmul(a0, a0);
                        P15 a0_m1 = pinv(a0);
                        P15 a0_m2 = pinv(a0_2);
                        for (const P15& mid : {a0, a0_m1, a0_2, a0_m2}) {
                            P15 w = pmul(pmul(a1, mid), a2i);
                            if (pmul(a0, w) == pmul(w, a0)) ls += wt;
                        }
                        P15 a1_2 = pmul(a1, a1);
                        P15 a2_2 = pmul(a2, a2);
                        P15 a0p[5] = {id15, a0, a0_2, pmul(a0_2, a0), a0_m1};
                        P15 a1p[5] = {id15, a1, a1_2, pmul(a1_2, a1), pinv(a1)};
                        P15 a2p[5] = {id15, a2, a2_2, pmul(a2_2, a2), a2i};
                        bool ok2 = true;
                        for (int s = 1; s <= 4 && ok2; ++s) {
                            for (int t = 1; t <= 4 && ok2; ++t) {
                                if (!is_p5(pmul(a0p[s], a1p[t]))) ok2 = false;
                                if (!is_p5(pmul(a0p[s], a2p[t]))) ok2 = false;
                            }
                        }
                        if (ok2) ls += wt;
                    };

                    auto dfs3 = [&](auto& self3, int pos, uint16_t msk, int ne) -> void {
                        if (pos == 5) {
                            for (int i = 0; i < 5; ++i) a0[c3[i]] = uint8_t(c3[(i + 1) % 5]);
                            eval(120);
                            return;
                        }
                        for (int v = c3[0] + 1; v < 10; ++v) {
                            if (!(msk & (1u << v))) {
                                c3[pos] = v;
                                self3(self3, pos + 1, uint16_t(msk | (1u << v)), ne);
                            }
                        }
                        if (ne < 15) {
                            c3[pos] = ne;
                            self3(self3, pos + 1, uint16_t(msk | (1u << ne)), ne + 1);
                        }
                    };
                    auto dfs2 = [&](auto& self2, int pos, uint16_t msk, int ne) -> void {
                        if (pos == 5) {
                            for (int i = 0; i < 5; ++i) a0[c2[i]] = uint8_t(c2[(i + 1) % 5]);
                            if (ne == 10) {
                                for (int i = 0; i < 5; ++i) {
                                    a0[10 + i] = uint8_t(10 + (i + 1) % 5);
                                }
                                eval(24);
                            } else {
                                int m3 = -1;
                                for (int v = 1; v < 10; ++v) {
                                    if (!(msk & (1u << v))) {
                                        m3 = v;
                                        break;
                                    }
                                }
                                c3[0] = m3;
                                dfs3(dfs3, 1, uint16_t(msk | (1u << m3)), ne);
                            }
                            return;
                        }
                        for (int v = m2 + 1; v < 10; ++v) {
                            if (!(msk & (1u << v))) {
                                c2[pos] = v;
                                self2(self2, pos + 1, uint16_t(msk | (1u << v)), ne);
                            }
                        }
                        if (ne < 15) {
                            c2[pos] = ne;
                            self2(self2, pos + 1, uint16_t(msk | (1u << ne)), ne + 1);
                        }
                    };
                    dfs2(dfs2, 1, uint16_t(sd.mask1 | (1u << m2)), sd.ne1);
                }
                tot += lt;
                lall += la;
                row_nc += lr;
                any_surv += ls;
            });
        }
        for (auto& th : pool) th.join();
        assert(tot.load() == 1743565824ULL);
        assert(lall.load() == 72384ULL && row_nc.load() == 72000ULL && any_surv.load() == 0ULL);
        const P15 wit_a0 = {5, 9, 8, 7, 6, 1, 12, 11, 3, 10, 0, 2, 13, 14, 4};
        verify_schreier_sims_a15(u, wit_a0);
        std::cout << "  A_15 (5^2, 5^3) exhaustive: weighted=1743565824 lv1_noncomm=72000 "
                  << "(|<u,a0>|=653,837,184,000=|A_15| verified) tw1+-=tw2+-=lv2_pure32=0\n";
    }
}

int main(int argc, char** argv) {
    auto t0 = std::chrono::steady_clock::now();
    bool full_mode = false;
    for (int i = 1; i < argc; ++i) {
        if (std::string(argv[i]) == "--full") full_mode = true;
    }
    verify_residual_schreier_and_cosets(full_mode);
    verify_universal_psl2();
    verify_higher_rank_simple_groups(full_mode);
    verify_infinite_perm_and_a15(full_mode);
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "\nALL G_TW2 RESIDUAL & SIMPLE-QUOTIENT CHECKS PASSED ("
              << (full_mode ? "--full" : "default") << ", " << std::fixed
              << std::setprecision(2) << el << "s).\n";
    return 0;
}
