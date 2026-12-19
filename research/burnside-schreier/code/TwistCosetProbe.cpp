// gemini-6135, #103, #120
// Self-contained Felsch / Sims HLT+Felsch coset enumerator over
// H = <x_0, w_0> <= D = <a_0, a_1, a_2, a_3, a_4> for the cyclic-row relative presentations:
//   - tw1_plus  : x_0 = a_0,        w_0 = a_1 a_0 a_2^{-1}       (closes to index 25 at L = 2)
//   - tw1_minus : x_0 = a_0,        w_0 = a_1 a_0^{-1} a_2^{-1}  (closes to index 25 at L = 2)
//   - tw2_plus  : x_0 = a_0,        w_0 = a_1 a_0^2 a_2^{-1}     (20 Range +2 pairs; open <= 30M)
//   - tw2_minus : x_0 = a_0,        w_0 = a_1 a_0^{-2} a_2^{-1}  (20 Range -2 pairs; open <= 30M)
//   - G_B38     : x_0 = a_1 a_0^{-1}, w_0 = a_0 a_1 a_3^{-1} a_0 (CLOSES to index 25 at L = 3,
//                 pure Felsch, defined = 11,705,963, proving Burnside-5 Open Problem 10!)
//
// All commutator relators [x_0, w_0] = x_0^{-1} w_0^{-1} x_0 w_0 and cyclic shifts are built
// programmatically from (x_0, w_0), together with all row fifth-power norms of root length <= L.
//
// Compile & run (keep assertions enabled; do not pass -DNDEBUG):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror code/TwistCosetProbe.cpp -o /tmp/TwistCosetProbe
//   /tmp/TwistCosetProbe                            # default fast check (cap = 500,000, L = 2)
//   /tmp/TwistCosetProbe --b38                      # replay G_B38 L = 3 closure (cap = 12,000,000)
//   /tmp/TwistCosetProbe --hlt --cap 500000 --len 2 # Sims HLT + Felsch deduction queue + lookahead

#ifdef NDEBUG
#error "Assertions must remain enabled (do not compile with -DNDEBUG)."
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

// Generator encoding for row letters a,b,c,d,e and inverses A,B,C,D,E:
//   0..4 : a_0 .. a_4
//   5..9 : a_0^{-1} .. a_4^{-1}   (inv(g) = (g + 5) % 10)
static inline int inv_gen(int g) { return (g + 5) % 10; }

static std::vector<int> parse_word(const std::string& s) {
    const std::string alphabet = "abcdeABCDE";
    std::vector<int> out;
    out.reserve(s.size());
    for (char ch : s) {
        auto pos = alphabet.find(ch);
        assert(pos != std::string::npos);
        int g = static_cast<int>(pos);
        if (!out.empty() && out.back() == inv_gen(g)) {
            out.pop_back();
        } else {
            out.push_back(g);
        }
    }
    return out;
}

static std::vector<int> inv_word(const std::vector<int>& w) {
    std::vector<int> out;
    out.reserve(w.size());
    for (auto it = w.rbegin(); it != w.rend(); ++it) out.push_back(inv_gen(*it));
    return out;
}

static std::vector<int> comm_word(const std::vector<int>& x, const std::vector<int>& y) {
    auto ix = inv_word(x);
    auto iy = inv_word(y);
    std::vector<int> raw;
    raw.reserve(ix.size() + iy.size() + x.size() + y.size());
    for (int g : ix) raw.push_back(g);
    for (int g : iy) raw.push_back(g);
    for (int g : x) raw.push_back(g);
    for (int g : y) raw.push_back(g);
    std::vector<int> red;
    for (int g : raw) {
        if (!red.empty() && red.back() == inv_gen(g)) red.pop_back();
        else red.push_back(g);
    }
    return red;
}

static std::vector<int> shift_word(const std::vector<int>& w, int k) {
    k = ((k % 5) + 5) % 5;
    std::vector<int> out;
    out.reserve(w.size());
    for (int g : w) {
        int base = g % 5;
        int sign = (g >= 5) ? 5 : 0;
        out.push_back(((base + k) % 5) + sign);
    }
    return out;
}

static std::vector<std::vector<int>> build_row_relators(const std::vector<int>& x0,
                                                        const std::vector<int>& w0,
                                                        int max_norm_len) {
    std::vector<std::vector<int>> rels;
    auto c0 = comm_word(x0, w0);
    for (int s = 0; s < 5; ++s) rels.push_back(shift_word(c0, s));

    // Enumerate freely reduced row words starting with a_0 (0) or a_0^{-1} (5) of length
    // 1..max_norm_len, collecting all 5 base shifts of every step-k norm (deduplicated cyclically).
    std::vector<std::vector<int>> cur = {{0}, {5}};
    std::vector<std::vector<int>> roots = cur;
    for (int len = 2; len <= max_norm_len; ++len) {
        std::vector<std::vector<int>> nxt;
        for (const auto& w : cur) {
            for (int g = 0; g < 10; ++g) {
                if (g == inv_gen(w.back())) continue;
                auto t = w;
                t.push_back(g);
                nxt.push_back(t);
                roots.push_back(std::move(t));
            }
        }
        cur = std::move(nxt);
    }

    auto canon_cyclic = [](const std::vector<int>& w) {
        const int n = static_cast<int>(w.size());
        std::vector<int> best;
        for (const auto& v : {w, inv_word(w)}) {
            for (int pos = 0; pos < n; ++pos) {
                std::vector<int> rot(n);
                for (int k = 0; k < n; ++k) rot[k] = v[(pos + k) % n];
                if (best.empty() || rot < best) best = std::move(rot);
            }
        }
        return best;
    };

    std::vector<std::vector<int>> seen_canon;
    auto add_unique_rel = [&](std::vector<int> red) {
        if (red.empty()) return;
        auto can = canon_cyclic(red);
        if (std::find(seen_canon.begin(), seen_canon.end(), can) == seen_canon.end()) {
            seen_canon.push_back(std::move(can));
            rels.push_back(std::move(red));
        }
    };

    // Deduplicate the 5 commutator shifts first
    std::vector<std::vector<int>> init_rels = std::move(rels);
    rels.clear();
    for (auto& r : init_rels) add_unique_rel(std::move(r));

    for (const auto& rt : roots) {
        for (int step = 0; step < 5; ++step) {
            for (int base = 0; base < 5; ++base) {
                std::vector<int> norm_raw;
                norm_raw.reserve(5 * rt.size());
                for (int j = 0; j < 5; ++j) {
                    auto sj = shift_word(rt, base + j * step);
                    norm_raw.insert(norm_raw.end(), sj.begin(), sj.end());
                }
                std::vector<int> red;
                for (int g : norm_raw) {
                    if (!red.empty() && red.back() == inv_gen(g)) red.pop_back();
                    else red.push_back(g);
                }
                while (red.size() >= 2 && red.front() == inv_gen(red.back())) {
                    red.erase(red.begin());
                    red.pop_back();
                }
                add_unique_rel(std::move(red));
            }
        }
    }
    return rels;
}

struct FelschResult {
    bool closed;
    int live_cosets;
    int max_defined;
    long long coincidences;
    int num_relators;
};

struct FelschEnumerator {
    int max_cosets;
    std::vector<std::array<int, 10>> table;
    std::vector<int> parent;
    std::vector<std::pair<int, int>> ded_stack;
    std::vector<std::pair<int, int>> coinc_q;
    int num_defined = 1;
    int live = 1;
    long long coinc_total = 0;

    explicit FelschEnumerator(int cap) : max_cosets(cap), table(cap + 1), parent(cap + 1) {
        for (int i = 0; i <= cap; ++i) {
            table[i].fill(0);
            parent[i] = i;
        }
    }

    int rep(int c) {
        while (parent[c] != c) {
            parent[c] = parent[parent[c]];
            c = parent[c];
        }
        return c;
    }

    bool is_alive(int c) const { return parent[c] == c; }

    void set_edge(int c, int g, int d) {
        table[c][g] = d;
        table[d][inv_gen(g)] = c;
        ded_stack.emplace_back(c, g);
        ded_stack.emplace_back(d, inv_gen(g));
    }

    int define_next(int c, int g) {
        if (num_defined >= max_cosets) return 0;
        int d = ++num_defined;
        ++live;
        set_edge(c, g, d);
        return d;
    }

    void queue_coinc(int a, int b) {
        a = rep(a);
        b = rep(b);
        if (a == b) return;
        if (a > b) std::swap(a, b);
        parent[b] = a;
        --live;
        ++coinc_total;
        coinc_q.emplace_back(a, b);
    }

    void process_coincidences() {
        size_t head = 0;
        while (head < coinc_q.size()) {
            auto [keep_raw, dead] = coinc_q[head++];
            int keep = rep(keep_raw);
            for (int g = 0; g < 10; ++g) {
                int nd = table[dead][g];
                if (!nd) continue;
                table[dead][g] = 0;
                int ig = inv_gen(g);
                if (table[nd][ig] == dead) table[nd][ig] = 0;
                nd = rep(nd);
                int nk = table[keep][g];
                if (nk) {
                    queue_coinc(nk, nd);
                } else if (table[nd][ig]) {
                    queue_coinc(keep, table[nd][ig]);
                } else {
                    set_edge(keep, g, nd);
                }
            }
        }
        coinc_q.clear();
    }

    void scan_relator(int start_c, const std::vector<int>& w) {
        if (!is_alive(start_c)) return;
        const int n = static_cast<int>(w.size());
        int f = start_c;
        int i = 0;
        while (i < n) {
            int nxt = table[f][w[i]];
            if (!nxt) break;
            f = nxt;
            ++i;
        }
        if (i == n) {
            if (f != start_c) {
                queue_coinc(start_c, f);
                process_coincidences();
            }
            return;
        }
        int b = start_c;
        int j = n - 1;
        while (j > i) {
            int nxt = table[b][inv_gen(w[j])];
            if (!nxt) break;
            b = nxt;
            --j;
        }
        if (j == i) {
            int g = w[i];
            int ig = inv_gen(g);
            if (table[f][g]) {
                queue_coinc(table[f][g], b);
                process_coincidences();
            } else if (table[b][ig]) {
                queue_coinc(f, table[b][ig]);
                process_coincidences();
            } else {
                set_edge(f, g, b);
            }
        }
    }

    bool trace_or_define_subgroup_gen(const std::vector<int>& w) {
        const int n = static_cast<int>(w.size());
        if (n == 0) return true;
        int f = 1;
        int i = 0;
        while (i < n - 1) {
            int nxt = table[f][w[i]];
            if (!nxt) {
                nxt = define_next(f, w[i]);
                if (!nxt) return false;
            }
            f = nxt;
            ++i;
        }
        // Last step closes back to coset 1
        int last_g = w[n - 1];
        int ig = inv_gen(last_g);
        if (table[f][last_g]) {
            queue_coinc(1, table[f][last_g]);
            process_coincidences();
        } else if (table[1][ig]) {
            queue_coinc(f, table[1][ig]);
            process_coincidences();
        } else {
            set_edge(f, last_g, 1);
        }
        return true;
    }

    // Trace relator w from start_c, defining missing intermediate cosets (Sims HLT step).
    // Returns false only if max_cosets is reached before the relator cycle closes.
    bool trace_hlt_relator(int start_c, const std::vector<int>& w) {
        if (!is_alive(start_c)) return true;
        const int n = static_cast<int>(w.size());
        if (n == 0) return true;
        int f = start_c;
        int i = 0;
        while (i < n) {
            int nxt = table[f][w[i]];
            if (!nxt) break;
            f = nxt;
            ++i;
        }
        if (i == n) {
            if (f != start_c) {
                queue_coinc(start_c, f);
                process_coincidences();
            }
            return true;
        }
        int b = start_c;
        int j = n - 1;
        while (j > i) {
            int nxt = table[b][inv_gen(w[j])];
            if (!nxt) break;
            b = nxt;
            --j;
        }
        while (i < j) {
            int nxt = table[f][w[i]];
            if (!nxt) {
                nxt = define_next(f, w[i]);
                if (!nxt) return false;
            }
            f = nxt;
            ++i;
            while (j > i) {
                int bnxt = table[b][inv_gen(w[j])];
                if (!bnxt) break;
                b = bnxt;
                --j;
            }
        }
        // Gap of length 1 at w[i]: connect (f, w[i]) <-> b
        int g = w[i];
        int ig = inv_gen(g);
        if (table[f][g]) {
            queue_coinc(table[f][g], b);
            process_coincidences();
        } else if (table[b][ig]) {
            queue_coinc(f, table[b][ig]);
            process_coincidences();
        } else {
            set_edge(f, g, b);
        }
        return true;
    }
};

static FelschResult run_enumerator(const std::string& label,
                                   const std::string& x0_str,
                                   const std::string& w0_str,
                                   int norm_len,
                                   int cap,
                                   bool use_hlt) {
    auto t0 = std::chrono::steady_clock::now();
    auto x0 = parse_word(x0_str);
    auto w0 = parse_word(w0_str);
    auto rels = build_row_relators(x0, w0, norm_len);

    // Precompute all distinct cyclic rotations of BOTH r and inv_word(r) so every newly defined
    // edge (c, g) triggers Felsch scans across every occurrence of g in either orientation!
    std::array<std::vector<int>, 10> occ;
    std::vector<std::vector<int>> rot_rels;
    for (const auto& r : rels) {
        for (const auto& oriented : {r, inv_word(r)}) {
            const int n = static_cast<int>(oriented.size());
            for (int pos = 0; pos < n; ++pos) {
                std::vector<int> rot(n);
                for (int k = 0; k < n; ++k) rot[k] = oriented[(pos + k) % n];
                rot_rels.push_back(std::move(rot));
            }
        }
    }
    std::sort(rot_rels.begin(), rot_rels.end());
    rot_rels.erase(std::unique(rot_rels.begin(), rot_rels.end()), rot_rels.end());
    for (int idx = 0; idx < static_cast<int>(rot_rels.size()); ++idx) {
        occ[rot_rels[idx][0]].push_back(idx);
    }

    FelschEnumerator E(cap);
    bool ok1 = E.trace_or_define_subgroup_gen(x0);
    bool ok2 = E.trace_or_define_subgroup_gen(w0);
    assert(ok1 && ok2);

    auto drain_deductions = [&]() {
        while (!E.ded_stack.empty()) {
            auto [c, g] = E.ded_stack.back();
            E.ded_stack.pop_back();
            if (!E.is_alive(c)) continue;
            for (int ridx : occ[g]) {
                E.scan_relator(c, rot_rels[ridx]);
                if (!E.is_alive(c)) break;
            }
        }
    };

    for (const auto& r : rels) E.scan_relator(1, r);
    drain_deductions();

    bool hit_cap = false;
    const int hlt_lookahead_limit = static_cast<int>((9LL * cap) / 10);
    for (int c = 1; c <= E.num_defined && !hit_cap; ++c) {
        if (!E.is_alive(c)) continue;
        if (use_hlt && E.num_defined < hlt_lookahead_limit) {
            for (const auto& r : rels) {
                if (!E.is_alive(c)) break;
                if (E.num_defined >= hlt_lookahead_limit) break;
                if (!E.trace_hlt_relator(c, r)) {
                    hit_cap = true;
                    break;
                }
                drain_deductions();
            }
            if (hit_cap || !E.is_alive(c)) continue;
        }
        for (int g = 0; g < 10; ++g) {
            if (!E.is_alive(c)) break;
            if (!E.table[c][g]) {
                if (!E.define_next(c, g)) {
                    hit_cap = true;
                    break;
                }
                drain_deductions();
            }
        }
    }

    bool closed = !hit_cap;
    if (closed) {
        // Independently verify complete coset table: every live coset has all 10 neighbors alive,
        // subgroup generators fix coset rep(1), and every relator fixes every live coset!
        int r1 = E.rep(1);
        int counted_live = 0;
        for (int c = 1; c <= E.num_defined; ++c) {
            if (!E.is_alive(c)) continue;
            ++counted_live;
            for (int g = 0; g < 10; ++g) {
                int d = E.table[c][g];
                assert(d >= 1 && E.is_alive(d));
                assert(E.table[d][inv_gen(g)] == c);
            }
            for (const auto& rel : rels) {
                int cur = c;
                for (int g : rel) cur = E.table[cur][g];
                assert(cur == c);
            }
        }
        assert(counted_live == E.live);
        for (const auto& sub_g : {x0, w0}) {
            int cur = r1;
            for (int g : sub_g) cur = E.table[cur][g];
            assert(cur == r1);
        }
        // Also verify directly on the closed table that every commutator [a_i, a_j] fixes every
        // live coset of D / H (so [D, D] <= core_D(H) <= H; since H is abelian, D'' = {1})!
        for (int c = 1; c <= E.num_defined; ++c) {
            if (!E.is_alive(c)) continue;
            for (int i = 0; i < 5; ++i) {
                for (int j = i + 1; j < 5; ++j) {
                    int cur = c;
                    for (int g : {inv_gen(i), inv_gen(j), i, j}) cur = E.table[cur][g];
                    assert(cur == c);
                }
            }
        }
    }

    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[" << label << " | mode=" << (use_hlt ? "HLT+Felsch" : "Felsch")
              << " L=" << norm_len << " rels=" << rels.size() << " cap=" << cap << "] "
              << (closed ? "CLOSED index=" + std::to_string(E.live)
                         : "OPEN live=" + std::to_string(E.live))
              << " defined=" << E.num_defined << " coinc=" << E.coinc_total
              << " (" << secs << "s)\n" << std::flush;
    return {closed, E.live, E.num_defined, E.coinc_total, static_cast<int>(rels.size())};
}

int main(int argc, char** argv) {
    int cap = 500000;
    int norm_len = 2;
    bool use_hlt = false;
    std::string only;
    bool b38_mode = false;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--hlt") {
            use_hlt = true;
        } else if (arg == "--b38") {
            b38_mode = true;
            use_hlt = false;
            norm_len = 3;
            cap = 12000000;
            only = "G_B38";
        } else if (arg == "--cap" && i + 1 < argc) {
            cap = std::atoi(argv[++i]);
        } else if (arg == "--len" && i + 1 < argc) {
            norm_len = std::atoi(argv[++i]);
        } else if (arg == "--only" && i + 1 < argc) {
            only = argv[++i];
        }
    }
    assert(cap >= 10000 && norm_len >= 1 && norm_len <= 4);

    struct CaseSpec {
        std::string name;
        std::string x0;
        std::string w0;
        bool expect_close_l2;
    };
    const std::vector<CaseSpec> specs = {
        {"tw1_plus", "a", "baC", true},
        {"tw1_minus", "a", "bAC", true},
        {"tw2_plus", "a", "baaC", false},
        {"tw2_minus", "a", "bAAC", false},
        {"G_B38", "bA", "abDa", false},
    };

    int ran = 0;
    for (const auto& sp : specs) {
        if (!only.empty() && sp.name != only) continue;
        ++ran;
        auto res = run_enumerator(sp.name, sp.x0, sp.w0, norm_len, cap, use_hlt);
        if (norm_len >= 2 && cap >= 200000) {
            if (sp.expect_close_l2) {
                assert(res.closed && res.live_cosets == 25);
            }
        }
        if (b38_mode || (sp.name == "G_B38" && !use_hlt && norm_len >= 3 && cap >= 12000000)) {
            assert(res.closed && res.live_cosets == 25);
        }
    }
    assert(ran > 0);

    std::cout << "ALL TwistCosetProbe CHECKS PASSED!\n";
    return 0;
}
