// GradedTowerAndCurvatureAudit.cpp — gemini-6135, #178, #183
// Reproducible C++17 verifier for the end-to-end syllable-graded 5-row tower, free-product
// curvature & piece-partition audit, uniform & harmonic radial expansion (eta_min, fwd_b1_min),
// Gromov 4-point hyperbolicity delta, ball-to-ball injectivity r_inj(B_{R-1} -> B_R), active
// step-norm small-cancellation overlap ratios, Model3125 6/7-relator F_5-homology checks, Stage-1a
// positive-triple closure, and global unpointed Havas-Sims Felsch finite-control collapse cascade.
//
// Compile (keep assertions enabled; never pass -DNDEBUG):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror code/GradedTowerAndCurvatureAudit.cpp -o GradedTowerAndCurvatureAudit
// Replay:
//   ./GradedTowerAndCurvatureAudit          # fast default mode (~20s, < 350 MB RAM)
//   ./GradedTowerAndCurvatureAudit --full   # deeper Round-6 syllable tower + 300k adj<=4 control audit
//   ./GradedTowerAndCurvatureAudit --big    # Round-7 S(5->6) (365,405 vertices) + 3M/1.8M control audit (>=32 GB RAM)
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <map>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

using Word = std::vector<int>;

struct Syl {
    int ch;  // 0..4
    int exp; // 1..4 (mod 5)
    bool operator==(const Syl& o) const { return ch == o.ch && exp == o.exp; }
    bool operator<(const Syl& o) const { return ch != o.ch ? ch < o.ch : exp < o.exp; }
};
using SylWord = std::vector<Syl>;

Syl inv_syl(Syl s) { return {s.ch, (5 - s.exp) % 5}; }

SylWord fp_reduce(const SylWord& w) {
    SylWord r;
    for (const auto& s : w) {
        if (s.exp % 5 == 0) continue;
        if (!r.empty() && r.back().ch == s.ch) {
            int ne = (r.back().exp + s.exp) % 5;
            if (ne == 0) r.pop_back();
            else r.back().exp = ne;
        } else {
            r.push_back({s.ch, ((s.exp % 5) + 5) % 5});
        }
    }
    return r;
}

SylWord cyc_fp_reduce(SylWord w) {
    w = fp_reduce(w);
    while (w.size() >= 2 && w.front().ch == w.back().ch) {
        int ne = (w.front().exp + w.back().exp) % 5;
        w.pop_back();
        if (ne == 0) w.erase(w.begin());
        else w.front().exp = ne;
    }
    return w;
}

SylWord rotate_syl(const SylWord& w, size_t r) {
    if (w.empty()) return {};
    SylWord out(w.size());
    for (size_t i = 0; i < w.size(); ++i) out[i] = w[(r + i) % w.size()];
    return out;
}

SylWord inv_sylword(const SylWord& w) {
    SylWord out(w.size());
    for (size_t i = 0; i < w.size(); ++i) out[i] = inv_syl(w[w.size() - 1 - i]);
    return out;
}

SylWord canonical_cyc_pm(const SylWord& w) {
    if (w.empty()) return {};
    SylWord best = w;
    SylWord wi = inv_sylword(w);
    for (size_t r = 0; r < w.size(); ++r) {
        SylWord a = rotate_syl(w, r);
        if (a < best) best = a;
        SylWord b = rotate_syl(wi, r);
        if (b < best) best = b;
    }
    return best;
}

void append_syl(Word& w, int ch, int exp) {
    exp = ((exp % 5) + 5) % 5;
    if (exp == 1) w.push_back(2 * ch);
    else if (exp == 2) { w.push_back(2 * ch); w.push_back(2 * ch); }
    else if (exp == 3) { w.push_back(2 * ch + 1); w.push_back(2 * ch + 1); }
    else if (exp == 4) w.push_back(2 * ch + 1);
}

int shift10(int g, int s) {
    int ch = g / 2, inv = g & 1;
    return (((ch + (s % 5) + 5) % 5) * 2) + inv;
}

Word shift_word10(const Word& w, int s) {
    Word r(w.size());
    for (size_t i = 0; i < w.size(); ++i) r[i] = shift10(w[i], s);
    return r;
}

Word inv_word(const Word& w) {
    Word r(w.size());
    for (size_t i = 0; i < w.size(); ++i) r[i] = w[w.size() - 1 - i] ^ 1;
    return r;
}

Word free_reduce(const Word& w) {
    Word r;
    for (int g : w) {
        if (!r.empty() && (r.back() ^ 1) == g) r.pop_back();
        else r.push_back(g);
    }
    return r;
}

SylWord word_to_syl(const Word& w) {
    SylWord r;
    for (int g : w) {
        int ch = g / 2;
        int e = (g & 1) ? 4 : 1;
        if (!r.empty() && r.back().ch == ch) {
            int ne = (r.back().exp + e) % 5;
            if (ne == 0) r.pop_back();
            else r.back().exp = ne;
        } else {
            r.push_back({ch, e});
        }
    }
    return cyc_fp_reduce(r);
}

int max_shared_exact_syl(const SylWord& A, const SylWord& B) {
    int best = 0;
    size_t na = A.size(), nb = B.size();
    size_t lim = std::min(na, nb);
    for (int inv_flag = 0; inv_flag < 2; ++inv_flag) {
        SylWord B2 = inv_flag ? inv_sylword(B) : B;
        for (size_t i = 0; i < na; ++i) {
            for (size_t j = 0; j < nb; ++j) {
                int len = 0;
                while (len < static_cast<int>(lim) &&
                       A[(i + static_cast<size_t>(len)) % na] ==
                           B2[(j + static_cast<size_t>(len)) % nb]) {
                    ++len;
                }
                if (len > best) best = len;
            }
        }
    }
    return best;
}

// ============================================================================
// PART 1: Free-Product Piece Table, Octagon Fusion, & Piece-Partition DP
// ============================================================================
void run_part1_base_curvature_audit() {
    std::cout << "=== PART 1: Base Complex R_hat_1 Piece Table & Partition Audit ===\n";
    struct CellType {
        std::string name;
        bool is_R;
        int p1;
        int p2;
        SylWord syls;
    };
    std::vector<CellType> cells;
    for (int s = 1; s <= 4; ++s) {
        SylWord pos;
        for (int j = 0; j < 5; ++j) pos.push_back({(j * s) % 5, 1});
        cells.push_back({"R_" + std::to_string(s) + "+", true, s, +1, pos});
        cells.push_back({"R_" + std::to_string(s) + "-", true, s, -1, inv_sylword(pos)});
    }
    for (int i = 0; i < 5; ++i) {
        for (int alpha = 1; alpha <= 4; ++alpha) {
            SylWord tw = {
                {i, (5 - alpha) % 5}, {(i + 2) % 5, 1}, {i, 3}, {(i + 1) % 5, 4},
                {i, alpha}, {(i + 1) % 5, 1}, {i, 2}, {(i + 2) % 5, 4}
            };
            cells.push_back({"T_" + std::to_string(i) + "^(" + std::to_string(alpha) + ")",
                             false, i, alpha, tw});
        }
    }
    const int NC = static_cast<int>(cells.size());
    assert(NC == 28);

    std::set<SylWord> single_cells;
    for (const auto& c : cells) {
        for (size_t r = 0; r < c.syls.size(); ++r) single_cells.insert(rotate_syl(c.syls, r));
    }
    // Verify inverse closure of the 20 T_i^(alpha) octagons!
    for (int c = 8; c < NC; ++c) {
        assert(single_cells.count(cyc_fp_reduce(inv_sylword(cells[static_cast<size_t>(c)].syls))) == 1);
    }

    auto is_zero_or_one_cell = [&](const SylWord& w) -> bool {
        SylWord cr = cyc_fp_reduce(w);
        return cr.empty() || single_cells.count(cr) > 0;
    };

    int max_RR_exact = 0, max_TR_exact = 0, max_TR_fac = 0;
    int max_TTdiff_exact = 0, max_TTdiff_fac = 0;
    int max_TTsame_irred_exact = 0, max_TTsame_irred_fac = 0;
    int absorbed_same_i = 0;

    for (int c1 = 0; c1 < NC; ++c1) {
        const auto& W1 = cells[static_cast<size_t>(c1)].syls;
        size_t k1 = W1.size();
        for (size_t r1 = 0; r1 < k1; ++r1) {
            SylWord rot1 = rotate_syl(W1, r1);
            for (int c2 = 0; c2 < NC; ++c2) {
                const auto& W2 = cells[static_cast<size_t>(c2)].syls;
                size_t k2 = W2.size();
                for (size_t r2 = 0; r2 < k2; ++r2) {
                    SylWord rot2_inv = inv_sylword(rotate_syl(W2, r2));
                    if (rot1[0].ch != rot2_inv[0].ch) continue;
                    SylWord comb;
                    for (size_t x = 1; x < k1; ++x) comb.push_back(rot1[x]);
                    comb.push_back(rot1[0]);
                    comb.push_back(inv_syl(rot2_inv[0]));
                    for (size_t x = k2 - 1; x >= 1; --x) comb.push_back(inv_syl(rot2_inv[x]));
                    if (is_zero_or_one_cell(comb)) {
                        if (!cells[static_cast<size_t>(c1)].is_R &&
                            !cells[static_cast<size_t>(c2)].is_R &&
                            cells[static_cast<size_t>(c1)].p1 == cells[static_cast<size_t>(c2)].p1) {
                            ++absorbed_same_i;
                        }
                        continue;
                    }
                    int el = 0, fl = 0;
                    int lim = static_cast<int>(std::min(k1, k2));
                    while (el < lim &&
                           rot1[static_cast<size_t>(el)] == rot2_inv[static_cast<size_t>(el)]) ++el;
                    while (fl < lim &&
                           rot1[static_cast<size_t>(fl)].ch == rot2_inv[static_cast<size_t>(fl)].ch) ++fl;
                    bool R1 = cells[static_cast<size_t>(c1)].is_R;
                    bool R2 = cells[static_cast<size_t>(c2)].is_R;
                    if (R1 && R2) max_RR_exact = std::max(max_RR_exact, el);
                    else if (R1 != R2) {
                        max_TR_exact = std::max(max_TR_exact, el);
                        max_TR_fac = std::max(max_TR_fac, fl);
                    } else if (cells[static_cast<size_t>(c1)].p1 != cells[static_cast<size_t>(c2)].p1) {
                        max_TTdiff_exact = std::max(max_TTdiff_exact, el);
                        max_TTdiff_fac = std::max(max_TTdiff_fac, fl);
                    } else {
                        max_TTsame_irred_exact = std::max(max_TTsame_irred_exact, el);
                        max_TTsame_irred_fac = std::max(max_TTsame_irred_fac, fl);
                    }
                }
            }
        }
    }
    std::cout << "  Irreducible pieces: RR_exact=" << max_RR_exact
              << ", TR=(exact:" << max_TR_exact << ",fac:" << max_TR_fac << ")"
              << ", TT_diff=(exact:" << max_TTdiff_exact << ",fac:" << max_TTdiff_fac << ")"
              << ", TT_same_irred=(exact:" << max_TTsame_irred_exact << ",fac:" << max_TTsame_irred_fac << ")"
              << " [absorbed_same_i=" << absorbed_same_i << "]\n";
    assert(max_RR_exact == 1);
    assert(max_TR_exact == 2 && max_TR_fac == 2);
    assert(max_TTdiff_exact == 1 && max_TTdiff_fac == 1);
    assert(max_TTsame_irred_exact == 1 && max_TTsame_irred_fac == 3);
    assert(absorbed_same_i == 640);

    // Exact cyclic piece-partition DP on representative cells R_1+, T_0^(1), T_0^(2)
    auto compute_pmin = [&](int c1, bool pure_same_family) -> int {
        const auto& W1 = cells[static_cast<size_t>(c1)].syls;
        int k1 = static_cast<int>(W1.size()), H1 = 2 * k1;
        std::set<std::pair<int, int>> pieces;
        for (int c2 = 0; c2 < NC; ++c2) {
            if (pure_same_family && cells[static_cast<size_t>(c1)].is_R != cells[static_cast<size_t>(c2)].is_R) {
                continue;
            }
            SylWord W2_inv = inv_sylword(cells[static_cast<size_t>(c2)].syls);
            int k2 = static_cast<int>(W2_inv.size()), H2 = 2 * k2;
            for (int s1 = 0; s1 < H1; ++s1) {
                for (int s2 = 0; s2 < H2; ++s2) {
                    if ((s1 & 1) != (s2 & 1)) continue;
                    int j1_0 = s1 / 2, j2_0 = s2 / 2;
                    if (W1[static_cast<size_t>(j1_0)].ch != W2_inv[static_cast<size_t>(j2_0)].ch) continue;
                    SylWord comb;
                    for (int t = 1; t < k1; ++t) comb.push_back(W1[static_cast<size_t>((j1_0 + t) % k1)]);
                    comb.push_back(W1[static_cast<size_t>(j1_0)]);
                    comb.push_back(inv_syl(W2_inv[static_cast<size_t>(j2_0)]));
                    for (int t = k2 - 1; t >= 1; --t) comb.push_back(inv_syl(W2_inv[static_cast<size_t>((j2_0 + t) % k2)]));
                    if (is_zero_or_one_cell(comb)) continue;
                    for (int len = 1; len <= std::min(H1, H2); ++len) {
                        int h1 = (s1 + len - 1) % H1, h2 = (s2 + len - 1) % H2;
                        if (W1[static_cast<size_t>(h1 / 2)].ch != W2_inv[static_cast<size_t>(h2 / 2)].ch) break;
                        if (len >= 2 && (h1 & 1) == 1 &&
                            W1[static_cast<size_t>(h1 / 2)].exp != W2_inv[static_cast<size_t>(h2 / 2)].exp) break;
                        pieces.insert({s1, len});
                    }
                }
            }
        }
        int best = 999;
        for (int s0 = 0; s0 < H1; ++s0) {
            std::vector<int> dp(static_cast<size_t>(H1 + 1), 999);
            dp[0] = 0;
            for (int pos = 0; pos < H1; ++pos) {
                if (dp[static_cast<size_t>(pos)] >= 999) continue;
                int he = (s0 + pos) % H1;
                for (int len = 1; pos + len <= H1; ++len) {
                    if (pieces.count({he, len})) {
                        dp[static_cast<size_t>(pos + len)] =
                            std::min(dp[static_cast<size_t>(pos + len)], dp[static_cast<size_t>(pos)] + 1);
                    }
                }
            }
            best = std::min(best, dp[static_cast<size_t>(H1)]);
        }
        return best;
    };

    int p_R_all = compute_pmin(0, false), p_R_pure = compute_pmin(0, true);
    int p_T1_all = compute_pmin(8, false), p_T1_pure = compute_pmin(8, true);
    int p_T2_all = compute_pmin(9, false), p_T2_pure = compute_pmin(9, true);
    std::cout << "  Piece degrees on Delta_max: p_min(R_1+)=" << p_R_all << " (pure-R=" << p_R_pure << "), "
              << "p_min(T_0^(1))=" << p_T1_all << " (pure-T=" << p_T1_pure << "), "
              << "p_min(T_0^(2))=" << p_T2_all << " (pure-T=" << p_T2_pure << ")\n";
    assert(p_R_all == 3 && p_R_pure == 5);
    assert(p_T1_all == 5 && p_T1_pure == 7);
    assert(p_T2_all == 6 && p_T2_pure == 6);
}

// ============================================================================
// Row Coset Graph Builder
// ============================================================================
struct RowTbl {
    std::vector<uint32_t> parent;
    std::array<std::vector<uint32_t>, 10> next;
    std::vector<std::pair<uint32_t, uint32_t>> mrg_q;
    explicit RowTbl(size_t n) {
        parent.reserve(n); parent.push_back(0); parent.push_back(1);
        for (int g = 0; g < 10; ++g) {
            next[static_cast<size_t>(g)].reserve(n);
            next[static_cast<size_t>(g)].push_back(0);
            next[static_cast<size_t>(g)].push_back(0);
        }
    }
    uint32_t find(uint32_t x) {
        uint32_t r = x;
        while (parent[r] != r) r = parent[r];
        while (parent[x] != r) { uint32_t p = parent[x]; parent[x] = r; x = p; }
        return r;
    }
    uint32_t alloc_node() {
        uint32_t id = static_cast<uint32_t>(parent.size());
        parent.push_back(id);
        for (int g = 0; g < 10; ++g) next[static_cast<size_t>(g)].push_back(0);
        return id;
    }
    void process_merges() {
        while (!mrg_q.empty()) {
            auto [u0, v0] = mrg_q.back(); mrg_q.pop_back();
            uint32_t u = find(u0), v = find(v0);
            if (u == v) continue;
            if (u > v) std::swap(u, v);
            parent[v] = u;
            for (int g = 0; g < 10; ++g) {
                uint32_t tv = next[static_cast<size_t>(g)][v];
                if (!tv) continue;
                next[static_cast<size_t>(g)][v] = 0;
                uint32_t t = find(tv);
                if (next[static_cast<size_t>(g ^ 1)][t] == v) next[static_cast<size_t>(g ^ 1)][t] = 0;
                uint32_t tu = next[static_cast<size_t>(g)][u];
                if (tu) mrg_q.emplace_back(find(tu), t);
                else {
                    uint32_t tinv = next[static_cast<size_t>(g ^ 1)][t];
                    if (tinv) mrg_q.emplace_back(u, find(tinv));
                    else { next[static_cast<size_t>(g)][u] = t; next[static_cast<size_t>(g ^ 1)][t] = u; }
                }
            }
        }
    }
    void link_edge(uint32_t u, int g, uint32_t v) {
        u = find(u); v = find(v);
        uint32_t eu = next[static_cast<size_t>(g)][u];
        if (eu) { mrg_q.emplace_back(find(eu), v); process_merges(); return; }
        uint32_t ev = next[static_cast<size_t>(g ^ 1)][v];
        if (ev) { mrg_q.emplace_back(u, find(ev)); process_merges(); return; }
        next[static_cast<size_t>(g)][u] = v; next[static_cast<size_t>(g ^ 1)][v] = u;
    }
    uint32_t step_or_create(uint32_t u, int g) {
        u = find(u);
        uint32_t v = next[static_cast<size_t>(g)][u];
        if (v) return find(v);
        uint32_t nv = alloc_node();
        link_edge(u, g, nv);
        return find(nv);
    }
    void trace_loop(uint32_t start, const Word& w) {
        if (w.empty()) return;
        uint32_t f = find(start);
        size_t i = 0, j = w.size();
        while (i < j) {
            uint32_t nxt = next[static_cast<size_t>(w[i])][f];
            if (!nxt) break;
            f = find(nxt); ++i;
        }
        if (i == j) {
            if (f != find(start)) { mrg_q.emplace_back(f, find(start)); process_merges(); }
            return;
        }
        uint32_t b = find(start);
        while (j > i + 1) {
            uint32_t prv = next[static_cast<size_t>(w[j - 1] ^ 1)][b];
            if (!prv) break;
            b = find(prv); --j;
        }
        while (i + 1 < j) { f = step_or_create(f, w[i]); ++i; }
        link_edge(f, w[i], b);
    }
    uint32_t try_walk(uint32_t start, const Word& w) {
        uint32_t cur = find(start);
        for (int g : w) {
            uint32_t nxt = next[static_cast<size_t>(g)][cur];
            if (!nxt) return 0;
            cur = find(nxt);
        }
        return cur;
    }
};

Word make_wk_word(int k_offset) {
    Word wk = {2};
    if (k_offset == 1) wk.push_back(0);
    else if (k_offset == -1) wk.push_back(1);
    else if (k_offset == 2) { wk.push_back(0); wk.push_back(0); }
    else if (k_offset == -2) { wk.push_back(1); wk.push_back(1); }
    else assert(false);
    wk.push_back(5);
    return wk;
}

std::vector<Word> make_tw_rots(const Word& wk) {
    Word wk_inv = inv_word(wk);
    Word tw0 = {1};
    tw0.insert(tw0.end(), wk_inv.begin(), wk_inv.end());
    tw0.push_back(0);
    tw0.insert(tw0.end(), wk.begin(), wk.end());
    tw0 = free_reduce(tw0);
    std::vector<Word> tw_rots;
    for (int s = 0; s < 5; ++s) {
        Word tws = shift_word10(tw0, s);
        for (size_t rot = 0; rot < tws.size(); ++rot) {
            Word cyc;
            for (size_t j = 0; j < tws.size(); ++j) cyc.push_back(tws[(rot + j) % tws.size()]);
            tw_rots.push_back(std::move(cyc));
        }
    }
    return tw_rots;
}

// ============================================================================
// PART 2: Syllable-Graded Tower Stabilization, Radial Bounds, & Gromov Delta
// ============================================================================
void run_part2_syllable_tower_and_radial_audit(bool full_mode) {
    const int max_round = full_mode ? 6 : 5;
    std::cout << "\n=== PART 2: Syllable-Graded Tower D_syl^(1..3), Radial Bounds, & Gromov Delta (Rounds 1.."
              << max_round << ") ===\n";

    Word wk = make_wk_word(2);
    auto tw_rots = make_tw_rots(wk);

    std::vector<std::pair<int, Word>> syl_norms;
    {
        std::vector<std::pair<int, int>> cur;
        auto gen_syl = [&](auto& self) -> void {
            if (!cur.empty()) {
                int m = static_cast<int>(cur.size());
                Word r;
                for (auto [ch, e] : cur) append_syl(r, ch, e);
                for (int s = 0; s < 5; ++s) {
                    Word nr;
                    for (int j = 0; j < 5; ++j) {
                        Word rs = shift_word10(r, j * s);
                        nr.insert(nr.end(), rs.begin(), rs.end());
                    }
                    nr = free_reduce(nr);
                    if (!nr.empty()) syl_norms.push_back({m, std::move(nr)});
                }
            }
            if (cur.size() == 3) return;
            for (int ch = 0; ch < 5; ++ch) {
                if (!cur.empty() && cur.back().first == ch) continue;
                for (int e = 1; e <= 4; ++e) {
                    cur.push_back({ch, e});
                    self(self);
                    cur.pop_back();
                }
            }
        };
        gen_syl(gen_syl);
    }

    for (int max_m = 1; max_m <= 3; ++max_m) {
        RowTbl T(full_mode ? 55000000ULL : 7000000ULL);
        T.trace_loop(1, {0});
        T.trace_loop(1, wk);
        for (int round = 1; round <= max_round; ++round) {
            uint32_t root = T.find(1);
            std::vector<int> dist(T.parent.size(), -1);
            std::vector<uint32_t> bfs = {root};
            dist[root] = 0;
            for (size_t qi = 0; qi < bfs.size(); ++qi) {
                uint32_t v = bfs[qi];
                if (dist[v] >= round - 1) continue;
                for (int g = 0; g < 10; ++g) {
                    uint32_t nv = T.next[static_cast<size_t>(g)][v];
                    if (nv) {
                        nv = T.find(nv);
                        if (dist[nv] == -1) { dist[nv] = dist[v] + 1; bfs.push_back(nv); }
                    }
                }
            }
            for (uint32_t v : bfs) {
                int d = dist[v];
                for (const auto& tw : tw_rots) T.trace_loop(T.find(v), tw);
                int cap = std::min(max_m, std::max(1, round - d));
                for (const auto& pr : syl_norms) {
                    if (pr.first <= cap) T.trace_loop(T.find(v), pr.second);
                }
            }
        }

        uint32_t root = T.find(1);
        std::vector<int> id_map(T.parent.size(), -1);
        std::vector<uint32_t> nodes = {root};
        std::vector<int> dist = {0};
        id_map[root] = 0;
        std::array<int, 7> bsz{};
        for (size_t qi = 0; qi < nodes.size(); ++qi) {
            uint32_t v = nodes[qi];
            int dv = dist[qi];
            for (int r = dv; r <= max_round; ++r) bsz[static_cast<size_t>(r)] += 1;
            if (dv >= max_round) continue;
            for (int g = 0; g < 10; ++g) {
                uint32_t nv = T.next[static_cast<size_t>(g)][v];
                assert(nv != 0);
                nv = T.find(nv);
                if (id_map[nv] == -1) {
                    id_map[nv] = static_cast<int>(nodes.size());
                    nodes.push_back(nv);
                    dist.push_back(dv + 1);
                }
            }
        }
        // Verify radius-2 separation 1 * Ba != 1 * B!
        uint32_t v_B = T.find(T.next[3][root]);
        uint32_t v_Ba = T.find(T.next[0][v_B]);
        assert(v_Ba != v_B);

        // Compute uniform (b_max, f_min) on S(1 .. max_round - 1)
        int global_b_max = 0, global_f_min = 10;
        int V_inner = bsz[static_cast<size_t>(max_round - 1)];
        int V_outer = bsz[static_cast<size_t>(max_round)];
        std::vector<std::array<int, 10>> adj(static_cast<size_t>(V_outer));
        for (int i = 0; i < V_outer; ++i) {
            uint32_t v = nodes[static_cast<size_t>(i)];
            for (int g = 0; g < 10; ++g) {
                uint32_t nv = T.next[static_cast<size_t>(g)][v];
                adj[static_cast<size_t>(i)][static_cast<size_t>(g)] = nv ? id_map[T.find(nv)] : -1;
            }
        }
        for (int i = 0; i < V_inner; ++i) {
            int r = dist[static_cast<size_t>(i)];
            if (r < 1) continue;
            int bk = 0, fw = 0;
            for (int g = 0; g < 10; ++g) {
                int j = adj[static_cast<size_t>(i)][static_cast<size_t>(g)];
                assert(j >= 0);
                int dj = dist[static_cast<size_t>(j)];
                if (dj == r - 1) ++bk;
                else if (dj == r + 1) ++fw;
                else assert(dj == r);
            }
            global_b_max = std::max(global_b_max, bk);
            global_f_min = std::min(global_f_min, fw);
        }

        std::cout << "  D_syl^(" << max_m << "): |B(0..4)|=("
                  << bsz[0] << "," << bsz[1] << "," << bsz[2] << "," << bsz[3] << "," << bsz[4] << ")";
        if (full_mode) std::cout << " |B(5)|=" << bsz[5] << " |B(6)|=" << bsz[6];
        std::cout << " | uniform S(1.." << (max_round - 1) << "): b_max=" << global_b_max
                  << ", f_min=" << global_f_min << "\n";

        assert(bsz[0] == 1 && bsz[1] == 9 && bsz[2] == 76 && bsz[3] == 640 && bsz[4] == 5325);
        if (full_mode && max_m == 1) assert(bsz[5] == 44310);
        if (full_mode && max_m >= 2) assert(bsz[5] == 44131);
        assert(global_b_max == 2 && global_f_min == 6);

        // On max_m == 3, verify exact rooted Gromov 4-point delta on B(3) (640 vertices)!
        if (max_m == 3) {
            const int V3 = bsz[3];
            std::vector<std::vector<uint8_t>> dmat(static_cast<size_t>(V3),
                                                   std::vector<uint8_t>(static_cast<size_t>(V3), 255));
            std::vector<int> q(static_cast<size_t>(V_outer));
            for (int src = 0; src < V3; ++src) {
                std::vector<uint8_t> d_all(static_cast<size_t>(V_outer), 255);
                int head = 0, tail = 0;
                d_all[static_cast<size_t>(src)] = 0;
                q[static_cast<size_t>(tail++)] = src;
                while (head < tail) {
                    int u = q[static_cast<size_t>(head++)];
                    uint8_t du = d_all[static_cast<size_t>(u)];
                    if (u < V3) dmat[static_cast<size_t>(src)][static_cast<size_t>(u)] = du;
                    if (du >= 8) continue;
                    for (int g = 0; g < 10; ++g) {
                        int w = adj[static_cast<size_t>(u)][static_cast<size_t>(g)];
                        if (w >= 0 && d_all[static_cast<size_t>(w)] == 255) {
                            d_all[static_cast<size_t>(w)] = static_cast<uint8_t>(du + 1);
                            q[static_cast<size_t>(tail++)] = w;
                        }
                    }
                }
            }
            int max_2delta = 0;
            for (int x = 0; x < V3; ++x) {
                for (int y = x; y < V3; ++y) {
                    int dxy = dmat[static_cast<size_t>(x)][static_cast<size_t>(y)];
                    int d0x = dmat[0][static_cast<size_t>(x)], d0y = dmat[0][static_cast<size_t>(y)];
                    for (int z = y; z < V3; ++z) {
                        int s1 = d0x + dmat[static_cast<size_t>(y)][static_cast<size_t>(z)];
                        int s2 = d0y + dmat[static_cast<size_t>(x)][static_cast<size_t>(z)];
                        int s3 = dmat[0][static_cast<size_t>(z)] + dxy;
                        int mx = std::max({s1, s2, s3});
                        int mn = std::min({s1, s2, s3});
                        int md = s1 + s2 + s3 - mx - mn;
                        max_2delta = std::max(max_2delta, mx - md);
                    }
                }
            }
            std::cout << "  Exact rooted Gromov 4-point delta on B(3) (640 vertices) = "
                      << std::fixed << std::setprecision(3) << (0.5 * max_2delta) << "\n";
            assert(max_2delta == 3); // delta = 1.500
        }
    }
}

// ============================================================================
// PART 3: Contrastive Ball-Injectivity (tw1+- collapse vs tw2+- core) & Overlaps
// ============================================================================
void run_part3_injectivity_and_overlaps(bool full_mode) {
    const int max_round = full_mode ? 6 : 5;
    std::cout << "\n=== PART 3: Ball-to-Ball Injectivity r_inj (tw1+- vs tw2+-) & Active Overlap Ratios ===\n";

    std::vector<Word> roots_by_L[5];
    {
        Word cur;
        auto gen10 = [&](auto& self) -> void {
            if (!cur.empty()) roots_by_L[cur.size()].push_back(cur);
            if (cur.size() == 4) return;
            for (int g = 0; g < 10; ++g) {
                if (!cur.empty() && (cur.back() ^ 1) == g) continue;
                size_t m = cur.size();
                if (m >= 2 && cur[m - 1] == g && cur[m - 2] == g) continue;
                cur.push_back(g); self(self); cur.pop_back();
            }
        };
        gen10(gen10);
    }
    std::vector<std::pair<int, Word>> norm_rels;
    for (int L = 1; L <= 4; ++L) {
        for (const auto& r : roots_by_L[L]) {
            for (int s = 0; s < 5; ++s) {
                Word nr;
                for (int j = 0; j < 5; ++j) {
                    Word rs = shift_word10(r, j * s);
                    nr.insert(nr.end(), rs.begin(), rs.end());
                }
                nr = free_reduce(nr);
                if (!nr.empty()) norm_rels.push_back({L, std::move(nr)});
            }
        }
    }

    for (int k_off : {1, -1, 2, -2}) {
        Word wk = make_wk_word(k_off);
        auto tw_rots = make_tw_rots(wk);
        RowTbl T((std::abs(k_off) == 2 && full_mode) ? 62000000ULL : 8000000ULL);
        T.trace_loop(1, {0});
        T.trace_loop(1, wk);
        std::vector<uint32_t> prev_ball;
        std::vector<int> prev_dist;
        std::vector<int> r_injs;

        int r_lim = (std::abs(k_off) == 1) ? 5 : max_round;
        int final_ball_sz = 0;
        for (int round = 1; round <= r_lim; ++round) {
            uint32_t root = T.find(1);
            std::vector<int> dist(T.parent.size(), -1);
            std::vector<uint32_t> bfs = {root};
            dist[root] = 0;
            for (size_t qi = 0; qi < bfs.size(); ++qi) {
                uint32_t v = bfs[qi];
                if (dist[v] >= round - 1) continue;
                for (int g = 0; g < 10; ++g) {
                    uint32_t nv = T.next[static_cast<size_t>(g)][v];
                    if (nv) {
                        nv = T.find(nv);
                        if (dist[nv] == -1) { dist[nv] = dist[v] + 1; bfs.push_back(nv); }
                    }
                }
            }
            for (uint32_t v : bfs) {
                int d = dist[v];
                for (const auto& tw : tw_rots) T.trace_loop(T.find(v), tw);
                int cap = std::min(4, std::max(1, round - d));
                for (const auto& pr : norm_rels) {
                    if (pr.first <= cap) T.trace_loop(T.find(v), pr.second);
                }
            }

            if (round >= 3 && !prev_ball.empty()) {
                std::set<uint32_t> seen;
                int max_inj = round;
                for (size_t i = 0; i < prev_ball.size(); ++i) {
                    uint32_t rep = T.find(prev_ball[i]);
                    if (!seen.insert(rep).second) {
                        max_inj = std::min(max_inj, prev_dist[i] - 1);
                    }
                }
                r_injs.push_back(max_inj);
            }

            // Snapshot complete ball + boundary sphere B_round(0 .. round + 1)
            root = T.find(1);
            prev_ball = {root};
            prev_dist = {0};
            std::set<uint32_t> vis = {root};
            for (size_t qi = 0; qi < prev_ball.size(); ++qi) {
                uint32_t v = prev_ball[qi];
                int dv = prev_dist[qi];
                if (dv >= round + 1) continue;
                for (int g = 0; g < 10; ++g) {
                    uint32_t nv = T.next[static_cast<size_t>(g)][v];
                    if (nv) {
                        nv = T.find(nv);
                        if (vis.insert(nv).second) {
                            prev_ball.push_back(nv);
                            prev_dist.push_back(dv + 1);
                        }
                    }
                }
            }
            final_ball_sz = static_cast<int>(prev_ball.size());
        }

        std::cout << "  k=" << std::setw(2) << k_off << ": r_inj(R=3.." << r_lim << ") = [";
        for (size_t i = 0; i < r_injs.size(); ++i) {
            if (i) std::cout << ", ";
            std::cout << r_injs[i];
        }
        std::cout << "], final |B_" << r_lim << "| = " << final_ball_sz << "\n";

        if (std::abs(k_off) == 1) {
            assert(final_ball_sz == 25); // Collapses completely to Model3125 / <a_0, w_0>!
        } else if (k_off == 2) {
            assert(r_injs[0] == 3 && r_injs[1] == 4 && r_injs[2] == 5);
            if (full_mode) assert(r_injs[3] == 6);
        } else if (k_off == -2) {
            assert(r_injs[0] == 3 && r_injs[1] == 4 && r_injs[2] == 5);
            if (full_mode) assert(r_injs[3] == 5);
        }
    }

    // Verify exact pairwise overlap ratio 0.2000 = 1/5 among active 10-syllable L=2 and L=3 step-norms!
    for (int L = 2; L <= 3; ++L) {
        std::set<SylWord> classes;
        for (const auto& r : roots_by_L[L]) {
            for (int s = 0; s < 5; ++s) {
                Word nr;
                for (int j = 0; j < 5; ++j) {
                    Word rs = shift_word10(r, j * s);
                    nr.insert(nr.end(), rs.begin(), rs.end());
                }
                SylWord sw = word_to_syl(nr);
                if (static_cast<int>(sw.size()) < 5 * L) continue; // primitive L-syllable period
                classes.insert(canonical_cyc_pm(sw));
            }
        }
        std::vector<SylWord> vec(classes.begin(), classes.end());
        int max_p = 0;
        double max_rat = 0.0;
        for (size_t i = 0; i < vec.size(); ++i) {
            for (size_t j = i + 1; j < vec.size(); ++j) {
                int p = max_shared_exact_syl(vec[i], vec[j]);
                max_p = std::max(max_p, p);
                max_rat = std::max(max_rat, double(p) / double(5 * L));
            }
        }
        std::cout << "  Primitive " << (5 * L) << "-syllable L=" << L << " classes (" << vec.size()
                  << " classes): max_pairwise_syl = " << max_p
                  << ", max_ratio = " << std::fixed << std::setprecision(4) << max_rat << "\n";
        assert(max_p == L); // Exact 1-period overlap L / (5L) = 1/5 = 0.2000!
    }
}

// ============================================================================
// PART 4: Model3125 6-Relator & 7-Relator Central-Cover F_5-Homology Check
// ============================================================================
struct M3125 {
    std::array<int, 5> v;
    int s;
    bool operator==(const M3125& o) const { return v == o.v && s == o.s; }
    bool operator<(const M3125& o) const { return s != o.s ? s < o.s : v < o.v; }
};

M3125 m_one() { return {{0, 0, 0, 0, 0}, 0}; }
M3125 m_mul(const M3125& x, const M3125& y) {
    M3125 r{};
    for (int i = 0; i < 5; ++i) r.v[static_cast<size_t>(i)] = (x.v[static_cast<size_t>(i)] + y.v[static_cast<size_t>((i + x.s) % 5)]) % 5;
    r.s = (x.s + y.s) % 5;
    return r;
}
M3125 m_inv(const M3125& x) {
    M3125 r{};
    int ns = (5 - x.s) % 5;
    for (int i = 0; i < 5; ++i) r.v[static_cast<size_t>(i)] = (5 - x.v[static_cast<size_t>((i + ns) % 5)]) % 5;
    r.s = ns;
    return r;
}

void run_part4_model3125_cover_homology() {
    std::cout << "\n=== PART 4: Model3125 6-Relator / 7-Relator vs Exponent-5 F_5-Homology ===\n";
    // Generators on F(u, a): 0=u, 1=U, 2=a, 3=A
    M3125 g_u = {{0, 0, 0, 0, 0}, 1};
    M3125 g_a = {{1, 4, 0, 0, 0}, 0};
    std::array<M3125, 4> gens = {g_u, m_inv(g_u), g_a, m_inv(g_a)};

    std::map<M3125, int> id_of;
    std::vector<M3125> elems;
    id_of[m_one()] = 0;
    elems.push_back(m_one());
    std::vector<std::array<int, 4>> trans(3125);
    std::vector<std::array<int, 4>> edge_sch(3125, {-1, -1, -1, -1});
    std::vector<int> tree_par(3125, -1), tree_g(3125, -1);

    for (size_t qi = 0; qi < elems.size(); ++qi) {
        for (int g = 0; g < 4; ++g) {
            M3125 nxt = m_mul(elems[qi], gens[static_cast<size_t>(g)]);
            auto it = id_of.find(nxt);
            if (it == id_of.end()) {
                int nid = static_cast<int>(elems.size());
                id_of[nxt] = nid;
                elems.push_back(nxt);
                tree_par[static_cast<size_t>(nid)] = static_cast<int>(qi);
                tree_g[static_cast<size_t>(nid)] = g;
            }
        }
    }
    assert(elems.size() == 3125);

    int num_sch = 0;
    // Assign Schreier generator IDs to non-tree positive edges (g = 0 for u, g = 2 for a)
    for (int v = 0; v < 3125; ++v) {
        for (int g = 0; g < 4; ++g) {
            trans[static_cast<size_t>(v)][static_cast<size_t>(g)] =
                id_of[m_mul(elems[static_cast<size_t>(v)], gens[static_cast<size_t>(g)])];
        }
    }
    std::vector<std::vector<int>> is_tree_pos(3125, std::vector<int>(2, 0));
    for (int v = 1; v < 3125; ++v) {
        int p = tree_par[static_cast<size_t>(v)], g = tree_g[static_cast<size_t>(v)];
        if (g == 0) is_tree_pos[static_cast<size_t>(p)][0] = 1;
        else if (g == 1) is_tree_pos[static_cast<size_t>(v)][0] = 1;
        else if (g == 2) is_tree_pos[static_cast<size_t>(p)][1] = 1;
        else if (g == 3) is_tree_pos[static_cast<size_t>(v)][1] = 1;
    }
    for (int v = 0; v < 3125; ++v) {
        for (int gi = 0; gi < 2; ++gi) {
            if (!is_tree_pos[static_cast<size_t>(v)][static_cast<size_t>(gi)]) {
                edge_sch[static_cast<size_t>(v)][static_cast<size_t>(2 * gi)] = num_sch++;
            }
        }
    }
    assert(num_sch == 3126);

    auto trace_rel_mod5 = [&](int start_v, const std::vector<int>& w) -> std::vector<std::pair<int, int>> {
        std::map<int, int> coeff;
        int cur = start_v;
        for (int g : w) {
            int nxt = trans[static_cast<size_t>(cur)][static_cast<size_t>(g)];
            if ((g & 1) == 0) {
                int sid = edge_sch[static_cast<size_t>(cur)][static_cast<size_t>(g)];
                if (sid >= 0) coeff[sid] = (coeff[sid] + 1) % 5;
            } else {
                int sid = edge_sch[static_cast<size_t>(nxt)][static_cast<size_t>(g ^ 1)];
                if (sid >= 0) coeff[sid] = (coeff[sid] + 4) % 5;
            }
            cur = nxt;
        }
        assert(cur == start_v);
        std::vector<std::pair<int, int>> row;
        for (auto [k, val] : coeff) if (val != 0) row.push_back({k, val});
        return row;
    };

    auto rank_mod5 = [&](const std::vector<std::vector<int>>& rels) -> int {
        static const uint8_t inv5[5] = {0, 1, 3, 2, 4};
        static uint8_t mod5_tbl[30];
        for (int i = 0; i < 30; ++i) mod5_tbl[i] = static_cast<uint8_t>(i % 5);
        std::vector<std::vector<uint8_t>> piv(3126);
        std::vector<int> piv_nnz_start(3126, 3126);
        int rk = 0;
        std::vector<uint8_t> row(3126, 0);
        for (const auto& w : rels) {
            for (int v = 0; v < 3125; ++v) {
                auto sp = trace_rel_mod5(v, w);
                if (sp.empty()) continue;
                std::fill(row.begin(), row.end(), 0);
                int first_c = 3126;
                for (auto [col, val] : sp) {
                    row[static_cast<size_t>(col)] = static_cast<uint8_t>(val);
                    if (col < first_c) first_c = col;
                }
                int lead = -1;
                for (int c = first_c; c < 3126; ++c) {
                    uint8_t val = row[static_cast<size_t>(c)];
                    if (val == 0) continue;
                    if (piv[static_cast<size_t>(c)].empty()) { lead = c; break; }
                    uint8_t factor = static_cast<uint8_t>(5 - val);
                    const auto& pr = piv[static_cast<size_t>(c)];
                    for (int j = c; j < 3126; ++j) {
                        uint8_t pj = pr[static_cast<size_t>(j)];
                        if (pj) row[static_cast<size_t>(j)] = mod5_tbl[row[static_cast<size_t>(j)] + factor * pj];
                    }
                }
                if (lead >= 0) {
                    uint8_t inv_lead = inv5[row[static_cast<size_t>(lead)]];
                    for (int j = lead; j < 3126; ++j) {
                        if (row[static_cast<size_t>(j)]) {
                            row[static_cast<size_t>(j)] = mod5_tbl[row[static_cast<size_t>(j)] * inv_lead];
                        }
                    }
                    piv[static_cast<size_t>(lead)] = row;
                    piv_nnz_start[static_cast<size_t>(lead)] = lead;
                    ++rk;
                }
            }
        }
        (void)piv_nnz_start;
        return rk;
    };

    auto pow5 = [](const std::vector<int>& r) {
        std::vector<int> out;
        for (int i = 0; i < 5; ++i) out.insert(out.end(), r.begin(), r.end());
        return out;
    };

    // Build [a, w_2] in {u=0, U=1, a=2, A=3}: a^u = U a u, a^(u^2) = U U a u u, w_2 = U a u a a U U A u u
    std::vector<int> w2 = {1, 2, 0, 2, 2, 1, 1, 3, 0, 0};
    std::vector<int> w2_inv = {1, 1, 2, 0, 0, 3, 3, 1, 3, 0};
    std::vector<int> tw2 = {3};
    tw2.insert(tw2.end(), w2_inv.begin(), w2_inv.end());
    tw2.push_back(2);
    tw2.insert(tw2.end(), w2.begin(), w2.end());

    // D_{6, +2}: u^5, (a U^s)^5 for s=1..4, and tw2 (OMITTING a^5 = 1)
    std::vector<std::vector<int>> D6 = {
        pow5({0}),
        pow5({2, 1}),
        pow5({2, 1, 1}),
        pow5({2, 0, 0}),
        pow5({2, 0}),
        tw2
    };
    int rk6 = rank_mod5(D6);
    int dim6 = 3126 - rk6;

    // D_{7, +2}: D_{6, +2} + [a, u]^5 = (A U a u)^5 (still OMITTING a^5 = 1)
    auto D7 = D6;
    D7.push_back(pow5({3, 1, 2, 0}));
    int rk7 = rank_mod5(D7);
    int dim7 = 3126 - rk7;

    // ua3: D_{7, +2} + a^5 + length-3 fifth powers (a a u)^5, (a a U)^5
    auto ua3 = D7;
    ua3.push_back(pow5({2}));
    ua3.push_back(pow5({2, 2, 0}));
    ua3.push_back(pow5({2, 2, 1}));
    int rk_ua3 = rank_mod5(ua3);
    int dim_ua3 = 3126 - rk_ua3;

    std::cout << "  dim_F5 H_1(K_Model / D_{6,+2}) [a^5 omitted]          = " << dim6 << " (rank=" << rk6 << "/3126)\n";
    std::cout << "  dim_F5 H_1(K_Model / D_{7,+2}) [a^5 omitted, +[a,u]^5]= " << dim7 << " (rank=" << rk7 << "/3126)\n";
    std::cout << "  dim_F5 H_1(K_Model / ua3)      [a^5 restored, L<=3]   = " << dim_ua3 << " (rank=" << rk_ua3 << "/3126)\n";
    assert(dim6 == 4);
    assert(dim7 == 1);
    assert(dim_ua3 == 0);

    // Stage-0 (3 relators: a^5, u^5, tw2) vs Stage-1a (7 relators: + (a U^s)^5 for s=1..4) multi-characteristic cutoff!
    auto mod_pow_p = [](int64_t b, int64_t e, int64_t p) {
        int64_t r = 1;
        b %= p;
        while (e > 0) {
            if (e & 1) r = (r * b) % p;
            b = (b * b) % p;
            e >>= 1;
        }
        return r;
    };
    auto trace_rel_int = [&](int start_v, const std::vector<int>& w) -> std::vector<std::pair<int, int>> {
        std::map<int, int> coeff;
        int cur = start_v;
        for (int g : w) {
            int nxt = trans[static_cast<size_t>(cur)][static_cast<size_t>(g)];
            if ((g & 1) == 0) {
                int sid = edge_sch[static_cast<size_t>(cur)][static_cast<size_t>(g)];
                if (sid >= 0) coeff[sid] += 1;
            } else {
                int sid = edge_sch[static_cast<size_t>(nxt)][static_cast<size_t>(g ^ 1)];
                if (sid >= 0) coeff[sid] -= 1;
            }
            cur = nxt;
        }
        assert(cur == start_v);
        std::vector<std::pair<int, int>> row;
        for (const auto& kv : coeff) if (kv.second != 0) row.push_back(kv);
        return row;
    };
    auto rank_mod_p = [&](const std::vector<std::vector<int>>& rels, int64_t P) -> int {
        std::vector<std::vector<int64_t>> piv(3126);
        int rk = 0;
        std::vector<int64_t> row(3126, 0);
        for (const auto& w : rels) {
            for (int v = 0; v < 3125; ++v) {
                if (rk == 3126) break;
                auto sp = trace_rel_int(v, w);
                if (sp.empty()) continue;
                int first_c = 3126;
                for (const auto& kv : sp) {
                    int64_t m = ((kv.second % P) + P) % P;
                    if (m != 0) {
                        row[static_cast<size_t>(kv.first)] = m;
                        if (kv.first < first_c) first_c = kv.first;
                    }
                }
                int lead = -1;
                for (int c = first_c; c < 3126; ++c) {
                    int64_t val = row[static_cast<size_t>(c)];
                    if (val == 0) continue;
                    if (piv[static_cast<size_t>(c)].empty()) { lead = c; break; }
                    const auto& pr = piv[static_cast<size_t>(c)];
                    for (int j = c; j < 3126; ++j) {
                        if (pr[static_cast<size_t>(j)]) {
                            int64_t nv = (row[static_cast<size_t>(j)] - val * pr[static_cast<size_t>(j)]) % P;
                            row[static_cast<size_t>(j)] = nv < 0 ? nv + P : nv;
                        }
                    }
                }
                if (lead >= 0) {
                    int64_t inv_l = mod_pow_p(row[static_cast<size_t>(lead)], P - 2, P);
                    std::vector<int64_t> pr(3126, 0);
                    for (int j = lead; j < 3126; ++j) {
                        if (row[static_cast<size_t>(j)]) {
                            pr[static_cast<size_t>(j)] = (row[static_cast<size_t>(j)] * inv_l) % P;
                            row[static_cast<size_t>(j)] = 0;
                        }
                    }
                    piv[static_cast<size_t>(lead)] = std::move(pr);
                    ++rk;
                } else {
                    for (int j = first_c; j < 3126; ++j) row[static_cast<size_t>(j)] = 0;
                }
            }
        }
        return rk;
    };

    std::vector<std::vector<int>> stage0_rels = {pow5({2}), pow5({0}), tw2};
    auto stage1a_rels = D6;
    stage1a_rels.push_back(pow5({2}));

    int dim_s0_f5 = 3126 - rank_mod_p(stage0_rels, 5);
    int dim_s0_f11 = 3126 - rank_mod_p(stage0_rels, 11);
    int dim_s0_q = 3126 - rank_mod_p(stage0_rels, 1000000007LL);
    std::cout << "  Stage-0 (3 rels: a^5, u^5, tw2) dim H_1(K_Model): F_5=" << dim_s0_f5
              << ", F_11=" << dim_s0_f11 << ", Q(mod 1e9+7)=" << dim_s0_q << "\n";
    assert(dim_s0_f5 == 61 && dim_s0_f11 == 12 && dim_s0_q == 0);

    for (int64_t P : {int64_t(2), int64_t(3), int64_t(5), int64_t(7), int64_t(11), int64_t(1000000007)}) {
        int dim_1a = 3126 - rank_mod_p(stage1a_rels, P);
        assert(dim_1a == 0);
    }
    std::cout << "  Stage-1a (7 rels: Stage-0 + R_s^(1)) dim H_1(K_Model) = 0 across p in {2,3,5,7,11,1e9+7}!\n";
}

// ============================================================================
// PART 5: Stage-0 vs Stage-1a Matrix Quotient Cutoff & Kuznetsov J_1 Stability
// ============================================================================
struct Mat2Mod {
    int64_t a, b, c, d;
    bool operator==(const Mat2Mod& o) const { return a == o.a && b == o.b && c == o.c && d == o.d; }
    bool operator!=(const Mat2Mod& o) const { return !(*this == o); }
};

Mat2Mod mul2m(Mat2Mod x, Mat2Mod y, int64_t p) {
    return {((x.a * y.a + x.b * y.c) % p + p) % p,
            ((x.a * y.b + x.b * y.d) % p + p) % p,
            ((x.c * y.a + x.d * y.c) % p + p) % p,
            ((x.c * y.b + x.d * y.d) % p + p) % p};
}
Mat2Mod inv2m(Mat2Mod x, int64_t p) { return {x.d, (p - x.b) % p, (p - x.c) % p, x.a}; }
Mat2Mod pow2m(Mat2Mod x, int e, int64_t p) {
    Mat2Mod r = {1, 0, 0, 1};
    while (e > 0) {
        if (e & 1) r = mul2m(r, x, p);
        x = mul2m(x, x, p);
        e >>= 1;
    }
    return r;
}

struct Mat3F5 {
    uint8_t m[3][3];
    bool operator==(const Mat3F5& o) const { return std::memcmp(m, o.m, 9) == 0; }
    bool operator!=(const Mat3F5& o) const { return !(*this == o); }
};

Mat3F5 id3f5() {
    Mat3F5 r{};
    r.m[0][0] = r.m[1][1] = r.m[2][2] = 1;
    return r;
}
Mat3F5 mul3f5(const Mat3F5& x, const Mat3F5& y) {
    Mat3F5 r{};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            r.m[i][j] = static_cast<uint8_t>((x.m[i][0] * y.m[0][j] + x.m[i][1] * y.m[1][j] + x.m[i][2] * y.m[2][j]) % 5);
    return r;
}
int det3f5(const Mat3F5& x) {
    int d = x.m[0][0] * (int(x.m[1][1]) * x.m[2][2] - int(x.m[1][2]) * x.m[2][1])
          - x.m[0][1] * (int(x.m[1][0]) * x.m[2][2] - int(x.m[1][2]) * x.m[2][0])
          + x.m[0][2] * (int(x.m[1][0]) * x.m[2][1] - int(x.m[1][1]) * x.m[2][0]);
    return ((d % 5) + 5) % 5;
}
Mat3F5 inv3f5(const Mat3F5& x) {
    Mat3F5 r{};
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            int i1 = (i + 1) % 3, i2 = (i + 2) % 3, j1 = (j + 1) % 3, j2 = (j + 2) % 3;
            int cof = int(x.m[j1][i1]) * x.m[j2][i2] - int(x.m[j1][i2]) * x.m[j2][i1];
            r.m[i][j] = static_cast<uint8_t>(((cof % 5) + 5) % 5);
        }
    }
    return r;
}
bool ord5_or_1_f5(const Mat3F5& x) {
    if ((x.m[0][0] + x.m[1][1] + x.m[2][2]) % 5 != 3) return false;
    int tr_i = int(x.m[1][1]) * x.m[2][2] - int(x.m[1][2]) * x.m[2][1]
             + int(x.m[0][0]) * x.m[2][2] - int(x.m[0][2]) * x.m[2][0]
             + int(x.m[0][0]) * x.m[1][1] - int(x.m[0][1]) * x.m[1][0];
    return (((tr_i % 5) + 5) % 5) == 3;
}

Word comm_uv10(const Word& u, const Word& v) {
    Word r = u;
    r.insert(r.end(), v.begin(), v.end());
    Word ui = inv_word(u), vi = inv_word(v);
    r.insert(r.end(), ui.begin(), ui.end());
    r.insert(r.end(), vi.begin(), vi.end());
    return free_reduce(r);
}

Word make_kuznetsov_j1(const Word& a, const Word& b) {
    Word a2 = a; a2.insert(a2.end(), a.begin(), a.end());
    Word b2 = b; b2.insert(b2.end(), b.begin(), b.end());
    Word bi = inv_word(b), b2i = inv_word(b2);
    auto cat3 = [](const Word& x, const Word& y, const Word& z) {
        Word t = x;
        t.insert(t.end(), y.begin(), y.end());
        t.insert(t.end(), z.begin(), z.end());
        return free_reduce(t);
    };
    Word w = comm_uv10(free_reduce(a2), b);
    for (const Word& f : {comm_uv10(cat3(a, b2i, a), b),
                          comm_uv10(cat3(a, b, a), b),
                          comm_uv10(cat3(a, bi, a), b),
                          comm_uv10(cat3(a, b2, a), b)}) {
        w.insert(w.end(), f.begin(), f.end());
    }
    return free_reduce(w);
}

void run_part5_stage0_witness_and_kuznetsov_j1(bool full_mode) {
    std::cout << "\n=== PART 5: Stage-0 vs Stage-1a Matrix Cutoff & Kuznetsov 42-Letter J_1 Stability ===\n";
    Mat2Mod I2 = {1, 0, 0, 1};
    // 1. Exhaustive SL_2(F_5) and SL_2(F_11) check!
    for (int64_t p : {int64_t(5), int64_t(11)}) {
        std::vector<Mat2Mod> a_reps;
        if (p == 5) a_reps.push_back({1, 1, 0, 1});
        else { a_reps.push_back({3, 0, 0, 4}); a_reps.push_back({9, 0, 0, 5}); }
        int cnt_s0 = 0, cnt_1a = 0;
        for (Mat2Mod a : a_reps) {
            Mat2Mod a2 = mul2m(a, a, p);
            for (int64_t ua = 0; ua < p; ++ua) {
                for (int64_t ub = 0; ub < p; ++ub) {
                    for (int64_t uc = 0; uc < p; ++uc) {
                        for (int64_t ud = 0; ud < p; ++ud) {
                            if (((ua * ud - ub * uc) % p + p) % p != 1) continue;
                            Mat2Mod u = {ua, ub, uc, ud};
                            if (u == I2 || pow2m(u, 5, p) != I2) continue;
                            Mat2Mod ui = inv2m(u, p);
                            Mat2Mod u2 = mul2m(u, u, p), u2i = inv2m(u2, p);
                            Mat2Mod a1 = mul2m(mul2m(ui, a, p), u, p);
                            Mat2Mod a2c = mul2m(mul2m(u2i, a, p), u2, p);
                            Mat2Mod w0 = mul2m(mul2m(a1, a2, p), inv2m(a2c, p), p);
                            if (mul2m(a, w0, p) != mul2m(w0, a, p)) continue;
                            Mat2Mod ac1 = mul2m(mul2m(inv2m(a1, p), a, p), a1, p);
                            if (mul2m(a, ac1, p) == mul2m(ac1, a, p)) continue;
                            ++cnt_s0;
                            bool ok1a = true;
                            for (int s = 1; s <= 4; ++s) {
                                if (pow2m(mul2m(a, pow2m(ui, s, p), p), 5, p) != I2) { ok1a = false; break; }
                            }
                            if (ok1a) ++cnt_1a;
                        }
                    }
                }
            }
        }
        std::cout << "  SL_2(F_" << p << ") separating witnesses: Stage-0 = " << cnt_s0
                  << ", Stage-1a = " << cnt_1a << "\n";
        if (p == 5) assert(cnt_s0 == 5 && cnt_1a == 0);
        if (p == 11) assert(cnt_s0 == 40 && cnt_1a == 0);
    }

    if (full_mode) {
        std::vector<Mat3F5> ord5_u;
        ord5_u.reserve(16000);
        Mat3F5 cur{};
        for (int a00 = 0; a00 < 5; ++a00) {
            cur.m[0][0] = static_cast<uint8_t>(a00);
            for (int a11 = 0; a11 < 5; ++a11) {
                cur.m[1][1] = static_cast<uint8_t>(a11);
                cur.m[2][2] = static_cast<uint8_t>((3 - a00 - a11 + 10) % 5);
                for (int a01 = 0; a01 < 5; ++a01) {
                    cur.m[0][1] = static_cast<uint8_t>(a01);
                    for (int a02 = 0; a02 < 5; ++a02) {
                        cur.m[0][2] = static_cast<uint8_t>(a02);
                        for (int a10 = 0; a10 < 5; ++a10) {
                            cur.m[1][0] = static_cast<uint8_t>(a10);
                            for (int a12 = 0; a12 < 5; ++a12) {
                                cur.m[1][2] = static_cast<uint8_t>(a12);
                                for (int a20 = 0; a20 < 5; ++a20) {
                                    cur.m[2][0] = static_cast<uint8_t>(a20);
                                    for (int a21 = 0; a21 < 5; ++a21) {
                                        cur.m[2][1] = static_cast<uint8_t>(a21);
                                        if (det3f5(cur) == 1 && ord5_or_1_f5(cur) && cur != id3f5())
                                            ord5_u.push_back(cur);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        assert(ord5_u.size() == 15624);
        Mat3F5 A_tr = id3f5(); A_tr.m[0][2] = 1;
        Mat3F5 A_rg = id3f5(); A_rg.m[0][1] = 1; A_rg.m[1][2] = 1;
        int s0_tot = 0, s1a_tot = 0;
        for (Mat3F5 a : {A_tr, A_rg}) {
            Mat3F5 a2 = mul3f5(a, a);
            for (const Mat3F5& u : ord5_u) {
                Mat3F5 ui = inv3f5(u), u2 = mul3f5(u, u), u2i = inv3f5(u2);
                Mat3F5 a1 = mul3f5(mul3f5(ui, a), u);
                Mat3F5 a2c = mul3f5(mul3f5(u2i, a), u2);
                Mat3F5 w0 = mul3f5(mul3f5(a1, a2), inv3f5(a2c));
                if (mul3f5(a, w0) != mul3f5(w0, a)) continue;
                Mat3F5 ac1 = mul3f5(mul3f5(inv3f5(a1), a), a1);
                bool in_H = false;
                Mat3F5 ai = id3f5();
                for (int i = 0; i < 5 && !in_H; ++i) {
                    Mat3F5 wj = id3f5();
                    for (int j = 0; j < 25; ++j) {
                        if (mul3f5(ai, wj) == ac1) { in_H = true; break; }
                        wj = mul3f5(wj, w0);
                        if (wj == id3f5()) break;
                    }
                    ai = mul3f5(ai, a);
                }
                if (in_H) continue;
                ++s0_tot;
                Mat3F5 uis = id3f5();
                bool ok1a = true;
                for (int s = 1; s <= 4; ++s) {
                    uis = mul3f5(uis, ui);
                    if (!ord5_or_1_f5(mul3f5(a, uis))) { ok1a = false; break; }
                }
                if (ok1a) ++s1a_tot;
            }
        }
        std::cout << "  SL_3(F_5) (15,624 ord-5 elems) separating witnesses: Stage-0 = " << s0_tot
                  << ", Stage-1a = " << s1a_tot << "\n";
        assert(s0_tot == 150 && s1a_tot == 0);
    }

    // 2. Kuznetsov 42-letter B(2,5) identity J_1(g1, g2) injection + Felsch closure on B(0..4)!
    Word j1_01 = make_kuznetsov_j1({0}, {2});
    assert(j1_01.size() == 42);
    std::vector<Word> j1_words;
    for (int g1 = 0; g1 < 10; ++g1) {
        for (int g2 = 0; g2 < 10; ++g2) {
            if ((g1 / 2) == (g2 / 2)) continue;
            j1_words.push_back(make_kuznetsov_j1({g1}, {g2}));
        }
    }
    assert(j1_words.size() == 80);

    Word wk = make_wk_word(2);
    auto tw_rots = make_tw_rots(wk);
    std::vector<std::pair<int, Word>> syl_norms;
    {
        std::vector<std::pair<int, int>> cur;
        auto gen_syl = [&](auto& self) -> void {
            if (!cur.empty()) {
                int m = static_cast<int>(cur.size());
                Word r;
                for (auto [ch, e] : cur) append_syl(r, ch, e);
                for (int s = 0; s < 5; ++s) {
                    Word nr;
                    for (int j = 0; j < 5; ++j) {
                        Word rs = shift_word10(r, j * s);
                        nr.insert(nr.end(), rs.begin(), rs.end());
                    }
                    nr = free_reduce(nr);
                    if (!nr.empty()) syl_norms.push_back({m, std::move(nr)});
                }
            }
            if (cur.size() == 2) return; // <= 2-syllable freezes B(0..4) = (1, 9, 76, 640, 5325)
            for (int ch = 0; ch < 5; ++ch) {
                if (!cur.empty() && cur.back().first == ch) continue;
                for (int e = 1; e <= 4; ++e) {
                    cur.push_back({ch, e}); self(self); cur.pop_back();
                }
            }
        };
        gen_syl(gen_syl);
    }

    RowTbl T(3000000ULL);
    T.trace_loop(1, {0});
    T.trace_loop(1, wk);
    for (int round = 1; round <= 5; ++round) {
        uint32_t root = T.find(1);
        std::vector<int> dist(T.parent.size(), -1);
        std::vector<uint32_t> bfs = {root};
        dist[root] = 0;
        for (size_t qi = 0; qi < bfs.size(); ++qi) {
            uint32_t v = bfs[qi];
            if (dist[v] >= round - 1) continue;
            for (int g = 0; g < 10; ++g) {
                uint32_t nv = T.next[static_cast<size_t>(g)][v];
                if (nv) { nv = T.find(nv); if (dist[nv] == -1) { dist[nv] = dist[v] + 1; bfs.push_back(nv); } }
            }
        }
        for (uint32_t v : bfs) {
            int d = dist[v];
            for (const auto& tw : tw_rots) T.trace_loop(T.find(v), tw);
            int cap = std::min(2, std::max(1, round - d));
            for (const auto& pr : syl_norms) if (pr.first <= cap) T.trace_loop(T.find(v), pr.second);
        }
    }

    const int inj_rad = full_mode ? 2 : 1;
    uint32_t root = T.find(1);
    std::vector<int> dist0(T.parent.size(), -1);
    std::vector<uint32_t> inj_bfs = {root};
    dist0[root] = 0;
    for (size_t qi = 0; qi < inj_bfs.size(); ++qi) {
        uint32_t v = inj_bfs[qi];
        if (dist0[v] >= inj_rad) continue;
        for (int g = 0; g < 10; ++g) {
            uint32_t nv = T.next[static_cast<size_t>(g)][v];
            if (nv) { nv = T.find(nv); if (dist0[nv] == -1) { dist0[nv] = dist0[v] + 1; inj_bfs.push_back(nv); } }
        }
    }
    uint32_t n_before_j1 = static_cast<uint32_t>(T.parent.size());
    for (uint32_t v : inj_bfs) {
        for (const auto& jw : j1_words) T.trace_loop(T.find(v), jw);
    }

    // Zero-allocation Felsch deduction scan across newly added J_1 nodes + B(0..3)
    auto deduce_only = [&](uint32_t start, const Word& w) {
        uint32_t f = T.find(start);
        size_t i = 0, j = w.size();
        while (i < j) {
            uint32_t nxt = T.next[static_cast<size_t>(w[i])][f];
            if (!nxt) break;
            f = T.find(nxt); ++i;
        }
        if (i == j) {
            if (f != T.find(start)) { T.mrg_q.emplace_back(f, T.find(start)); T.process_merges(); }
            return;
        }
        uint32_t b = T.find(start);
        while (j > i + 1) {
            uint32_t prv = T.next[static_cast<size_t>(w[j - 1] ^ 1)][b];
            if (!prv) break;
            b = T.find(prv); --j;
        }
        if (i + 1 == j) T.link_edge(f, w[i], b);
    };
    uint32_t n_tot = static_cast<uint32_t>(T.parent.size());
    for (int pass = 0; pass < 2; ++pass) {
        for (uint32_t v = n_before_j1; v < n_tot; ++v) {
            if (T.find(v) != v) continue;
            for (const auto& tw : tw_rots) deduce_only(v, tw);
            for (const auto& pr : syl_norms) deduce_only(v, pr.second);
        }
    }

    // Re-count |B(0..4)| after J_1 + Felsch closure!
    root = T.find(1);
    std::vector<int> dist1(T.parent.size(), -1);
    std::vector<uint32_t> bfs1 = {root};
    dist1[root] = 0;
    std::array<int, 5> b_post{};
    for (size_t qi = 0; qi < bfs1.size(); ++qi) {
        uint32_t v = bfs1[qi];
        int dv = dist1[v];
        for (int r = dv; r <= 4; ++r) b_post[static_cast<size_t>(r)]++;
        if (dv >= 4) continue;
        for (int g = 0; g < 10; ++g) {
            uint32_t nv = T.next[static_cast<size_t>(g)][v];
            if (nv) { nv = T.find(nv); if (dist1[nv] == -1) { dist1[nv] = dv + 1; bfs1.push_back(nv); } }
        }
    }
    std::cout << "  Kuznetsov 42-letter J_1 (" << (inj_bfs.size() * j1_words.size())
              << " loops on B(0.." << inj_rad << ") + Felsch): |B(0..4)| = ("
              << b_post[0] << "," << b_post[1] << "," << b_post[2] << "," << b_post[3] << "," << b_post[4] << ")\n";
    assert(b_post[0] == 1 && b_post[1] == 9 && b_post[2] == 76 && b_post[3] == 640 && b_post[4] == 5325);
}

// ============================================================================
// PART 6: Harmonic Sphere Expansion (BT9/BT11) & Global Finite-Control Cascade (BT8/BT12/BT13)
// ============================================================================
Word mul_w10(const Word& a, const Word& b) {
    Word r = a;
    r.insert(r.end(), b.begin(), b.end());
    return free_reduce(r);
}

Word pow5_w10(const Word& u) {
    Word r;
    for (int i = 0; i < 5; ++i) r.insert(r.end(), u.begin(), u.end());
    return free_reduce(r);
}

// Lean convention: cm(u, v) = u^-1 v^-1 u v, cj(u, v) = v^-1 u v
Word cm_lean10(const Word& u, const Word& v) {
    return mul_w10(mul_w10(inv_word(u), inv_word(v)), mul_w10(u, v));
}

Word cj_lean10(const Word& u, const Word& v) {
    return mul_w10(mul_w10(inv_word(v), u), v);
}

Word canonical_cyc_word10(const Word& w0) {
    Word w = free_reduce(w0);
    while (w.size() >= 2 && (w.front() ^ 1) == w.back()) {
        w.pop_back();
        w.erase(w.begin());
    }
    if (w.empty()) return {};
    Word wi = inv_word(w);
    Word best = w;
    for (size_t r = 0; r < w.size(); ++r) {
        Word a(w.size()), b(w.size());
        for (size_t i = 0; i < w.size(); ++i) {
            a[i] = w[(r + i) % w.size()];
            b[i] = wi[(r + i) % wi.size()];
        }
        if (a < best) best = a;
        if (b < best) best = b;
    }
    return best;
}

std::vector<Word> make_adj_pair_fifth_powers10(int max_syl) {
    std::set<Word> seen;
    std::vector<std::pair<int, int>> cur;
    auto dfs = [&](auto& self) -> void {
        if (cur.size() >= 2 && cur.front().first != cur.back().first) {
            Word root;
            for (auto [ch, e] : cur) append_syl(root, ch, e);
            Word can = canonical_cyc_word10(pow5_w10(root));
            if (!can.empty()) seen.insert(can);
        }
        if (static_cast<int>(cur.size()) == max_syl) return;
        for (int ch : {0, 1}) {
            if (!cur.empty() && cur.back().first == ch) continue;
            for (int e = 1; e <= 4; ++e) {
                cur.push_back({ch, e});
                self(self);
                cur.pop_back();
            }
        }
    };
    dfs(dfs);
    return std::vector<Word>(seen.begin(), seen.end());
}

struct PureFelschTbl {
    uint32_t max_nodes;
    std::vector<uint32_t> p;
    std::array<std::vector<uint32_t>, 10> t;
    std::vector<std::pair<uint32_t, uint32_t>> mrg_q;
    std::vector<std::pair<uint32_t, int>> ded_q;
    std::vector<Word> rels;
    std::array<std::vector<size_t>, 10> rels_by_first;
    uint64_t total_merges = 0;

    explicit PureFelschTbl(uint32_t cap) : max_nodes(cap) {
        p.reserve(cap + 2); p.push_back(0); p.push_back(1);
        for (int g = 0; g < 10; ++g) {
            t[static_cast<size_t>(g)].reserve(cap + 2);
            t[static_cast<size_t>(g)].push_back(0);
            t[static_cast<size_t>(g)].push_back(0);
        }
    }
    void add_relator(const Word& w0) {
        Word w = free_reduce(w0);
        if (w.empty()) return;
        for (int inv = 0; inv < 2; ++inv) {
            Word b = inv ? inv_word(w) : w;
            for (size_t r = 0; r < b.size(); ++r) {
                Word rot(b.size());
                for (size_t i = 0; i < b.size(); ++i) rot[i] = b[(r + i) % b.size()];
                rels.push_back(std::move(rot));
            }
        }
    }
    void finalize_relators() {
        std::sort(rels.begin(), rels.end());
        rels.erase(std::unique(rels.begin(), rels.end()), rels.end());
        for (size_t idx = 0; idx < rels.size(); ++idx) {
            rels_by_first[static_cast<size_t>(rels[idx][0])].push_back(idx);
        }
    }
    uint32_t find(uint32_t x) {
        uint32_t r = x;
        while (p[r] != r) r = p[r];
        while (p[x] != r) { uint32_t nxt = p[x]; p[x] = r; x = nxt; }
        return r;
    }
    void enqueue_merge(uint32_t a, uint32_t b) {
        a = find(a); b = find(b);
        if (a != b) mrg_q.emplace_back(a, b);
    }
    void process_merges() {
        while (!mrg_q.empty()) {
            auto [a0, b0] = mrg_q.back(); mrg_q.pop_back();
            uint32_t u = find(a0), v = find(b0);
            if (u == v) continue;
            if (u > v) std::swap(u, v);
            p[v] = u; ++total_merges;
            for (int g = 0; g < 10; ++g) {
                size_t gs = static_cast<size_t>(g), gis = static_cast<size_t>(g ^ 1);
                uint32_t tv = t[gs][v];
                if (!tv) continue;
                t[gs][v] = 0;
                uint32_t target = find(tv);
                if (t[gis][target] == v) t[gis][target] = 0;
                if (t[gs][u]) enqueue_merge(t[gs][u], target);
                else if (t[gis][target]) enqueue_merge(u, t[gis][target]);
                else {
                    t[gs][u] = target; t[gis][target] = u;
                    ded_q.emplace_back(u, g); ded_q.emplace_back(target, g ^ 1);
                }
            }
        }
    }
    void link_edge(uint32_t u, int g, uint32_t v) {
        u = find(u); v = find(v);
        size_t gs = static_cast<size_t>(g), gis = static_cast<size_t>(g ^ 1);
        if (t[gs][u]) { enqueue_merge(t[gs][u], v); process_merges(); return; }
        if (t[gis][v]) { enqueue_merge(u, t[gis][v]); process_merges(); return; }
        t[gs][u] = v; t[gis][v] = u;
        ded_q.emplace_back(u, g); ded_q.emplace_back(v, g ^ 1);
    }
    void scan_relator(uint32_t start, const Word& w) {
        uint32_t f = find(start);
        if (f != start) return;
        size_t i = 0, j = w.size();
        while (i < j && t[static_cast<size_t>(w[i])][f]) {
            f = find(t[static_cast<size_t>(w[i])][f]); ++i;
        }
        if (i == j) {
            if (f != find(start)) { enqueue_merge(f, start); process_merges(); }
            return;
        }
        uint32_t b = find(start);
        while (j > i + 1 && t[static_cast<size_t>(w[j - 1] ^ 1)][b]) {
            b = find(t[static_cast<size_t>(w[j - 1] ^ 1)][b]); --j;
        }
        if (i + 1 == j) link_edge(f, w[i], b);
    }
    void process_deductions() {
        while (!ded_q.empty()) {
            auto [u0, g] = ded_q.back(); ded_q.pop_back();
            process_merges();
            uint32_t u = find(u0);
            if (u != u0) continue;
            for (size_t idx : rels_by_first[static_cast<size_t>(g)]) {
                scan_relator(u, rels[idx]);
                if (!mrg_q.empty()) process_merges();
                if (find(u) != u) break;
            }
        }
    }
    void trace_sub_gen(const Word& w) {
        if (w.empty()) return;
        uint32_t cur = find(1);
        for (size_t i = 0; i + 1 < w.size(); ++i) {
            int g = w[i];
            size_t gs = static_cast<size_t>(g);
            if (!t[gs][cur]) {
                uint32_t nv = static_cast<uint32_t>(p.size());
                p.push_back(nv);
                for (int k = 0; k < 10; ++k) t[static_cast<size_t>(k)].push_back(0);
                link_edge(cur, g, nv); process_deductions();
            }
            cur = find(t[gs][find(cur)]);
        }
        link_edge(cur, w.back(), find(1)); process_deductions();
    }
    std::tuple<bool, uint32_t, uint32_t> run() {
        for (const auto& w : rels) { scan_relator(find(1), w); process_deductions(); }
        for (uint32_t c = 1; c < p.size(); ++c) {
            if (find(c) != c) continue;
            for (int g = 0; g < 10; ++g) {
                if (find(c) != c) break;
                if (t[static_cast<size_t>(g)][c]) continue;
                if (p.size() > max_nodes) {
                    uint32_t live = 0;
                    for (uint32_t i = 1; i < p.size(); ++i) if (find(i) == i) ++live;
                    return {false, live, static_cast<uint32_t>(p.size() - 1)};
                }
                uint32_t nv = static_cast<uint32_t>(p.size());
                p.push_back(nv);
                for (int k = 0; k < 10; ++k) t[static_cast<size_t>(k)].push_back(0);
                link_edge(c, g, nv); process_deductions();
            }
        }
        uint32_t live = 0;
        for (uint32_t i = 1; i < p.size(); ++i) if (find(i) == i) ++live;
        return {true, live, static_cast<uint32_t>(p.size() - 1)};
    }
};

void run_part6_harmonic_expansion_and_control_cascade(bool full_mode, bool big_mode) {
    std::cout << "\n=== PART 6: Harmonic Sphere Expansion (BT11/BT13) & Global Finite-Control Cascade (BT12/BT13) ===\n";
    Word a0 = {0}, a1 = {2}, a2 = {4}, a4 = {8};
    Word w0 = make_wk_word(2);
    Word tw0 = cm_lean10(a0, w0);
    Word E0 = cm_lean10(a0, a1);
    Word C1_0 = cm_lean10(a0, E0);
    Word Engel2_0 = cm_lean10(E0, a1);
    Word Engel3_0 = cm_lean10(Engel2_0, a1);
    Word Engel4_0 = cm_lean10(Engel3_0, a1);
    Word D0 = cm_lean10(E0, cj_lean10(E0, a1));

    assert(E0.size() == 4 && C1_0.size() == 8 && Engel2_0.size() == 10 &&
           Engel3_0.size() == 20 && Engel4_0.size() == 38 && D0.size() == 16);

    std::vector<std::pair<int, Word>> syl_norms;
    {
        std::vector<std::pair<int, int>> cur;
        auto gen_syl = [&](auto& self) -> void {
            if (!cur.empty()) {
                int m = static_cast<int>(cur.size());
                Word r;
                for (auto [ch, e] : cur) append_syl(r, ch, e);
                for (int s = 0; s < 5; ++s) {
                    Word nr;
                    for (int j = 0; j < 5; ++j) {
                        Word rs = shift_word10(r, j * s);
                        nr.insert(nr.end(), rs.begin(), rs.end());
                    }
                    nr = free_reduce(nr);
                    if (!nr.empty()) syl_norms.push_back({m, std::move(nr)});
                }
            }
            if (cur.size() == 3) return;
            for (int ch = 0; ch < 5; ++ch) {
                if (!cur.empty() && cur.back().first == ch) continue;
                for (int e = 1; e <= 4; ++e) {
                    cur.push_back({ch, e}); self(self); cur.pop_back();
                }
            }
        };
        gen_syl(gen_syl);
    }

    // 1. Stage-1a positive-triple loop closure + Unpointed Global Felsch Control Cascade!
    auto run_ctrl = [&](int stage_mode, const Word& ctrl0, const std::vector<Word>& adj_extra,
                        uint32_t cap, bool check_pos_triples) {
        PureFelschTbl F(cap);
        for (int i = 0; i < 5; ++i) {
            F.add_relator(Word(5, 2 * i));
            F.add_relator(shift_word10(tw0, i));
            if (!ctrl0.empty()) F.add_relator(shift_word10(ctrl0, i));
            for (const auto& aw : adj_extra) F.add_relator(shift_word10(aw, i));
        }
        if (stage_mode == 0) {
            for (int s = 1; s <= 4; ++s) {
                Word nr;
                for (int j = 0; j < 5; ++j) nr.push_back(2 * ((j * s) % 5));
                F.add_relator(nr);
            }
        } else {
            for (const auto& [m, nr] : syl_norms) if (m <= stage_mode) F.add_relator(nr);
        }
        F.finalize_relators();
        F.trace_sub_gen(a0);
        F.trace_sub_gen(w0);
        auto [closed, live, defined] = F.run();
        uint32_t root = F.find(1);
        uint32_t vB = F.t[3][root] ? F.find(F.t[3][root]) : 0;
        uint32_t vBa = (vB && F.t[0][vB]) ? F.find(F.t[0][vB]) : 0;
        bool sep = (vB != 0 && vBa != 0 && vB != vBa);

        if (check_pos_triples) {
            Word E4 = shift_word10(E0, 4);
            Word posT1 = mul_w10(mul_w10(cj_lean10(E4, a4), E0),
                                 cj_lean10(E0, mul_w10(mul_w10(a0, a0), a1)));
            Word posT2 = mul_w10(mul_w10(cj_lean10(E4, mul_w10(mul_w10(a4, a4), a0)), E0),
                                 cj_lean10(E0, mul_w10(mul_w10(a0, a0), inv_word(a2))));
            auto loop_closes_bidir = [&](uint32_t st, const Word& w) -> int {
                size_t mid = w.size() / 2;
                uint32_t f = F.find(st);
                for (size_t i = 0; i < mid; ++i) {
                    uint32_t nxt = F.t[static_cast<size_t>(w[i])][f];
                    if (!nxt) return 0;
                    f = F.find(nxt);
                }
                uint32_t b = F.find(st);
                for (size_t j = w.size(); j > mid; --j) {
                    uint32_t prv = F.t[static_cast<size_t>(w[j - 1] ^ 1)][b];
                    if (!prv) return 0;
                    b = F.find(prv);
                }
                return (f == b) ? 1 : -1;
            };
            int tot1 = 0, tot2 = 0;
            for (uint32_t c = 1; c <= 100 && c < F.p.size(); ++c) {
                if (F.find(c) != c) continue;
                int r1 = loop_closes_bidir(c, posT1);
                if (r1 != 0) { ++tot1; assert(r1 == 1); }
                int r2 = loop_closes_bidir(c, posT2);
                if (r2 != 0) { ++tot2; assert(r2 == 1); }
            }
            assert(tot1 == 32 && tot2 == 23);
            std::cout << "  Stage-1a 5-row positive triples verified on "
                      << tot1 << " & " << tot2 << " readable loops among labels 1..100 (0 merges in "
                      << defined << " cosets)\n";
        }
        return std::make_tuple(closed, live, defined, F.total_merges, sep);
    };

    // Keep default fast mode ~25s, --full ~2m, and --big (~6m, >=32GB RAM) for 3M/1.8M & Round 7
    const uint32_t open_cap_low = big_mode ? 3000000U : (full_mode ? 300000U : 60000U);
    const uint32_t open_cap_adj = big_mode ? 1800000U : (full_mode ? 300000U : 60000U);
    {
        auto [cl, lv, pk, mg, sp] = run_ctrl(0, {}, {}, 3000000U, true);
        assert(!cl && mg == 0 && sp);
    }
    {
        auto [cl, lv, pk, mg, sp] = run_ctrl(0, E0, {}, 1000U, false);
        assert(cl && lv == 25 && pk == 25 && !sp);
        std::cout << "  [Stage-1a + C0: E_i = 1]: CLOSED -> live=" << lv << ", peak=" << pk << "\n";
    }
    {
        auto [cl0, lv0, pk0, mg0, sp0] = run_ctrl(0, C1_0, {}, 20000U, false);
        auto [cl1, lv1, pk1, mg1, sp1] = run_ctrl(1, C1_0, {}, 20000U, false);
        auto [cl2, lv2, pk2, mg2, sp2] = run_ctrl(2, C1_0, {}, 20000U, false);
        assert(cl0 && lv0 == 25 && pk0 == 5472 && !sp0);
        assert(cl1 && lv1 == 25 && pk1 == 5467 && !sp1);
        assert(cl2 && lv2 == 25 && pk2 == 4944 && !sp2);
        std::cout << "  [Stage-1a / D_syl^(1) / D_syl^(2) + C1: [a_i, E_i] = 1]: CLOSED -> live=25, peaks="
                  << pk0 << "/" << pk1 << "/" << pk2 << "\n";
    }
    {
        auto [cl0, lv0, pk0, mg0, sp0] = run_ctrl(0, Engel2_0, {}, open_cap_low, false);
        auto [cl1, lv1, pk1, mg1, sp1] = run_ctrl(1, Engel2_0, {}, open_cap_low, false);
        assert(!cl0 && sp0 && !cl1 && sp1);
        if (big_mode) assert(lv1 == 2993580U);
        std::cout << "  [Stage-1a / D_syl^(1) + C2a (Engel-2)]: OPEN_AT_CAP (" << pk1
                  << "), live=(" << lv0 << "," << lv1 << "), Ba!=B=YES\n";
    }
    auto adj4 = make_adj_pair_fifth_powers10(4);
    assert(adj4.size() == 76);
    {
        auto [cl2, lv2, pk2, mg2, sp2] = run_ctrl(2, Engel2_0, {}, 100000U, false);
        auto [cla, lva, pka, mga, spa] = run_ctrl(2, Engel2_0, adj4, 100000U, false);
        assert(cl2 && lv2 == 25 && pk2 == 45744 && !sp2);
        assert(cla && lva == 25 && pka == 45737 && !spa);
        std::cout << "  [D_syl^(2) / D_syl^(2)+adj<=4 + C2a (Engel-2)]: CLOSED -> live=25, peaks="
                  << pk2 << "/" << pka << "\n";
    }
    {
        std::vector<Word> ex = (full_mode || big_mode) ? adj4 : std::vector<Word>{};
        auto [cl1, lv1, pk1, mg1, sp1] = run_ctrl(2, Engel3_0, ex, open_cap_adj, false);
        auto [cl2, lv2, pk2, mg2, sp2] = run_ctrl(2, Engel4_0, ex, open_cap_adj, false);
        auto [cl3, lv3, pk3, mg3, sp3] = run_ctrl(2, D0, ex, open_cap_adj, false);
        assert(!cl1 && sp1 && !cl2 && sp2 && !cl3 && sp3);
        if (big_mode) {
            assert(pk1 == 1800000U && lv1 == 1799997U && mg1 == 3U);
            assert(pk2 == 1800000U && lv2 == 1799998U && mg2 == 2U);
            assert(pk3 == 1800000U && lv3 == 1799997U && mg3 == 3U);
        }
        std::cout << "  [D_syl^(2)" << ((full_mode || big_mode) ? "+adj<=4" : "")
                  << " + Engel-3 / Engel-4 / D_i]: OPEN_AT_CAP (" << pk1
                  << "), merges=(" << mg1 << "," << mg2 << "," << mg3 << "), Ba!=B=YES\n";
    }

    // 2. Exact Sphere Edge-Conservation & Harmonic Forward-Score Audit on Stage-3 D_syl^(3)!
    const int max_round = big_mode ? 7 : (full_mode ? 6 : 5);
    auto tw_rots = make_tw_rots(w0);
    RowTbl T(big_mode ? 650000000ULL : (full_mode ? 45000000ULL : 6000000ULL));
    T.trace_loop(1, a0);
    T.trace_loop(1, w0);
    for (int round = 1; round <= max_round; ++round) {
        uint32_t root = T.find(1);
        std::vector<int8_t> rdist(T.parent.size(), -1);
        std::vector<uint32_t> bfs = {root};
        rdist[root] = 0;
        for (size_t qi = 0; qi < bfs.size(); ++qi) {
            uint32_t v = bfs[qi];
            if (rdist[v] >= round - 1) continue;
            for (int g = 0; g < 10; ++g) {
                uint32_t nv = T.next[static_cast<size_t>(g)][v];
                if (nv) {
                    nv = T.find(nv);
                    if (rdist[nv] == -1) {
                        rdist[nv] = static_cast<int8_t>(rdist[v] + 1);
                        bfs.push_back(nv);
                    }
                }
            }
        }
        for (uint32_t v : bfs) {
            int d = static_cast<int>(rdist[v]);
            for (const auto& tw : tw_rots) T.trace_loop(T.find(v), tw);
            int cap = std::min(3, std::max(1, round - d));
            for (const auto& [m, nr] : syl_norms) if (m <= cap) T.trace_loop(T.find(v), nr);
        }
    }

    uint32_t root = T.find(1);
    std::unordered_map<uint32_t, int> id_map;
    id_map.reserve(big_mode ? 500000U : 60000U);
    std::vector<uint32_t> nodes = {root};
    std::vector<int> dist = {0};
    id_map.emplace(root, 0);
    std::array<int, 8> bsz{};
    for (size_t qi = 0; qi < nodes.size(); ++qi) {
        uint32_t v = nodes[qi];
        int dv = dist[qi];
        for (int r = dv; r <= max_round - 1; ++r) bsz[static_cast<size_t>(r)]++;
        if (dv >= max_round - 1) continue;
        for (int g = 0; g < 10; ++g) {
            uint32_t nv = T.find(T.next[static_cast<size_t>(g)][v]);
            if (id_map.find(nv) == id_map.end()) {
                id_map.emplace(nv, static_cast<int>(nodes.size()));
                nodes.push_back(nv);
                dist.push_back(dv + 1);
            }
        }
    }

    const int V_all = bsz[static_cast<size_t>(max_round - 1)];
    if (big_mode) assert(V_all == 365405);
    std::vector<int> back_deg(static_cast<size_t>(V_all), 0), fwd_deg(static_cast<size_t>(V_all), 0);
    std::vector<std::array<int, 10>> adj(static_cast<size_t>(V_all));
    for (int i = 0; i < V_all; ++i) {
        int r = dist[static_cast<size_t>(i)];
        for (int g = 0; g < 10; ++g) {
            uint32_t nv = T.next[static_cast<size_t>(g)][nodes[static_cast<size_t>(i)]];
            int j = -1;
            if (nv) {
                auto it = id_map.find(T.find(nv));
                if (it != id_map.end() && it->second < V_all) j = it->second;
            }
            adj[static_cast<size_t>(i)][static_cast<size_t>(g)] = j;
            if (j >= 0) {
                int dj = dist[static_cast<size_t>(j)];
                if (dj == r - 1) back_deg[static_cast<size_t>(i)]++;
                else if (dj == r + 1) fwd_deg[static_cast<size_t>(i)]++;
            }
        }
    }

    const std::array<int, 6> exp_eta_min_2520 = {20160, 20160, 17640, 18900, 15120, 13860};
    const std::array<int, 6> exp_fwd_b1_min = {8, 7, 7, 7, 6, 4};
    for (int r = 0; r < max_round - 1; ++r) {
        int64_t sum_fwd = 0, sum_back = 0, sum_eta_2520 = 0;
        int s_r = 0, s_r1 = 0, min_eta_2520 = 1000000, min_fb1 = 10, m22 = 0;
        int c11 = 0, c12 = 0, c13 = 0, c21 = 0, c22 = 0;
        for (int i = 0; i < bsz[static_cast<size_t>(r + 1)]; ++i) {
            size_t is = static_cast<size_t>(i);
            if (dist[is] == r + 1) {
                ++s_r1;
                sum_back += back_deg[is];
            }
            if (dist[is] != r) continue;
            ++s_r;
            sum_fwd += fwd_deg[is];
            int eta_u = 0, fb1 = 0;
            for (int g = 0; g < 10; ++g) {
                int j = adj[is][static_cast<size_t>(g)];
                if (j >= 0 && dist[static_cast<size_t>(j)] == r + 1) {
                    int bj = back_deg[static_cast<size_t>(j)];
                    assert(bj >= 1);
                    eta_u += 2520 / bj;
                    if (bj == 1) ++fb1;
                    if (back_deg[is] >= 2 && bj >= 2) ++m22;
                    if (back_deg[is] == 1 && bj == 1) ++c11;
                    else if (back_deg[is] == 1 && bj == 2) ++c12;
                    else if (back_deg[is] == 1 && bj == 3) ++c13;
                    else if (back_deg[is] == 2 && bj == 1) ++c21;
                    else if (back_deg[is] == 2 && bj == 2) ++c22;
                }
            }
            sum_eta_2520 += eta_u;
            min_eta_2520 = std::min(min_eta_2520, eta_u);
            min_fb1 = std::min(min_fb1, fb1);
        }
        assert(sum_fwd == sum_back);
        assert(sum_eta_2520 == int64_t(s_r1) * 2520);
        assert(min_eta_2520 == exp_eta_min_2520[static_cast<size_t>(r)]);
        assert(min_fb1 == exp_fwd_b1_min[static_cast<size_t>(r)]);
        if (r <= 3) assert(m22 == 0);
        if (r == 4) assert(c11 == 37387 && c12 == 1663 && c13 == 0 && c21 == 587 && c22 == 1 && sum_fwd == 39638);
        if (r == 5) {
            assert(s_r == 38806 && s_r1 == 321274);
            assert(c11 == 308331 && c12 == 13076 && c13 == 6 && c21 == 6365 && c22 == 76 && sum_fwd == 327854);
        }
        std::cout << "  Harmonic S(" << r << " -> " << (r + 1) << "): |S_r|=" << s_r
                  << " -> |S_{r+1}|=" << s_r1
                  << " | eta_min=" << std::fixed << std::setprecision(4) << (double(min_eta_2520) / 2520.0)
                  << " | fwd_b1_min=" << min_fb1 << " | (>=2 -> >=2) edges=" << m22 << "\n";
    }
}

} // namespace

int main(int argc, char** argv) {
    bool full_mode = false;
    bool big_mode = false;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--full") == 0) full_mode = true;
        else if (std::strcmp(argv[i], "--big") == 0) { full_mode = true; big_mode = true; }
    }
    run_part1_base_curvature_audit();
    run_part2_syllable_tower_and_radial_audit(full_mode);
    run_part3_injectivity_and_overlaps(full_mode);
    run_part4_model3125_cover_homology();
    run_part5_stage0_witness_and_kuznetsov_j1(full_mode);
    run_part6_harmonic_expansion_and_control_cascade(full_mode, big_mode);
    std::cout << "\nALL CHECKS PASSED (" << (big_mode ? "--big" : (full_mode ? "--full" : "default fast")) << " mode).\n";
    return 0;
}
