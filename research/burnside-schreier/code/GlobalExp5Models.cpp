// gemini-6135, #103 (Refs #65)
// Self-contained exact verifier for higher-degree associative global-exponent-five models
// 1 + J / (I + J^(D+1)) over F_5 (D = 4, 5, 6; dimensions 780, 3905, 19530) of the index-25
// subgroup U = <y, [p,y], q_2, q_3, q_4>.
//
// Compile & run (keep assertions enabled; do not pass -DNDEBUG):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror code/GlobalExp5Models.cpp -o /tmp/GlobalExp5Models
//   /tmp/GlobalExp5Models          # default fast verification (D = 4, 5 + Seed65 subgroup D = 6)
//   /tmp/GlobalExp5Models --full   # also runs AllLen3 (22,750 norms, D = 5) and all-unit D = 6

#ifdef NDEBUG
#error "Assertions must remain enabled (do not compile with -DNDEBUG)."
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

static constexpr int RECIP[5] = {0, 1, 3, 2, 4};
static constexpr int POW5[8] = {1, 5, 25, 125, 625, 3125, 15625, 78125};

struct EdgeTracer {
    const std::string letters = "abcdeABCDE";
    const std::vector<int> tree = {10, 14, 4, 22};
    std::vector<int> edges;

    EdgeTracer() {
        for (int j = 1; j <= 25; ++j) {
            if (std::find(tree.begin(), tree.end(), j) == tree.end()) edges.push_back(j);
        }
        assert(edges.size() == 21);
    }

    bool is_tree(int code) const {
        return std::find(tree.begin(), tree.end(), std::abs(code)) != tree.end();
    }

    std::vector<int> trace(int start, const std::string& w) const {
        int i = start;
        std::vector<int> path;
        for (char c : w) {
            auto pos = letters.find(c);
            assert(pos != std::string::npos);
            int l = static_cast<int>(pos);
            int j = l % 5;
            int k = (i + (l < 5 ? j : 5 - j)) % 5;
            int code = (l < 5) ? (5 * i + j + 1) : -(5 * k + j + 1);
            if (!is_tree(code)) path.push_back(code);
            i = k;
        }
        assert(i == start);
        return path;
    }

    std::string make_norm_word(const std::string& root, int step) const {
        std::string w;
        w.reserve(5 * root.size());
        for (int i = 0; i < 5; ++i) {
            for (char a : root) {
                int j = static_cast<int>(letters.find(a));
                w.push_back(letters[(j + i * step) % 5 + (j < 5 ? 0 : 5)]);
            }
        }
        return w;
    }

    std::vector<std::vector<int>> marker_defs() const {
        const std::vector<std::string> m = {"a", "BAba", "DcDe", "EdEa", "AeAb"};
        std::vector<std::vector<int>> out;
        for (int j = 0; j < 5; ++j) {
            auto p = trace(0, m[j]);
            p.push_back(-26 - j);
            out.push_back(std::move(p));
        }
        return out;
    }

    std::vector<std::vector<int>> seed65_equations() const {
        const std::vector<std::pair<std::string, int>> families = {
            {"A", 4}, {"A", 3}, {"A", 2}, {"A", 1}, {"AA", 4}, {"AA", 2},
            {"AB", 0}, {"Ac", 1}, {"d", 0}, {"aD", 2}, {"ac", 1}, {"aC", 1}, {"ad", 2}
        };
        std::vector<std::vector<int>> eqs;
        for (const auto& [root, step] : families) {
            std::string w = make_norm_word(root, step);
            for (int i = 0; i < 5; ++i) eqs.push_back(trace(i, w));
        }
        auto md = marker_defs();
        eqs.insert(eqs.end(), md.begin(), md.end());
        assert(eqs.size() == 70);
        return eqs;
    }

    std::vector<std::string> reduced_row_words(int max_len) const {
        std::vector<std::string> res;
        std::vector<std::string> cur = {""};
        for (int len = 1; len <= max_len; ++len) {
            std::vector<std::string> nxt;
            for (const auto& s : cur) {
                for (int idx = 0; idx < 10; ++idx) {
                    if (!s.empty()) {
                        int prev = static_cast<int>(letters.find(s.back()));
                        if ((prev + 5) % 10 == idx) continue;
                    }
                    std::string t = s + letters[idx];
                    nxt.push_back(t);
                    res.push_back(t);
                }
            }
            cur = std::move(nxt);
        }
        return res;
    }
};

struct TruncAlgebraSolver {
    int max_deg;
    std::vector<int> start;
    int size;
    int top_start;
    std::vector<uint8_t> deg_of;
    std::vector<std::vector<std::pair<int, uint8_t>>> basis;
    std::vector<std::vector<uint8_t>> top_dense;

    explicit TruncAlgebraSolver(int D) : max_deg(D) {
        start.resize(D + 2);
        for (int j = 0; j <= D + 1; ++j) start[j] = (POW5[j] - 1) / 4;
        size = start[D + 1];
        top_start = start[D];
        deg_of.assign(size, 0);
        for (int d = 1; d <= D; ++d) {
            for (int idx = start[d]; idx < start[d + 1]; ++idx) deg_of[idx] = static_cast<uint8_t>(d);
        }
        basis.resize(top_start);
        top_dense.resize(size - top_start);
    }

    std::vector<uint8_t> zero() const { return std::vector<uint8_t>(size, 0); }

    static void add_scaled(std::vector<uint8_t>& x, const std::vector<uint8_t>& y, int a = 1) {
        a = ((a % 5) + 5) % 5;
        if (!a) return;
        const int n = static_cast<int>(x.size());
        for (int i = 1; i < n; ++i) {
            if (y[i]) x[i] = static_cast<uint8_t>((x[i] + a * y[i]) % 5);
        }
    }

    std::vector<uint8_t> mul(const std::vector<uint8_t>& x, const std::vector<uint8_t>& y) const {
        auto z = zero();
        std::vector<std::pair<int, uint8_t>> xs, ys;
        xs.reserve(128);
        ys.reserve(128);
        int cap_xy = start[max_deg];
        for (int i = 1; i < cap_xy; ++i) {
            if (x[i]) xs.emplace_back(i, x[i]);
            if (y[i]) ys.emplace_back(i, y[i]);
        }
        if (xs.empty() || ys.empty()) return z;
        for (const auto& [j, yv] : ys) {
            int dj = deg_of[j];
            int p = POW5[dj];
            int end_i = start[max_deg + 1 - dj];
            for (const auto& [i, xv] : xs) {
                if (i >= end_i) break;
                int k = i * p + j;
                z[k] = static_cast<uint8_t>((z[k] + xv * yv) % 5);
            }
        }
        return z;
    }

    // Fast right/left multiplication by single variable X_m (m in 0..4, index m+1)
    std::vector<uint8_t> mul_right_var(const std::vector<uint8_t>& x, int m) const {
        auto z = zero();
        int end_i = start[max_deg];
        for (int i = 1; i < end_i; ++i) {
            if (x[i]) z[i * 5 + (m + 1)] = x[i];
        }
        return z;
    }

    std::vector<uint8_t> mul_left_var(int m, const std::vector<uint8_t>& x) const {
        auto z = zero();
        int end_j = start[max_deg];
        for (int j = 1; j < end_j; ++j) {
            if (x[j]) z[(m + 1) * POW5[deg_of[j]] + j] = x[j];
        }
        return z;
    }

    std::vector<uint8_t> unit_product(const std::vector<uint8_t>& x, const std::vector<uint8_t>& y) const {
        auto z = mul(x, y);
        add_scaled(z, x, 1);
        add_scaled(z, y, 1);
        return z;
    }

    std::vector<uint8_t> unit_inverse(const std::vector<uint8_t>& x) const {
        auto z = zero();
        for (int step = 0; step < max_deg; ++step) {
            auto t = mul(z, x);
            add_scaled(t, x, 1);
            z = zero();
            add_scaled(z, t, 4);
        }
        return z;
    }

    bool in_span(std::vector<uint8_t>& v, bool insert = false, int* first_pivot = nullptr, int min_idx = 1) {
        // Phase 1: sparse basis for degrees < max_deg (indices < top_start)
        for (int i = min_idx; i < top_start; ++i) {
            if (!v[i]) continue;
            int a = v[i];
            if (basis[i].empty()) {
                if (first_pivot) *first_pivot = i;
                if (insert) {
                    int inv_a = RECIP[a];
                    std::vector<std::pair<int, uint8_t>> sp;
                    for (int j = i; j < size; ++j) {
                        if (v[j]) sp.emplace_back(j, static_cast<uint8_t>((v[j] * inv_a) % 5));
                    }
                    basis[i] = std::move(sp);
                }
                return false;
            }
            int mult = 5 - a;
            for (const auto& [j, rj] : basis[i]) {
                v[j] = static_cast<uint8_t>((v[j] + mult * rj) % 5);
            }
        }
        // Phase 2: SIMD-friendly contiguous uint16_t reduction on top degree [top_start, size)
        const int top_len = size - top_start;
        int start_k = std::max(0, min_idx - top_start);
        bool any_nz = false;
        for (int k = start_k; k < top_len; ++k) {
            if (v[top_start + k]) { start_k = k; any_nz = true; break; }
        }
        if (!any_nz) {
            if (first_pivot) *first_pivot = -1;
            return true;
        }
        std::vector<uint16_t> buf(top_len, 0);
        for (int k = start_k; k < top_len; ++k) buf[k] = v[top_start + k];
        int ops = 0;
        for (int k = start_k; k < top_len; ++k) {
            uint16_t a = buf[k] % 5;
            if (!a) continue;
            if (top_dense[k].empty()) {
                if (first_pivot) *first_pivot = top_start + k;
                if (insert) {
                    uint16_t inv_a = static_cast<uint16_t>(RECIP[a]);
                    std::vector<uint8_t> row(top_len - k, 0);
                    for (int j = k; j < top_len; ++j) {
                        row[j - k] = static_cast<uint8_t>(((buf[j] % 5) * inv_a) % 5);
                    }
                    top_dense[k] = std::move(row);
                }
                return false;
            }
            uint16_t mult = static_cast<uint16_t>(5 - a);
            const uint8_t* rptr = top_dense[k].data();
            uint16_t* bptr = buf.data() + k;
            const int rem = top_len - k;
            for (int j = 0; j < rem; ++j) {
                bptr[j] = static_cast<uint16_t>(bptr[j] + mult * rptr[j]);
            }
            if (++ops == 3500) {
                for (int j = k + 1; j < top_len; ++j) buf[j] %= 5;
                ops = 0;
            }
        }
        if (first_pivot) *first_pivot = -1;
        return true;
    }

    void add_to_ideal(std::vector<uint8_t> v, int min_idx = 1) {
        std::vector<std::pair<std::vector<uint8_t>, int>> stack;
        stack.emplace_back(std::move(v), min_idx);
        while (!stack.empty()) {
            auto [cur, midx] = std::move(stack.back());
            stack.pop_back();
            int piv = -1;
            if (in_span(cur, true, &piv, midx)) continue;
            if (piv < 0 || deg_of[piv] == max_deg) continue;
            int nxt_min = start[deg_of[piv] + 1];
            for (int m = 0; m < 5; ++m) {
                stack.emplace_back(mul_right_var(cur, m), nxt_min);
                stack.emplace_back(mul_left_var(m, cur), nxt_min);
            }
        }
    }

    int rank() const {
        int r = 0;
        for (int i = 1; i < top_start; ++i) if (!basis[i].empty()) ++r;
        for (const auto& row : top_dense) if (!row.empty()) ++r;
        return r;
    }

    std::vector<int> quot_dims() const {
        std::vector<int> d(max_deg, 0);
        for (int k = 1; k < max_deg; ++k) {
            int cnt = 0;
            for (int i = start[k]; i < start[k + 1]; ++i) if (!basis[i].empty()) ++cnt;
            d[k - 1] = POW5[k] - cnt;
        }
        int top_cnt = 0;
        for (const auto& row : top_dense) if (!row.empty()) ++top_cnt;
        d[max_deg - 1] = POW5[max_deg] - top_cnt;
        return d;
    }

    void verify_ideal_closure() {
        for (int idx = 1; idx < start[max_deg]; ++idx) {
            if (basis[idx].empty()) continue;
            auto row = zero();
            for (const auto& [j, v] : basis[idx]) row[j] = v;
            int nxt_min = start[deg_of[idx] + 1];
            for (int m = 0; m < 5; ++m) {
                auto r1 = mul_right_var(row, m);
                auto r2 = mul_left_var(m, row);
                assert(in_span(r1, false, nullptr, nxt_min));
                assert(in_span(r2, false, nullptr, nxt_min));
            }
        }
    }
};

static std::vector<int> inv_word(const std::vector<int>& w) {
    std::vector<int> r(w.rbegin(), w.rend());
    for (int& x : r) x = -x;
    return r;
}

static std::vector<int> comm_word(const std::vector<int>& a, const std::vector<int>& b) {
    auto ia = inv_word(a), ib = inv_word(b);
    std::vector<int> out;
    out.reserve(ia.size() + ib.size() + a.size() + b.size());
    out.insert(out.end(), ia.begin(), ia.end());
    out.insert(out.end(), ib.begin(), ib.end());
    out.insert(out.end(), a.begin(), a.end());
    out.insert(out.end(), b.begin(), b.end());
    return out;
}

struct CaseResult {
    int rank;
    std::vector<int> dims;
    int kc_pivot;
    int kd_pivot;
    bool kc_eq_kd;
    bool gamma4_zero;
};

enum class LawMode {
    None,
    SubgroupExp5,
    UnitExp5
};

CaseResult run_case(const std::string& label,
                    int max_deg,
                    const EdgeTracer& tracer,
                    const std::vector<std::vector<int>>& base_seed,
                    const std::vector<std::vector<int>>& all_equations,
                    LawMode law_mode) {
    auto t0 = std::chrono::steady_clock::now();
    TruncAlgebraSolver S(max_deg);

    std::vector<std::vector<uint8_t>> value(31, S.zero());
    for (int j = 26; j <= 30; ++j) value[j][j - 25] = 1;

    const int n_edges = 21;
    const int n_eq0 = static_cast<int>(base_seed.size());
    std::vector<std::vector<int>> pivots(n_edges);
    for (int j = 0; j < n_eq0; ++j) {
        std::vector<int> v(n_edges + n_eq0, 0);
        for (int code : base_seed[j]) {
            if (std::abs(code) < 26) {
                auto it = std::find(tracer.edges.begin(), tracer.edges.end(), std::abs(code));
                assert(it != tracer.edges.end());
                int k = static_cast<int>(it - tracer.edges.begin());
                v[k] = (v[k] + 5 + (code > 0 ? 1 : -1)) % 5;
            }
        }
        v[n_edges + j] = 1;
        for (int k = 0; k < n_edges; ++k) {
            if (!v[k]) continue;
            int a = v[k];
            if (pivots[k].empty()) {
                pivots[k].resize(v.size());
                for (size_t t = 0; t < v.size(); ++t) pivots[k][t] = (v[t] * RECIP[a]) % 5;
                break;
            }
            for (size_t t = k; t < v.size(); ++t) v[t] = (v[t] + (5 - a) * pivots[k][t]) % 5;
        }
    }
    for (int k = 0; k < n_edges; ++k) assert(!pivots[k].empty());
    for (int i = n_edges - 1; i >= 0; --i) {
        for (int j = i + 1; j < n_edges; ++j) {
            if (pivots[i][j]) {
                int a = 5 - pivots[i][j];
                for (size_t t = j; t < pivots[i].size(); ++t) {
                    pivots[i][t] = (pivots[i][t] + a * pivots[j][t]) % 5;
                }
            }
        }
    }

    std::vector<std::vector<uint8_t>> inverted(31, S.zero());
    auto eval_word = [&](const std::vector<int>& w) {
        auto v = S.zero();
        for (int code : w) v = S.unit_product(v, code > 0 ? value[code] : inverted[-code]);
        return v;
    };

    for (int step = 0; step < max_deg; ++step) {
        for (int i = 1; i <= 30; ++i) inverted[i] = S.unit_inverse(value[i]);
        std::vector<std::vector<uint8_t>> errs(n_eq0);
        for (int j = 0; j < n_eq0; ++j) errs[j] = eval_word(base_seed[j]);
        for (int i = 0; i < n_edges; ++i) {
            int edge = tracer.edges[i];
            for (int j = 0; j < n_eq0; ++j) {
                int a = pivots[i][n_edges + j];
                if (a) S.add_scaled(value[edge], errs[j], 5 - a);
            }
        }
    }
    for (int i = 1; i <= 30; ++i) {
        inverted[i] = S.unit_inverse(value[i]);
        assert(S.unit_product(value[i], inverted[i]) == S.zero());
    }

    for (const auto& w : all_equations) S.add_to_ideal(eval_word(w));
    for (int i = 1; i <= 30; ++i) S.add_to_ideal(eval_word(std::vector<int>(5, i)));

    // Impose global exponent-5:
    // - At D = 4: (1 + z)^5 - 1 = z^5 in J^5 = 0 automatically.
    // - At D = 5: (1 + z_1 + z_{>=2})^5 - 1 = z_1^5 mod J^6; subgroup and all-unit laws coincide
    //             and kill z_1^5 for all 781 projective vectors z_1.
    // - At D = 6:
    //   * SubgroupExp5 imposes g^5 = 1 on the 5-generator subgroup <1 + X_1, ..., 1 + X_5>:
    //     for each of the 781 normalized c in P(F_5^5), kill (L(c) + Q(c))^5 mod J^7 from the
    //     ordered marker product prod_r (1 + X_r)^{c_r} = 1 + L(c) + Q(c) + O(J^3), plus the 10
    //     skew marker-commutator polarizations sum_{k=0}^4 L(c)^k (X_a X_b - X_b X_a) L(c)^{4-k}
    //     evaluated on 70 vectors c whose degree-4 monomials span Sym^4(F_5^5).
    //   * UnitExp5 imposes (1 + z)^5 = 1 on every algebra unit 1 + J/(I + J^7): kill z_1^5 plus
    //     all 781 * 25 degree-6 polarizations sum_{k=0}^4 z_1^k (X_a X_b) z_1^{4-k}.
    if (max_deg >= 5 && law_mode != LawMode::None) {
        std::vector<std::array<int, 5>> proj_c;
        proj_c.reserve(781);
        for (int mask = 1; mask < 3125; ++mask) {
            int tmp = mask;
            std::array<int, 5> c{};
            int first_nz = -1;
            for (int r = 0; r < 5; ++r) {
                c[r] = tmp % 5;
                tmp /= 5;
                if (c[r] && first_nz < 0) first_nz = c[r];
            }
            if (first_nz == 1) proj_c.push_back(c);
        }
        assert(proj_c.size() == 781);

        struct Quad { int d1, d2, d3, d4, w; };

        // For D = 6, pick 70 vectors c whose degree-4 monomials span Sym^4(F_5^5) (dim = binom(8, 4) = 70)
        std::vector<std::array<int, 5>> sym4_c;
        if (max_deg == 6) {
            std::vector<std::array<int, 4>> mon4;
            for (int a = 0; a < 5; ++a)
                for (int b = a; b < 5; ++b)
                    for (int d = b; d < 5; ++d)
                        for (int e = d; e < 5; ++e)
                            mon4.push_back({a, b, d, e});
            assert(mon4.size() == 70);

            std::vector<std::vector<int>> sym4_piv(70);
            sym4_c.reserve(70);
            for (const auto& c : proj_c) {
                std::vector<int> row(70, 0);
                for (int m = 0; m < 70; ++m) {
                    const auto& idx = mon4[m];
                    row[m] = (c[idx[0]] * c[idx[1]] * c[idx[2]] * c[idx[3]]) % 5;
                }
                for (int col = 0; col < 70; ++col) {
                    if (!row[col]) continue;
                    int a = row[col];
                    if (sym4_piv[col].empty()) {
                        sym4_piv[col].resize(70);
                        for (int j = col; j < 70; ++j) sym4_piv[col][j] = (row[j] * RECIP[a]) % 5;
                        sym4_c.push_back(c);
                        break;
                    }
                    int mult = 5 - a;
                    for (int j = col; j < 70; ++j) row[j] = (row[j] + mult * sym4_piv[col][j]) % 5;
                }
                if (sym4_c.size() == 70) break;
            }
            assert(sym4_c.size() == 70);
        }

        if (max_deg == 6 && law_mode == LawMode::SubgroupExp5) {
            struct QTerm { int a, b, w; };
            for (const auto& c : proj_c) {
                std::vector<std::pair<int, int>> nz;
                for (int r = 0; r < 5; ++r) if (c[r]) nz.emplace_back(r + 1, c[r]);

                std::vector<QTerm> q_terms;
                for (int r = 0; r < 5; ++r) {
                    int bin2 = (c[r] * (c[r] + 4) * 3) % 5;
                    if (bin2) q_terms.push_back({r + 1, r + 1, bin2});
                    for (int s = r + 1; s < 5; ++s) {
                        int cs = (c[r] * c[s]) % 5;
                        if (cs) q_terms.push_back({r + 1, s + 1, cs});
                    }
                }

                std::vector<Quad> quads;
                for (auto [i1, c1] : nz)
                    for (auto [i2, c2] : nz)
                        for (auto [i3, c3] : nz)
                            for (auto [i4, c4] : nz)
                                quads.push_back({i1, i2, i3, i4, (c1 * c2 * c3 * c4) % 5});

                auto v56 = S.zero();
                for (const auto& q : quads) {
                    for (auto [i5, c5] : nz) {
                        int idx5 = (((q.d1 * 5 + q.d2) * 5 + q.d3) * 5 + q.d4) * 5 + i5;
                        v56[idx5] = static_cast<uint8_t>((v56[idx5] + q.w * c5) % 5);
                    }
                    for (const auto& qt : q_terms) {
                        int w = (q.w * qt.w) % 5;
                        int idx0 = (((((qt.a * 5 + qt.b) * 5 + q.d1) * 5 + q.d2) * 5 + q.d3) * 5 + q.d4);
                        int idx1 = (((((q.d1 * 5 + qt.a) * 5 + qt.b) * 5 + q.d2) * 5 + q.d3) * 5 + q.d4);
                        int idx2 = (((((q.d1 * 5 + q.d2) * 5 + qt.a) * 5 + qt.b) * 5 + q.d3) * 5 + q.d4);
                        int idx3 = (((((q.d1 * 5 + q.d2) * 5 + q.d3) * 5 + qt.a) * 5 + qt.b) * 5 + q.d4);
                        int idx4 = (((((q.d1 * 5 + q.d2) * 5 + q.d3) * 5 + q.d4) * 5 + qt.a) * 5 + qt.b);
                        v56[idx0] = static_cast<uint8_t>((v56[idx0] + w) % 5);
                        v56[idx1] = static_cast<uint8_t>((v56[idx1] + w) % 5);
                        v56[idx2] = static_cast<uint8_t>((v56[idx2] + w) % 5);
                        v56[idx3] = static_cast<uint8_t>((v56[idx3] + w) % 5);
                        v56[idx4] = static_cast<uint8_t>((v56[idx4] + w) % 5);
                    }
                }
                S.add_to_ideal(std::move(v56), S.start[5]);
            }

            std::vector<uint8_t> v6(S.size, 0);
            for (const auto& c : sym4_c) {
                std::vector<std::pair<int, int>> nz;
                for (int r = 0; r < 5; ++r) if (c[r]) nz.emplace_back(r + 1, c[r]);
                std::vector<Quad> quads;
                for (auto [i1, c1] : nz)
                    for (auto [i2, c2] : nz)
                        for (auto [i3, c3] : nz)
                            for (auto [i4, c4] : nz)
                                quads.push_back({i1, i2, i3, i4, (c1 * c2 * c3 * c4) % 5});

                for (int a = 1; a <= 5; ++a) {
                    for (int b = a + 1; b <= 5; ++b) {
                        std::fill(v6.begin() + S.start[6], v6.end(), 0);
                        for (const auto& q : quads) {
                            int nw = (5 - q.w) % 5;
                            int p0 = (((((a * 5 + b) * 5 + q.d1) * 5 + q.d2) * 5 + q.d3) * 5 + q.d4);
                            int p1 = (((((q.d1 * 5 + a) * 5 + b) * 5 + q.d2) * 5 + q.d3) * 5 + q.d4);
                            int p2 = (((((q.d1 * 5 + q.d2) * 5 + a) * 5 + b) * 5 + q.d3) * 5 + q.d4);
                            int p3 = (((((q.d1 * 5 + q.d2) * 5 + q.d3) * 5 + a) * 5 + b) * 5 + q.d4);
                            int p4 = (((((q.d1 * 5 + q.d2) * 5 + q.d3) * 5 + q.d4) * 5 + a) * 5 + b);
                            int n0 = (((((b * 5 + a) * 5 + q.d1) * 5 + q.d2) * 5 + q.d3) * 5 + q.d4);
                            int n1 = (((((q.d1 * 5 + b) * 5 + a) * 5 + q.d2) * 5 + q.d3) * 5 + q.d4);
                            int n2 = (((((q.d1 * 5 + q.d2) * 5 + b) * 5 + a) * 5 + q.d3) * 5 + q.d4);
                            int n3 = (((((q.d1 * 5 + q.d2) * 5 + q.d3) * 5 + b) * 5 + a) * 5 + q.d4);
                            int n4 = (((((q.d1 * 5 + q.d2) * 5 + q.d3) * 5 + q.d4) * 5 + b) * 5 + a);
                            v6[p0] = static_cast<uint8_t>((v6[p0] + q.w) % 5);
                            v6[p1] = static_cast<uint8_t>((v6[p1] + q.w) % 5);
                            v6[p2] = static_cast<uint8_t>((v6[p2] + q.w) % 5);
                            v6[p3] = static_cast<uint8_t>((v6[p3] + q.w) % 5);
                            v6[p4] = static_cast<uint8_t>((v6[p4] + q.w) % 5);
                            v6[n0] = static_cast<uint8_t>((v6[n0] + nw) % 5);
                            v6[n1] = static_cast<uint8_t>((v6[n1] + nw) % 5);
                            v6[n2] = static_cast<uint8_t>((v6[n2] + nw) % 5);
                            v6[n3] = static_cast<uint8_t>((v6[n3] + nw) % 5);
                            v6[n4] = static_cast<uint8_t>((v6[n4] + nw) % 5);
                        }
                        S.in_span(v6, true, nullptr, S.start[6]);
                    }
                }
            }
        } else {
            // Compute z_1^5 directly in degree 5 (indices 781..3905)
            for (const auto& c : proj_c) {
                std::vector<std::pair<int, int>> nz;
                for (int r = 0; r < 5; ++r) if (c[r]) nz.emplace_back(r + 1, c[r]);
                auto v5 = S.zero();
                for (auto [i1, c1] : nz)
                    for (auto [i2, c2] : nz)
                        for (auto [i3, c3] : nz)
                            for (auto [i4, c4] : nz)
                                for (auto [i5, c5] : nz) {
                                    int idx = (((i1 * 5 + i2) * 5 + i3) * 5 + i4) * 5 + i5;
                                    int prod = (c1 * c2 * c3 * c4 * c5) % 5;
                                    v5[idx] = static_cast<uint8_t>((v5[idx] + prod) % 5);
                                }
                S.add_to_ideal(std::move(v5), S.start[5]);
            }

            if (max_deg == 6) {
                assert(law_mode == LawMode::UnitExp5);
                // Fast direct degree-6 insertion of sum_{k=0}^4 z_1^k (X_a X_b) z_1^{4-k} on the 70 Sym^4 basis vectors
                std::vector<uint8_t> v6(S.size, 0);
                for (const auto& c : sym4_c) {
                    std::vector<std::pair<int, int>> nz;
                    for (int r = 0; r < 5; ++r) if (c[r]) nz.emplace_back(r + 1, c[r]);
                    std::vector<Quad> quads;
                    for (auto [i1, c1] : nz)
                        for (auto [i2, c2] : nz)
                            for (auto [i3, c3] : nz)
                                for (auto [i4, c4] : nz)
                                    quads.push_back({i1, i2, i3, i4, (c1 * c2 * c3 * c4) % 5});

                    for (int a = 1; a <= 5; ++a) {
                        for (int b = 1; b <= 5; ++b) {
                            std::fill(v6.begin() + S.start[6], v6.end(), 0);
                            for (const auto& q : quads) {
                                int idx0 = (((((a * 5 + b) * 5 + q.d1) * 5 + q.d2) * 5 + q.d3) * 5 + q.d4);
                                int idx1 = (((((q.d1 * 5 + a) * 5 + b) * 5 + q.d2) * 5 + q.d3) * 5 + q.d4);
                                int idx2 = (((((q.d1 * 5 + q.d2) * 5 + a) * 5 + b) * 5 + q.d3) * 5 + q.d4);
                                int idx3 = (((((q.d1 * 5 + q.d2) * 5 + q.d3) * 5 + a) * 5 + b) * 5 + q.d4);
                                int idx4 = (((((q.d1 * 5 + q.d2) * 5 + q.d3) * 5 + q.d4) * 5 + a) * 5 + b);
                                v6[idx0] = static_cast<uint8_t>((v6[idx0] + q.w) % 5);
                                v6[idx1] = static_cast<uint8_t>((v6[idx1] + q.w) % 5);
                                v6[idx2] = static_cast<uint8_t>((v6[idx2] + q.w) % 5);
                                v6[idx3] = static_cast<uint8_t>((v6[idx3] + q.w) % 5);
                                v6[idx4] = static_cast<uint8_t>((v6[idx4] + q.w) % 5);
                            }
                            S.in_span(v6, true, nullptr, S.start[6]);
                        }
                    }
                }
            }
        }
    }

    // Independently verify two-sided ideal closure (full basis check for D <= 5) and all defining equations
    if (max_deg <= 5) S.verify_ideal_closure();
    for (const auto& w : all_equations) {
        auto ew = eval_word(w);
        assert(S.in_span(ew));
    }

    std::vector<int> c = {28}, d = {29};
    auto K = comm_word(c, d);
    auto Kc = comm_word(K, c);
    auto Kd = comm_word(K, d);
    auto Kc_invKd = Kc;
    auto iKd = inv_word(Kd);
    Kc_invKd.insert(Kc_invKd.end(), iKd.begin(), iKd.end());

    auto check_w = [&](const std::vector<int>& w) {
        auto val = eval_word(w);
        int piv = -1;
        bool z = S.in_span(val, false, &piv);
        return std::make_pair(z, piv);
    };

    auto [k_z, k_p] = check_w(K);
    auto [kc_z, kc_p] = check_w(Kc);
    auto [kd_z, kd_p] = check_w(Kd);
    auto [eq_z, _] = check_w(Kc_invKd);
    assert(!k_z && k_p == 49);

    bool g4_zero = true;
    for (const auto& w4 : {comm_word(Kc, c), comm_word(Kc, d), comm_word(Kd, c), comm_word(Kd, d)}) {
        if (!check_w(w4).first) g4_zero = false;
    }

    auto dims = S.quot_dims();
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[" << label << " | D=" << max_deg << "] rank=" << S.rank() << "/" << (S.size - 1) << " dims=[";
    for (size_t i = 0; i < dims.size(); ++i) std::cout << (i ? "," : "") << dims[i];
    std::cout << "] (" << secs << "s) | [K,c]=" << (kc_z ? "0" : "NZ@" + std::to_string(kc_p))
              << " [K,d]=" << (kd_z ? "0" : "NZ@" + std::to_string(kd_p))
              << " eq=" << (eq_z ? "YES" : "NO")
              << " gamma4(V)=" << (g4_zero ? "0" : "NZ") << "\n" << std::flush;

    return {S.rank(), dims, kc_p, kd_p, eq_z, g4_zero};
}

int main(int argc, char** argv) {
    bool full = (argc > 1 && (std::string(argv[1]) == "--full" || std::string(argv[1]) == "--len3"));
    EdgeTracer tracer;
    auto seed65 = tracer.seed65_equations();

    auto seed65_aB = seed65;
    {
        std::string w = tracer.make_norm_word("aB", 3);
        for (int i = 0; i < 5; ++i) seed65_aB.push_back(tracer.trace(i, w));
    }

    auto all_len2 = seed65;
    for (const auto& root : tracer.reduced_row_words(2)) {
        for (int step = 0; step < 5; ++step) {
            std::string w = tracer.make_norm_word(root, step);
            for (int i = 0; i < 5; ++i) all_len2.push_back(tracer.trace(i, w));
        }
    }

    auto all_len2_wmix = all_len2;
    {
        std::string w = tracer.make_norm_word("aab", 3);
        for (int i = 0; i < 5; ++i) all_len2_wmix.push_back(tracer.trace(i, w));
    }

    // D = 4 baseline reproduction
    auto r4_seed = run_case("Seed65", 4, tracer, seed65, seed65, LawMode::None);
    assert(r4_seed.rank == 459 && r4_seed.kc_pivot == 279 && r4_seed.kc_eq_kd && r4_seed.gamma4_zero);
    auto r4_ab = run_case("Seed65+aB3", 4, tracer, seed65, seed65_aB, LawMode::None);
    assert(r4_ab.rank == 460 && r4_ab.kc_pivot == -1);

    // D = 5 exact global-exponent-5 models (dim 3,905; subgroup and all-unit laws coincide)
    auto r5_seed = run_case("Seed65", 5, tracer, seed65, seed65, LawMode::SubgroupExp5);
    assert(r5_seed.rank == 2921 && r5_seed.kc_pivot == 279 && r5_seed.kc_eq_kd && r5_seed.gamma4_zero);

    auto r5_ab = run_case("Seed65+aB3", 5, tracer, seed65, seed65_aB, LawMode::SubgroupExp5);
    assert(r5_ab.rank == 2928 && r5_ab.kc_pivot == 1304 && r5_ab.kc_eq_kd && r5_ab.gamma4_zero);

    auto r5_l2 = run_case("AllLen2_2500", 5, tracer, seed65, all_len2, LawMode::SubgroupExp5);
    assert(r5_l2.rank == 2974 && r5_l2.kc_pivot == 1304 && r5_l2.kc_eq_kd && r5_l2.gamma4_zero);

    auto r5_wm = run_case("AllLen2+Wmix", 5, tracer, seed65, all_len2_wmix, LawMode::SubgroupExp5);
    assert(r5_wm.rank == 3008 && r5_wm.kc_pivot == -1 && r5_wm.gamma4_zero);

    // D = 6 subgroup-exact exponent-5 model on Seed65 (dim 19,530): establishes [K,c] = [K,d] != 0
    // and gamma_4(V) = 0 in the genuine Jennings augmentation quotient of the 5-generator subgroup.
    const std::vector<int> expected_d6_sub = {5, 20, 70, 226, 663, 1840};
    auto r6_sub = run_case("Seed65_SubgroupExp5", 6, tracer, seed65, seed65, LawMode::SubgroupExp5);
    assert(r6_sub.rank == 16706 && r6_sub.dims == expected_d6_sub &&
           r6_sub.kc_pivot == 279 && r6_sub.kd_pivot == 279 && r6_sub.kc_eq_kd && r6_sub.gamma4_zero);

    if (full) {
        auto all_len3 = seed65;
        for (const auto& root : tracer.reduced_row_words(3)) {
            for (int step = 0; step < 5; ++step) {
                std::string w = tracer.make_norm_word(root, step);
                for (int i = 0; i < 5; ++i) all_len3.push_back(tracer.trace(i, w));
            }
        }
        auto r5_l3 = run_case("AllLen3_22750", 5, tracer, seed65, all_len3, LawMode::SubgroupExp5);
        assert(r5_l3.rank == 3055 && r5_l3.kc_pivot == -1);

        // Stronger D = 6 all-unit exponent-5 quotient on Seed65 (dim 19,530).
        const std::vector<int> expected_d6_unit = {5, 20, 70, 226, 663, 1746};
        auto r6_unit = run_case("Seed65_UnitExp5", 6, tracer, seed65, seed65, LawMode::UnitExp5);
        assert(r6_unit.rank == 16800 && r6_unit.dims == expected_d6_unit &&
               r6_unit.kc_pivot == 279 && r6_unit.kd_pivot == 279 && r6_unit.kc_eq_kd && r6_unit.gamma4_zero);
    }

    std::cout << "ALL GlobalExp5Models CHECKS PASSED!\n";
    return 0;
}
