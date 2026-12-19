// gemini-6135, #120
// Self-contained exact arbitrary-precision BigInt verifier for Level-1 derived-subgroup
// perfectness H_1(D_1'; Z) = D_1' / [D_1', D_1'] = 0 and non-PSL_2 simple-group quotients on:
//   - tw1_plus  : x_0 = a_0,        w_0 = a_1 a_0 a_2^{-1}
//   - tw1_minus : x_0 = a_0,        w_0 = a_1 a_0^{-1} a_2^{-1}
//   - tw2_plus  : x_0 = a_0,        w_0 = a_1 a_0^2 a_2^{-1}
//   - tw2_minus : x_0 = a_0,        w_0 = a_1 a_0^{-2} a_2^{-1}
//   - G_B38     : x_0 = a_1 a_0^{-1}, w_0 = a_0 a_1 a_3^{-1} a_0
//
// Level 1 imposes ONLY the 7 ambient relators:
//   u^5 = 1,   (a_0 u^{-k})^5 = 1  (k = 0..4),   [x_0, w_0] = 1.
//
// Compile & run (keep assertions enabled; do not pass -DNDEBUG):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror code/LevelOnePerfectness.cpp \
//       -o /tmp/LevelOnePerfectness
//   /tmp/LevelOnePerfectness          # default verification (~33s, includes A_10 and A_11)
//   /tmp/LevelOnePerfectness --full   # also scans all 4,790,016 double 5-cycles in A_12

#ifdef NDEBUG
#error "Assertions must remain enabled (do not compile with -DNDEBUG)."
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

// Arbitrary-precision signed integer in base 10^9 so zero integer overflow can occur.
struct BigInt {
    int sign = 0; // -1, 0, +1
    std::vector<uint32_t> d;
    static constexpr uint32_t BASE = 1000000000U;

    BigInt() = default;
    explicit BigInt(long long v) {
        if (v < 0) { sign = -1; v = -v; }
        else if (v > 0) { sign = 1; }
        while (v > 0) {
            d.push_back(static_cast<uint32_t>(v % BASE));
            v /= BASE;
        }
    }
    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) sign = 0;
    }
    bool is_zero() const { return sign == 0; }
    bool is_unit() const { return d.size() == 1 && d[0] == 1; }
    BigInt abs_val() const { BigInt r = *this; if (r.sign < 0) r.sign = 1; return r; }
    BigInt operator-() const { BigInt r = *this; r.sign = -r.sign; return r; }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (int i = static_cast<int>(a.d.size()) - 1; i >= 0; --i)
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        return 0;
    }
    bool operator==(const BigInt& o) const { return sign == o.sign && d == o.d; }

    static std::vector<uint32_t> add_abs(const std::vector<uint32_t>& a,
                                         const std::vector<uint32_t>& b) {
        size_t n = std::max(a.size(), b.size());
        std::vector<uint32_t> r(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry + (i < a.size() ? a[i] : 0ULL) + (i < b.size() ? b[i] : 0ULL);
            r[i] = static_cast<uint32_t>(s % BASE);
            carry = s / BASE;
        }
        if (carry) r.push_back(static_cast<uint32_t>(carry));
        return r;
    }
    static std::vector<uint32_t> sub_abs(const std::vector<uint32_t>& a,
                                         const std::vector<uint32_t>& b) {
        std::vector<uint32_t> r(a.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.size(); ++i) {
            int64_t s = static_cast<int64_t>(a[i])
                      - (i < b.size() ? static_cast<int64_t>(b[i]) : 0LL) - borrow;
            if (s < 0) { s += BASE; borrow = 1; } else borrow = 0;
            r[i] = static_cast<uint32_t>(s);
        }
        return r;
    }
    BigInt operator+(const BigInt& o) const {
        if (sign == 0) return o;
        if (o.sign == 0) return *this;
        BigInt r;
        if (sign == o.sign) { r.sign = sign; r.d = add_abs(d, o.d); }
        else {
            int c = cmp_abs(*this, o);
            if (c == 0) return BigInt(0);
            if (c > 0) { r.sign = sign; r.d = sub_abs(d, o.d); }
            else { r.sign = o.sign; r.d = sub_abs(o.d, d); }
        }
        r.trim();
        return r;
    }
    BigInt operator-(const BigInt& o) const { return *this + (-o); }
    BigInt operator*(const BigInt& o) const {
        if (sign == 0 || o.sign == 0) return BigInt(0);
        BigInt r;
        r.sign = sign * o.sign;
        r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0;
            for (size_t j = 0; j < o.d.size(); ++j) {
                uint64_t cur = r.d[i + j] + uint64_t(d[i]) * o.d[j] + carry;
                r.d[i + j] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            size_t k = i + o.d.size();
            while (carry) {
                uint64_t cur = r.d[k] + carry;
                r.d[k] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
                ++k;
            }
        }
        r.trim();
        return r;
    }
    static std::pair<BigInt, BigInt> divmod(const BigInt& a, const BigInt& b) {
        assert(!b.is_zero());
        if (cmp_abs(a, b) < 0) return {BigInt(0), a};
        BigInt q, rem;
        q.d.assign(a.d.size(), 0);
        BigInt abs_b = b.abs_val();
        for (int i = static_cast<int>(a.d.size()) - 1; i >= 0; --i) {
            if (!rem.is_zero()) rem.d.insert(rem.d.begin(), a.d[i]);
            else if (a.d[i] != 0) { rem.sign = 1; rem.d = {a.d[i]}; }
            uint32_t lo = 0, hi = BASE - 1, best = 0;
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                BigInt prod = abs_b * BigInt(mid);
                if (cmp_abs(prod, rem) <= 0) { best = mid; lo = mid + 1; }
                else { if (mid == 0) break; hi = mid - 1; }
            }
            q.d[i] = best;
            if (best > 0) rem = rem - abs_b * BigInt(best);
        }
        q.sign = a.sign * b.sign;
        q.trim();
        if (!rem.is_zero()) rem.sign = a.sign;
        rem.trim();
        assert(q * b + rem == a);
        return {q, rem};
    }
    std::string str() const {
        if (sign == 0) return "0";
        std::string s = (sign < 0 ? "-" : "") + std::to_string(d.back());
        for (int i = static_cast<int>(d.size()) - 2; i >= 0; --i) {
            std::string chunk = std::to_string(d[i]);
            s += std::string(9 - chunk.size(), '0') + chunk;
        }
        return s;
    }
};

static inline int inv_gen(int g) { return (g + 5) % 10; }

static std::vector<int> parse_word(const std::string& s) {
    const std::string alphabet = "abcdeABCDE";
    std::vector<int> out;
    for (char ch : s) {
        auto pos = alphabet.find(ch);
        assert(pos != std::string::npos);
        int g = static_cast<int>(pos);
        if (!out.empty() && out.back() == inv_gen(g)) out.pop_back();
        else out.push_back(g);
    }
    return out;
}

static std::vector<int> inv_word(const std::vector<int>& w) {
    std::vector<int> out;
    for (auto it = w.rbegin(); it != w.rend(); ++it) out.push_back(inv_gen(*it));
    return out;
}

static std::vector<int> comm_word(const std::vector<int>& x, const std::vector<int>& y) {
    auto ix = inv_word(x), iy = inv_word(y);
    std::vector<int> raw;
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
    for (int g : w) out.push_back(((g % 5 + k) % 5) + (g >= 5 ? 5 : 0));
    return out;
}

// Build the 14 row relators of D_1 = <a_0, ..., a_4> coming ONLY from the 7 Level-1 ambient
// relators u^5 = 1, (a_0 u^{-k})^5 = 1 (k = 0..4), and [x_0, w_0] = 1:
//   - 5 cyclic shifts of [x_0, w_0] = 1
//   - 5 fifth powers a_0^5 = ... = a_4^5 = 1
//   - 4 step norms a_0 a_k a_{2k} a_{3k} a_{4k} = 1 (k = 1..4).
static std::vector<std::vector<int>> build_level1_row_rels(const std::string& x0s,
                                                           const std::string& w0s) {
    auto x0 = parse_word(x0s), w0 = parse_word(w0s);
    std::vector<std::vector<int>> out;
    auto c0 = comm_word(x0, w0);
    for (int s = 0; s < 5; ++s) out.push_back(shift_word(c0, s));
    for (int g = 0; g < 5; ++g) out.push_back({g, g, g, g, g});
    for (int step = 1; step <= 4; ++step) {
        std::vector<int> nr;
        for (int j = 0; j < 5; ++j) nr.push_back((j * step) % 5);
        out.push_back(std::move(nr));
    }
    assert(out.size() == 14);
    return out;
}

// 1. Verify D_1 / D_1' ~= F_5^4 (625 cosets) and exact integer perfectness H_1(D_1'; Z) = 0!
static void verify_level1_Z_perfectness() {
    // First check D_1 / D_1' = Z^5 / <5 e_i, e_0+e_1+e_2+e_3+e_4, ab([x_0, w_0])> ~= F_5^4:
    // Every commutator [x_0, w_0] has zero abelianization in Z^5, the 5 fifth powers give 5 e_i,
    // and all 4 step norms (step = 1..4) abelianize to e_0 + e_1 + e_2 + e_3 + e_4!
    // Hence D_1 / D_1' is strictly isomorphic to F_5^4 (625 cosets, parameterized by
    // (v_0,v_1,v_2,v_3) with a_4 acting as (-1,-1,-1,-1) mod 5).
    std::vector<std::array<int, 4>> cosets(625);
    for (int i = 0; i < 625; ++i) {
        int t = i;
        for (int k = 0; k < 4; ++k) { cosets[i][k] = t % 5; t /= 5; }
    }
    auto to_idx = [](const std::array<int, 4>& v) {
        return v[0] + 5 * (v[1] + 5 * (v[2] + 5 * v[3]));
    };

    // Spanning tree of the 625-coset Schreier graph -> 625 * 5 - 624 = 2,501 Schreier generators
    std::vector<std::array<int, 5>> edge_var(625);
    for (auto& a : edge_var) a.fill(-1);
    std::vector<std::array<bool, 5>> is_tree(625);
    for (auto& a : is_tree) a.fill(false);
    for (int i = 1; i < 625; ++i) {
        int k = 3;
        while (k >= 0 && cosets[i][k] == 0) --k;
        auto prev = cosets[i];
        prev[k] -= 1;
        is_tree[to_idx(prev)][k] = true;
    }
    int n_vars = 0;
    for (int c = 0; c < 625; ++c)
        for (int g = 0; g < 5; ++g)
            if (!is_tree[c][g]) edge_var[c][g] = n_vars++;
    assert(n_vars == 2501);

    auto step_c = [&](int c, int g) {
        auto v = cosets[c];
        int base = g % 5, sgn = (g < 5) ? 1 : -1;
        if (base < 4) v[base] = (v[base] + sgn + 5) % 5;
        else for (int k = 0; k < 4; ++k) v[k] = (v[k] - sgn + 5) % 5;
        return to_idx(v);
    };

    const std::vector<std::tuple<std::string, std::string, std::string>> cases = {
        {"tw1_plus", "a", "baC"},
        {"tw1_minus", "a", "bAC"},
        {"tw2_plus", "a", "baaC"},
        {"tw2_minus", "a", "bAAC"},
        {"G_B38", "bA", "abDa"},
    };

    for (const auto& [name, x0, w0] : cases) {
        auto rels = build_level1_row_rels(x0, w0);
        std::vector<std::map<int, BigInt>> rows;
        for (const auto& r : rels) {
            for (int c = 0; c < 625; ++c) {
                int cur = c;
                std::map<int, long long> m;
                for (int g : r) {
                    int nxt = step_c(cur, g);
                    int var = (g < 5) ? edge_var[cur][g] : edge_var[nxt][g - 5];
                    if (var >= 0) m[var] += (g < 5 ? 1 : -1);
                    cur = nxt;
                }
                assert(cur == c);
                std::map<int, BigInt> mb;
                for (auto [col, val] : m) if (val != 0) mb[col] = BigInt(val);
                if (!mb.empty()) rows.push_back(std::move(mb));
            }
        }

        int n_rows = static_cast<int>(rows.size());
        std::vector<std::set<int>> col_rows(n_vars);
        for (int ri = 0; ri < n_rows; ++ri)
            for (const auto& [col, _] : rows[ri]) col_rows[col].insert(ri);

        std::vector<bool> row_used(n_rows, false), col_done(n_vars, false);
        int unit_pivots = 0;
        BigInt max_abs(1);

        // Stage A: sparse Markowitz unit-pivot (+-1) elimination over Z
        for (int step = 0; step < n_vars; ++step) {
            int best_r = -1, best_c = -1;
            long long best_markowitz = (1LL << 60);
            for (int ri = 0; ri < n_rows; ++ri) {
                if (row_used[ri] || rows[ri].empty()) continue;
                long long rdeg = static_cast<long long>(rows[ri].size()) - 1;
                if (rdeg == 0) {
                    const auto& [col, val] = *rows[ri].begin();
                    if (val.is_unit()) { best_r = ri; best_c = col; best_markowitz = 0; break; }
                }
                if (rdeg >= best_markowitz) continue;
                for (const auto& [col, val] : rows[ri]) {
                    if (!val.is_unit()) continue;
                    long long cdeg = static_cast<long long>(col_rows[col].size()) - 1;
                    long long score = rdeg * cdeg;
                    if (score < best_markowitz) {
                        best_markowitz = score;
                        best_r = ri;
                        best_c = col;
                        if (score == 0) break;
                    }
                }
                if (best_markowitz == 0) break;
            }
            if (best_r < 0) break;

            row_used[best_r] = true;
            col_done[best_c] = true;
            ++unit_pivots;
            int psign = rows[best_r][best_c].sign;
            assert(psign == 1 || psign == -1);

            std::vector<int> targets(col_rows[best_c].begin(), col_rows[best_c].end());
            for (const auto& [col, _] : rows[best_r]) col_rows[col].erase(best_r);

            for (int ori : targets) {
                if (ori == best_r || row_used[ori]) continue;
                auto it = rows[ori].find(best_c);
                if (it == rows[ori].end()) continue;
                BigInt factor = (psign == 1) ? it->second : -(it->second);
                for (const auto& [col, bval] : rows[best_r]) {
                    if (col == best_c) {
                        rows[ori].erase(best_c);
                        col_rows[best_c].erase(ori);
                    } else {
                        auto oit = rows[ori].find(col);
                        BigInt cur_v = (oit == rows[ori].end()) ? BigInt(0) : oit->second;
                        BigInt nv = cur_v - factor * bval;
                        if (nv.is_zero()) {
                            if (oit != rows[ori].end()) {
                                rows[ori].erase(oit);
                                col_rows[col].erase(ori);
                            }
                        } else {
                            if (oit == rows[ori].end()) col_rows[col].insert(ori);
                            if (BigInt::cmp_abs(max_abs, nv) < 0) max_abs = nv.abs_val();
                            rows[ori][col] = std::move(nv);
                        }
                    }
                }
            }
            rows[best_r].clear();
        }

        // Stage B: total (row, col) min-|val| unimodular Euclidean reduction on <= 36 cols!
        // Any subset of valid integer relator rows whose Z-row-span equals Z^{rem} certifies
        // H_1(D_1'; Z) = 0; sorting by sparsity & magnitude and taking the 160 shortest
        // rows keeps intermediate BigInt entries small and replay time fast.
        int rem = n_vars - unit_pivots;
        if (rem > 0) {
            std::vector<int> rem_cols;
            for (int c = 0; c < n_vars; ++c) if (!col_done[c]) rem_cols.push_back(c);
            std::vector<std::vector<BigInt>> all_rem_rows;
            for (int ri = 0; ri < n_rows; ++ri) {
                if (row_used[ri] || rows[ri].empty()) continue;
                std::vector<BigInt> v(rem, BigInt(0));
                bool any = false;
                for (int j = 0; j < rem; ++j) {
                    auto it = rows[ri].find(rem_cols[j]);
                    if (it != rows[ri].end()) { v[j] = it->second; any = true; }
                }
                if (any) all_rem_rows.push_back(std::move(v));
            }
            auto row_key = [](const std::vector<BigInt>& v) {
                int nnz = 0;
                size_t max_limbs = 0;
                uint32_t top_limb = 0;
                for (const auto& x : v) if (!x.is_zero()) {
                    ++nnz;
                    bool gt = x.d.size() > max_limbs
                              || (x.d.size() == max_limbs && x.d.back() > top_limb);
                    if (gt) {
                        max_limbs = x.d.size();
                        top_limb = x.d.back();
                    }
                }
                return std::make_tuple(nnz, max_limbs, top_limb);
            };
            std::sort(all_rem_rows.begin(), all_rem_rows.end(),
                      [&](const auto& a, const auto& b) { return row_key(a) < row_key(b); });
            std::vector<std::vector<BigInt>> dense;
            size_t cap_rows = std::min<size_t>(all_rem_rows.size(), 160);
            dense.assign(all_rem_rows.begin(), all_rem_rows.begin() + cap_rows);
            int r_top = 0;
            for (int c_top = 0; c_top < rem; ++c_top) {
                while (true) {
                    // Pick globally smallest nonzero |dense[r][c]| across r >= r_top, c >= c_top!
                    int best_r = -1, best_c = -1;
                    for (int r = r_top; r < static_cast<int>(dense.size()); ++r) {
                        for (int c = c_top; c < rem; ++c) {
                            if (!dense[r][c].is_zero()) {
                                bool sm = best_r < 0
                                    || BigInt::cmp_abs(dense[r][c], dense[best_r][best_c]) < 0;
                                if (sm) {
                                    best_r = r;
                                    best_c = c;
                                    if (dense[r][c].is_unit()) break;
                                }
                            }
                        }
                        if (best_r >= 0 && dense[best_r][best_c].is_unit()) break;
                    }
                    assert(best_r >= 0);
                    if (best_r != r_top) std::swap(dense[r_top], dense[best_r]);
                    if (best_c != c_top) {
                        for (auto& row : dense) std::swap(row[c_top], row[best_c]);
                    }
                    bool any_other = false;
                    for (int r = r_top + 1; r < static_cast<int>(dense.size()); ++r) {
                        if (!dense[r][c_top].is_zero()) {
                            any_other = true;
                            auto [q, rem_v] = BigInt::divmod(dense[r][c_top], dense[r_top][c_top]);
                            (void)rem_v;
                            for (int j = c_top; j < rem; ++j) {
                                dense[r][j] = dense[r][j] - q * dense[r_top][j];
                                if (BigInt::cmp_abs(max_abs, dense[r][j]) < 0)
                                    max_abs = dense[r][j].abs_val();
                            }
                        }
                    }
                    if (!any_other) {
                        assert(dense[r_top][c_top].is_unit());
                        ++r_top;
                        break;
                    }
                }
            }
        }
        std::cout << "[H_1(D_1'; Z) = 0 | " << name << "] unit_pivots=" << unit_pivots
                  << "/2501 rem=" << rem << " all_2501_Z_pivots=1 max_abs="
                  << max_abs.str() << "\n";
    }
}

// 2. Single 5-cycles in S_n for ALL n >= 1 (reduced to S_9!) + Double 5-cycles in A_{10..12}
static void verify_symmetric_and_alternating_level1(bool full_a12) {
    // 2A) Single 5-cycles in S_n (all n >= 1):
    // Fix u = (0,1,2,3,4). Any single 5-cycle a_0 disjoint from {0..4} commutes with u,
    // so a_1 = a_0 and [a_0, a_1] = 1. Any single 5-cycle overlapping {0..4} moves <= 4 points
    // outside {0..4}; conjugating by a permutation fixing {0..4} pointwise maps its external
    // support into {5,6,7,8}, placing a_0 inside S_9 (C(9,5)*4! = 3,024 single 5-cycles).
    {
        using P9 = std::array<uint8_t, 9>;
        P9 idp{}, u{}, ui{};
        for (int i = 0; i < 9; ++i) idp[i] = u[i] = static_cast<uint8_t>(i);
        for (int k = 0; k < 5; ++k) u[k] = static_cast<uint8_t>((k + 1) % 5);
        for (int i = 0; i < 9; ++i) ui[u[i]] = static_cast<uint8_t>(i);
        auto pmul = [](const P9& a, const P9& b) {
            P9 r{}; for (int i = 0; i < 9; ++i) r[i] = b[a[i]]; return r;
        };
        auto is5 = [&](const P9& p) {
            P9 r = p;
            for (int s = 0; s < 4; ++s) r = pmul(r, p);
            return r == idp;
        };
        std::array<P9, 5> uip{};
        uip[0] = idp;
        for (int k = 1; k < 5; ++k) uip[k] = pmul(uip[k - 1], ui);

        int total = 0, lv1_all = 0, lv1_noncomm = 0;
        std::vector<int> mask = {0, 0, 0, 0, 1, 1, 1, 1, 1};
        do {
            std::array<int, 5> S{};
            int si = 0;
            for (int i = 0; i < 9; ++i) if (mask[i]) S[si++] = i;
            int perm[4] = {1, 2, 3, 4};
            do {
                P9 a0 = idp;
                int cyc[5] = {S[0], S[perm[0]], S[perm[1]], S[perm[2]], S[perm[3]]};
                for (int k = 0; k < 5; ++k) a0[cyc[k]] = static_cast<uint8_t>(cyc[(k + 1) % 5]);
                ++total;
                bool ok = true;
                for (int k = 1; k <= 4; ++k) if (!is5(pmul(a0, uip[k]))) { ok = false; break; }
                if (!ok) continue;
                ++lv1_all;
                P9 a1 = pmul(ui, pmul(a0, u));
                if (pmul(a0, a1) != pmul(a1, a0)) ++lv1_noncomm;
            } while (std::next_permutation(perm, perm + 4));
        } while (std::next_permutation(mask.begin(), mask.end()));
        assert(total == 3024 && lv1_all == 4 && lv1_noncomm == 0);
        std::cout << "[Single 5-cycles in S_n (all n >= 1 via S_9)] total=" << total
                  << " lv1_all=" << lv1_all << " lv1_noncomm=" << lv1_noncomm << "\n";
    }

    // 2B) Double 5-cycles in A_10, A_11 (and A_12 under --full):
    std::vector<int> degrees = {10, 11};
    if (full_a12) degrees.push_back(12);
    for (int N : degrees) {
        using P12 = std::array<uint8_t, 12>;
        P12 idp{}, u{}, ui{};
        for (int i = 0; i < 12; ++i) idp[i] = u[i] = static_cast<uint8_t>(i);
        for (int k = 0; k < 5; ++k) {
            u[k] = static_cast<uint8_t>((k + 1) % 5);
            u[5 + k] = static_cast<uint8_t>(5 + ((k + 1) % 5));
        }
        for (int i = 0; i < N; ++i) ui[u[i]] = static_cast<uint8_t>(i);

        auto pmul = [&](const P12& a, const P12& b) {
            P12 r = idp; for (int i = 0; i < N; ++i) r[i] = b[a[i]]; return r;
        };
        auto pinv = [&](const P12& a) {
            P12 r = idp; for (int i = 0; i < N; ++i) r[a[i]] = static_cast<uint8_t>(i); return r;
        };
        auto is5 = [&](const P12& p) {
            // Order divides 5 in S_N iff every cycle length is 1 or 5!
            uint16_t vis = 0;
            for (int i = 0; i < N; ++i) {
                if ((vis >> i) & 1) continue;
                int cur = i, len = 0;
                do {
                    vis |= static_cast<uint16_t>(1U << cur);
                    cur = p[cur];
                    ++len;
                } while (cur != i);
                if (len != 1 && len != 5) return false;
            }
            return true;
        };

        std::array<P12, 5> uip{};
        uip[0] = idp;
        for (int k = 1; k < 5; ++k) uip[k] = pmul(uip[k - 1], ui);

        long long total_d5 = 0, lv1_all = 0, lv1_noncomm = 0;
        std::array<long long, 5> hits{};

        std::vector<int> mask(N, 0);
        std::fill(mask.end() - 10, mask.end(), 1);
        do {
            std::array<int, 10> S{};
            int si = 0;
            for (int i = 0; i < N; ++i) if (mask[i]) S[si++] = i;
            std::vector<int> cmask = {0, 0, 0, 0, 0, 1, 1, 1, 1};
            do {
                std::array<int, 5> C1{}, C2{};
                C1[0] = S[0];
                int i1 = 1, i2 = 0;
                for (int i = 0; i < 9; ++i) {
                    if (cmask[i]) C1[i1++] = S[i + 1];
                    else C2[i2++] = S[i + 1];
                }
                int p1[4] = {1, 2, 3, 4};
                do {
                    int p2[4] = {1, 2, 3, 4};
                    do {
                        P12 a0 = idp;
                        int cyc1[5] = {C1[0], C1[p1[0]], C1[p1[1]], C1[p1[2]], C1[p1[3]]};
                        int cyc2[5] = {C2[0], C2[p2[0]], C2[p2[1]], C2[p2[2]], C2[p2[3]]};
                        for (int k = 0; k < 5; ++k) {
                            a0[cyc1[k]] = static_cast<uint8_t>(cyc1[(k + 1) % 5]);
                            a0[cyc2[k]] = static_cast<uint8_t>(cyc2[(k + 1) % 5]);
                        }
                        ++total_d5;
                        bool ok = true;
                        for (int k = 1; k <= 4; ++k) {
                            if (!is5(pmul(a0, uip[k]))) { ok = false; break; }
                        }
                        if (!ok) continue;
                        ++lv1_all;
                        P12 a1 = pmul(ui, pmul(a0, u));
                        if (pmul(a0, a1) == pmul(a1, a0)) continue;
                        ++lv1_noncomm;
                        std::array<P12, 5> ar{};
                        ar[0] = a0; ar[1] = a1;
                        for (int k = 2; k < 5; ++k) ar[k] = pmul(ui, pmul(ar[k - 1], u));
                        auto ia0 = pinv(ar[0]), ia2 = pinv(ar[2]), ia3 = pinv(ar[3]);
                        auto a0_2 = pmul(ar[0], ar[0]), ia0_2 = pinv(a0_2);
                        auto chk = [&](const P12& x, const P12& w) {
                            return pmul(x, w) == pmul(w, x);
                        };
                        if (chk(ar[0], pmul(ar[1], pmul(ar[0], ia2)))) ++hits[0];
                        if (chk(ar[0], pmul(ar[1], pmul(ia0, ia2)))) ++hits[1];
                        if (chk(ar[0], pmul(ar[1], pmul(a0_2, ia2)))) ++hits[2];
                        if (chk(ar[0], pmul(ar[1], pmul(ia0_2, ia2)))) ++hits[3];
                        auto w_b38 = pmul(ar[0], pmul(ar[1], pmul(ia3, ar[0])));
                        if (chk(pmul(ar[1], ia0), w_b38)) ++hits[4];
                    } while (std::next_permutation(p2, p2 + 4));
                } while (std::next_permutation(p1, p1 + 4));
            } while (std::next_permutation(cmask.begin(), cmask.end()));
        } while (std::next_permutation(mask.begin(), mask.end()));

        long long expected_total = (N == 10 ? 72576LL : (N == 11 ? 798336LL : 4790016LL));
        assert(total_d5 == expected_total && lv1_all == 16 && lv1_noncomm == 0);
        std::cout << "[Double 5-cycles in A_" << N << "] total=" << total_d5
                  << " lv1_all=" << lv1_all << " lv1_noncomm=" << lv1_noncomm
                  << " hits(tw1+,tw1-,tw2+,tw2-,B38)=(" << hits[0] << "," << hits[1] << ","
                  << hits[2] << "," << hits[3] << "," << hits[4] << ")\n";
    }
}

// 3. Non-PSL_2 Lie-type simple groups: PSL_3(F_4), PSL_3(F_5) ~= SL_3(F_5), and PSp_4(F_3)
static void verify_lie_simple_groups() {
    // 3A) PSL_3(F_4) (order 20,160; 8,064 order-5 elements; 600 noncommuting A0 per fixed U,
    //     giving 8,064 * 600 = 4,838,400 ordered pairs (u, a0) via GL_3(F_4) + F_4-Frobenius)
    {
        static constexpr int ADD4[4][4] = {{0,1,2,3},{1,0,3,2},{2,3,0,1},{3,2,1,0}};
        static constexpr int MUL4[4][4] = {{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
        static constexpr int INV4[4]    = {0, 1, 3, 2};
        using M3 = std::array<uint8_t, 9>;
        const M3 I3 = {1,0,0, 0,1,0, 0,0,1};
        auto mm4 = [](const M3& a, const M3& b) {
            M3 c{};
            for (int r = 0; r < 3; ++r)
                for (int k = 0; k < 3; ++k) if (a[3*r+k])
                    for (int col = 0; col < 3; ++col) {
                        int prod = MUL4[a[3 * r + k]][b[3 * k + col]];
                        c[3 * r + col] = static_cast<uint8_t>(ADD4[c[3 * r + col]][prod]);
                    }
            return c;
        };
        auto det4 = [](const M3& m) {
            int t0 = MUL4[m[0]][ADD4[MUL4[m[4]][m[8]]][MUL4[m[5]][m[7]]]];
            int t1 = MUL4[m[1]][ADD4[MUL4[m[3]][m[8]]][MUL4[m[5]][m[6]]]];
            int t2 = MUL4[m[2]][ADD4[MUL4[m[3]][m[7]]][MUL4[m[4]][m[6]]]];
            return ADD4[ADD4[t0][t1]][t2];
        };
        auto is_scalar4 = [](const M3& m) {
            uint8_t s = m[0];
            return s != 0 && m == M3{s,0,0, 0,s,0, 0,0,s};
        };
        auto mp4 = [&](M3 m, int e) {
            M3 r = I3;
            for (int i = 0; i < e; ++i) r = mm4(r, m);
            return r;
        };
        auto pack_canon = [](const M3& m) -> uint32_t {
            int inv = 1;
            for (int i = 0; i < 9; ++i) if (m[i]) { inv = INV4[m[i]]; break; }
            uint32_t code = 0;
            for (int i = 0; i < 9; ++i) code = (code << 2) | static_cast<uint32_t>(MUL4[m[i]][inv]);
            return code;
        };

        std::vector<M3> ord5;
        for (int mask = 0; mask < (1 << 18); ++mask) {
            M3 m{};
            int tmp = mask;
            for (int i = 0; i < 9; ++i) { m[i] = static_cast<uint8_t>(tmp & 3); tmp >>= 2; }
            if (det4(m) != 1 || m == I3) continue;
            if (mp4(m, 5) == I3) ord5.push_back(m);
        }
        assert(ord5.size() == 8064);

        M3 U{};
        for (const auto& m : ord5) if (ADD4[ADD4[m[0]][m[4]]][m[8]] == 3) { U = m; break; }
        M3 Ui = mp4(U, 4);
        std::array<M3, 5> Uip{};
        Uip[0] = I3;
        for (int k = 1; k < 5; ++k) Uip[k] = mm4(Uip[k - 1], Ui);

        int lv1_all = 0, lv1_noncomm = 0, sl3_exact = 0, epimorphisms = 0;
        std::array<int, 5> hits{};
        std::vector<uint32_t> vis_stamp(1 << 18, 0);
        uint32_t stamp = 0;
        std::vector<M3> bfs_q;
        bfs_q.reserve(20160);

        for (const auto& A0 : ord5) {
            bool ok_psl = true, ok_sl = true;
            for (int k = 1; k <= 4; ++k) {
                M3 p5 = mp4(mm4(A0, Uip[k]), 5);
                if (!is_scalar4(p5)) { ok_psl = false; break; }
                if (p5 != I3) ok_sl = false;
            }
            if (!ok_psl) continue;
            ++lv1_all;
            M3 A1 = mm4(Ui, mm4(A0, U));
            if (is_scalar4(mm4(mm4(mp4(A0, 4), mp4(A1, 4)), mm4(A0, A1)))) continue;
            ++lv1_noncomm;
            if (ok_sl) ++sl3_exact;

            // Flat-bitmap BFS in PSL_3(F_4) to verify |<U, A0>| == 20,160!
            ++stamp;
            bfs_q.clear();
            bfs_q.push_back(I3);
            vis_stamp[pack_canon(I3)] = stamp;
            std::array<M3, 2> gens = {U, A0};
            for (size_t qi = 0; qi < bfs_q.size(); ++qi) {
                for (const auto& g : gens) {
                    M3 nxt = mm4(bfs_q[qi], g);
                    uint32_t code = pack_canon(nxt);
                    if (vis_stamp[code] != stamp) {
                        vis_stamp[code] = stamp;
                        bfs_q.push_back(nxt);
                    }
                }
            }
            if (bfs_q.size() == 20160) ++epimorphisms;

            std::array<M3, 5> A{};
            A[0] = A0; A[1] = A1;
            for (int k = 2; k < 5; ++k) A[k] = mm4(Ui, mm4(A[k - 1], U));
            auto inv4 = [&](const M3& m) { return mp4(m, 4); };
            auto comm_p = [&](const M3& x, const M3& w) {
                M3 xw = mm4(x, w), wx = mm4(w, x);
                for (uint8_t s : {1, 2, 3}) {
                    M3 swx{};
                    for (int i = 0; i < 9; ++i) swx[i] = static_cast<uint8_t>(MUL4[s][wx[i]]);
                    if (xw == swx) return true;
                }
                return false;
            };
            if (comm_p(A[0], mm4(A[1], mm4(A[0], inv4(A[2]))))) ++hits[0];
            if (comm_p(A[0], mm4(A[1], mm4(inv4(A[0]), inv4(A[2]))))) ++hits[1];
            if (comm_p(A[0], mm4(A[1], mm4(mm4(A[0], A[0]), inv4(A[2]))))) ++hits[2];
            if (comm_p(A[0], mm4(A[1], mm4(mm4(inv4(A[0]), inv4(A[0])), inv4(A[2]))))) ++hits[3];
            auto w_b38 = mm4(A[0], mm4(A[1], mm4(inv4(A[3]), A[0])));
            if (comm_p(mm4(A[1], inv4(A[0])), w_b38)) ++hits[4];
        }
        assert(lv1_all == 604 && lv1_noncomm == 600 && sl3_exact == 0 && epimorphisms == 600);
        assert((hits == std::array<int, 5>{0, 0, 0, 0, 0}));
        std::cout << "[PSL_3(F_4) (ord5=8064, per fixed U)] lv1_all=" << lv1_all
                  << " lv1_noncomm=" << lv1_noncomm << " full_20160_epimorphisms=" << epimorphisms
                  << " sl3_lifts=" << sl3_exact << " hits=(0,0,0,0,0)\n";
    }

    // 3B) PSL_3(F_5) ~= SL_3(F_5) (15,624 order-5 elements across 2 classes: 744 + 14,880)
    {
        using M3 = std::array<uint8_t, 9>;
        const M3 I3 = {1,0,0, 0,1,0, 0,0,1};
        auto mm5 = [](const M3& a, const M3& b) {
            M3 c{};
            for (int r = 0; r < 3; ++r)
                for (int k = 0; k < 3; ++k) if (a[3*r+k])
                    for (int col = 0; col < 3; ++col)
                        c[3*r+col] = static_cast<uint8_t>((c[3*r+col] + a[3*r+k] * b[3*k+col]) % 5);
            return c;
        };
        auto mp5 = [&](M3 m, int e) {
            M3 r = I3;
            for (int i = 0; i < e; ++i) r = mm5(r, m);
            return r;
        };
        std::vector<M3> ord5_f5;
        M3 U_trans{}, U_reg{};
        for (int mask = 0; mask < 390625; ++mask) {
            M3 N{};
            int tmp = mask;
            for (int i = 0; i < 8; ++i) { N[i] = static_cast<uint8_t>(tmp % 5); tmp /= 5; }
            N[8] = static_cast<uint8_t>((10 - N[0] - N[4]) % 5);
            if (N == M3{}) continue;
            M3 N2 = mm5(N, N);
            if (mm5(N2, N) != M3{}) continue;
            M3 M = N;
            M[0] = static_cast<uint8_t>((M[0] + 1) % 5);
            M[4] = static_cast<uint8_t>((M[4] + 1) % 5);
            M[8] = static_cast<uint8_t>((M[8] + 1) % 5);
            ord5_f5.push_back(M);
            if (N2 == M3{} && U_trans == M3{}) U_trans = M;
            if (N2 != M3{} && U_reg == M3{}) U_reg = M;
        }
        assert(ord5_f5.size() == 15624);

        for (int cls = 0; cls < 2; ++cls) {
            M3 U = (cls == 0 ? U_trans : U_reg), Ui = mp5(U, 4);
            std::array<M3, 5> Uip{};
            Uip[0] = I3;
            for (int k = 1; k < 5; ++k) Uip[k] = mm5(Uip[k - 1], Ui);
            int lv1_all = 0, lv1_noncomm = 0;
            for (const auto& A0 : ord5_f5) {
                bool ok = true;
                for (int k = 1; k <= 4; ++k) {
                    if (mp5(mm5(A0, Uip[k]), 5) != I3) { ok = false; break; }
                }
                if (!ok) continue;
                ++lv1_all;
                M3 A1 = mm5(Ui, mm5(A0, U));
                if (mm5(A0, A1) != mm5(A1, A0)) ++lv1_noncomm;
            }
            assert(lv1_all == (cls == 0 ? 1124 : 124) && lv1_noncomm == 0);
            std::cout << "[PSL_3(F_5) U=" << (cls == 0 ? "trans(744)" : "reg(14880)")
                      << "] lv1_all=" << lv1_all << " lv1_noncomm=" << lv1_noncomm << "\n";
        }
    }

    // 3C) PSp_4(F_3) (order 25,920; double cover Sp_4(F_3) of order 51,840; 5,184 order-5 elements)
    {
        using M4 = std::array<uint8_t, 16>;
        const M4 I4 = {1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1};
        const M4 negI4 = {2,0,0,0, 0,2,0,0, 0,0,2,0, 0,0,0,2};
        auto mm3 = [](const M4& a, const M4& b) {
            M4 c{};
            for (int r = 0; r < 4; ++r)
                for (int k = 0; k < 4; ++k) if (a[4*r+k])
                    for (int col = 0; col < 4; ++col)
                        c[4*r+col] = static_cast<uint8_t>((c[4*r+col] + a[4*r+k] * b[4*k+col]) % 3);
            return c;
        };
        auto mp3 = [&](M4 m, int e) {
            M4 r = I4;
            for (int i = 0; i < e; ++i) r = mm3(r, m);
            return r;
        };
        M4 t1 = I4; t1[0*4+2] = 1;
        M4 t2 = I4; t2[2*4+0] = 2;
        M4 t3 = I4; t3[1*4+3] = 1;
        M4 t4 = I4; t4[3*4+1] = 2;
        M4 s12 = I4; s12[0*4+1] = 1; s12[3*4+2] = 2;
        std::array<M4, 5> sgens = {t1, t2, t3, t4, s12};

        std::set<M4> vis;
        std::vector<M4> all_sp4 = {I4};
        vis.insert(I4);
        for (size_t qi = 0; qi < all_sp4.size(); ++qi) {
            for (const auto& g : sgens) {
                M4 nxt = mm3(all_sp4[qi], g);
                if (vis.insert(nxt).second) all_sp4.push_back(nxt);
            }
        }
        assert(all_sp4.size() == 51840);

        std::vector<M4> ord5_psp4;
        for (const auto& m : all_sp4) if (m != I4 && mp3(m, 5) == I4) ord5_psp4.push_back(m);
        assert(ord5_psp4.size() == 5184);

        M4 U = ord5_psp4[0], Ui = mp3(U, 4);
        std::array<M4, 5> Uip{};
        Uip[0] = I4;
        for (int k = 1; k < 5; ++k) Uip[k] = mm3(Uip[k - 1], Ui);
        auto is_pmI = [&](const M4& m) { return m == I4 || m == negI4; };
        int lv1_all = 0, lv1_noncomm = 0;
        for (const auto& A0 : ord5_psp4) {
            bool ok = true;
            for (int k = 1; k <= 4; ++k) {
                if (!is_pmI(mp3(mm3(A0, Uip[k]), 5))) { ok = false; break; }
            }
            if (!ok) continue;
            ++lv1_all;
            M4 A1 = mm3(Ui, mm3(A0, U));
            if (!is_pmI(mm3(mm3(mp3(A0, 4), mp3(A1, 4)), mm3(A0, A1)))) ++lv1_noncomm;
        }
        assert(lv1_all == 4 && lv1_noncomm == 0);
        std::cout << "[PSp_4(F_3) (ord5=5184)] lv1_all=" << lv1_all
                  << " lv1_noncomm=" << lv1_noncomm << "\n";
    }
}

int main(int argc, char** argv) {
    bool full_a12 = false;
    for (int i = 1; i < argc; ++i) {
        if (std::string(argv[i]) == "--full") full_a12 = true;
    }
    auto t0 = std::chrono::steady_clock::now();
    verify_level1_Z_perfectness();
    verify_symmetric_and_alternating_level1(full_a12);
    verify_lie_simple_groups();
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "ALL LevelOnePerfectness CHECKS PASSED in " << secs << "s!\n";
    return 0;
}
