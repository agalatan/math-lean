// gemini-6135, #166
// Self-contained deterministic C++17 verifier for:
//   1. Exact integral abelianization H_1(K_trunc; Z) = K_trunc / [K_trunc, K_trunc] over Z
//      (arbitrary-precision BigInt sparse Markowitz unit-pivot elimination + globally-minimum-|val|
//      unimodular Euclidean reduction, paired with mod-p Gaussian elimination across all 7 primes
//      p in {2, 3, 5, 7, 11, 13, 17}) on the 3,125-coset Reidemeister-Schreier Jacobian
//      (3,126 generators) over Model3125 for tw1_plus, tw1_minus, tw2_plus, tw2_minus across:
//        - tw_only(1) : [a, w_k] = 1 alone (1 relator),
//        - ua2(5)     : [a, w_k] = 1 + 4 length-<=2 {u, a} primitive fifth powers (mod-11 = 1!),
//        - lv1_tw(7)  : [a, w_k] = 1 + u^5 = 1 + (a u^{-m})^5 = 1 (m=0..4) => H_1(K; Z) = 0,
//        - ua3(9)     : [a, w_k] = 1 + 8 length-<=3 {u, a} primitive fifth powers => H_1(K; Z) = 0,
//        - uabw3(73)  : [a, w_k] = 1 + 72 length-<=3 {u,a,b,w} primitive fifths => H_1(K; Z) = 0.
//   2. Independent replay of the 4 kernel-checked row-paste deductions w_k = 1 => a = 1 (BS26),
//      L = 2 pure Felsch index-1 closures over <u> (11, 38, 30, 58 defined cosets -> live = 1),
//      L = 3 pure Felsch closures of TwistGroup (+-2) + [a^u, w_k] = 1 over <a, w_k>
//      (5,476 -> 125 and 7,827 -> 125), and exact Model3125 subgroup orders |<alpha_k, beta_k>|
//      (k = 1, -1, 2: 3,125; k = -2: 125, index 25) and |<w_k, u>| = 3,125 for all k in {1,-1,2,-2}.
//   3. Concentric 5-row ball folding ({a, b, c, d, e}, graded L <= 6 step-norms + all cyclic
//      rotations of all 5 u-translates of [a, w_k] = 1) over H_D = <a, w_k>, paired with
//      fixed-point a_i^5 = 1 boundary-cycle completion on Omega_0, Fin 5 x Omega_0 wreath-lifted
//      TwistLocalWitness full-domain permutation audit, and evaluation of W_42 and the 12 (+2) /
//      14 (-2) residual-basis commutators [W_42, g E g^-1]:
//        - Default mode runs rounds 1..5: certifies complete round-4 collapse of tw1+ (243,941 ->
//          25) and tw1- (262,140 -> 25) to Model3125 (E(1) = 1), and audits wreath-lifted
//          TwistLocalWitness actions for tw2+ and tw2- through round 5 (~64.9M wreath points,
//          certified ballF2 radius n = 7).
//        - --full mode extends tw2+ and tw2- concentric row-balls & wreath audit to round 6
//          (~750M wreath points; --max-round R overrides target round).
//
// Compile & run (keep assertions enabled; do not pass -DNDEBUG):
//   c++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror code/TwistPointedActionsAndIntegralH1.cpp -o /tmp/tw_pointed
//   /tmp/tw_pointed          # default verification (~2 min)
//   /tmp/tw_pointed --full   # extends tw2+- concentric row-balls & wreath audit to round 6

#ifdef NDEBUG
#error "Assertions must remain enabled (do not compile with -DNDEBUG)."
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <queue>
#include <set>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

using Word = std::vector<int>;

// ============================================================================
// Arbitrary-Precision Signed Integer (Base 10^9, Zero Fixed-Width UB)
// ============================================================================

struct BigInt {
    int sign = 0; // -1, 0, +1
    std::vector<uint32_t> d;
    static constexpr uint32_t BASE = 1000000000U;

    BigInt() = default;
    explicit BigInt(long long v) {
        uint64_t uv = 0;
        if (v < 0) {
            sign = -1;
            uv = static_cast<uint64_t>(-(v + 1)) + 1ULL;
        } else if (v > 0) {
            sign = 1;
            uv = static_cast<uint64_t>(v);
        }
        while (uv > 0) {
            d.push_back(static_cast<uint32_t>(uv % BASE));
            uv /= BASE;
        }
    }

    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) sign = 0;
    }
    bool is_zero() const { return sign == 0; }
    bool is_unit() const { return d.size() == 1 && d[0] == 1; }
    BigInt abs_val() const {
        BigInt r = *this;
        if (r.sign < 0) r.sign = 1;
        return r;
    }
    BigInt operator-() const {
        BigInt r = *this;
        r.sign = -r.sign;
        return r;
    }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (int i = static_cast<int>(a.d.size()) - 1; i >= 0; --i) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }
    bool operator==(const BigInt& o) const { return sign == o.sign && d == o.d; }
    bool operator!=(const BigInt& o) const { return !(*this == o); }
    bool operator<(const BigInt& o) const {
        if (sign != o.sign) return sign < o.sign;
        if (sign == 0) return false;
        int c = cmp_abs(*this, o);
        return sign > 0 ? (c < 0) : (c > 0);
    }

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
            int64_t s = static_cast<int64_t>(a[i]) -
                        (i < b.size() ? static_cast<int64_t>(b[i]) : 0LL) - borrow;
            if (s < 0) {
                s += BASE;
                borrow = 1;
            } else {
                borrow = 0;
            }
            r[i] = static_cast<uint32_t>(s);
        }
        return r;
    }

    BigInt operator+(const BigInt& o) const {
        if (sign == 0) return o;
        if (o.sign == 0) return *this;
        BigInt r;
        if (sign == o.sign) {
            r.sign = sign;
            r.d = add_abs(d, o.d);
        } else {
            int c = cmp_abs(*this, o);
            if (c == 0) return BigInt(0);
            if (c > 0) {
                r.sign = sign;
                r.d = sub_abs(d, o.d);
            } else {
                r.sign = o.sign;
                r.d = sub_abs(o.d, d);
            }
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
                uint64_t cur = r.d[i + j] + static_cast<uint64_t>(d[i]) * o.d[j] + carry;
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
            else if (a.d[i] != 0) {
                rem.sign = 1;
                rem.d = {a.d[i]};
            }
            uint32_t lo = 0, hi = BASE - 1, best = 0;
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                BigInt prod = abs_b * BigInt(static_cast<long long>(mid));
                if (cmp_abs(prod, rem) <= 0) {
                    best = mid;
                    lo = mid + 1;
                } else {
                    if (mid == 0) break;
                    hi = mid - 1;
                }
            }
            q.d[static_cast<size_t>(i)] = best;
            if (best > 0) rem = rem - abs_b * BigInt(static_cast<long long>(best));
        }
        q.sign = a.sign * b.sign;
        q.trim();
        if (!rem.is_zero()) rem.sign = a.sign;
        rem.trim();
        assert(q * b + rem == a);
        return {q, rem};
    }

    int mod_prime(int p) const {
        assert(p > 1);
        if (sign == 0) return 0;
        uint64_t rem = 0;
        for (int i = static_cast<int>(d.size()) - 1; i >= 0; --i) {
            rem = (rem * BASE + d[static_cast<size_t>(i)]) % static_cast<uint64_t>(p);
        }
        int r = static_cast<int>(rem);
        if (sign < 0 && r != 0) r = p - r;
        return r;
    }

    size_t digits10() const {
        if (sign == 0) return 1;
        return (d.size() - 1) * 9 + std::to_string(d.back()).size();
    }

    std::string str() const {
        if (sign == 0) return "0";
        std::string s = (sign < 0 ? "-" : "") + std::to_string(d.back());
        for (int i = static_cast<int>(d.size()) - 2; i >= 0; --i) {
            std::string chunk = std::to_string(d[static_cast<size_t>(i)]);
            s += std::string(9 - chunk.size(), '0') + chunk;
        }
        return s;
    }
};

// ============================================================================
// Free-Word & Primitive-Root Utilities
// ============================================================================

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
    size_t l = 0, r = w.size();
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

// ============================================================================
// Part 1: Exact Integral Z-Abelianization H_1(K_trunc; Z) & Mod-p Cross-Check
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

    void insert(const std::vector<std::pair<int, int>>& sp) {
        if (rnk == N || sp.empty()) return;
        std::array<uint32_t, W> acc{};
        int fnz = N;
        for (const auto& pr : sp) {
            int col = pr.first;
            int val = pr.second;
            int m = ((val % P) + P) % P;
            acc[col] += static_cast<uint32_t>(m);
            if (col < fnz) fnz = col;
        }
        reduce_acc(acc, fnz, true);
    }
};

struct IntegralZCertResult {
    int dedup_rows = 0;
    int used_rows = 0;
    int stage1_unit_pivots = 0;
    int rem_cols = 0;
    int dense_rows = 0;
    bool all_unit_pivots = false;
    size_t peak_digits = 1;
};

static IntegralZCertResult certify_integral_Z_perfect_subset(
    int n_vars, const std::vector<std::vector<std::pair<int, int>>>& sub_rows, int total_dedup) {
    IntegralZCertResult res;
    res.dedup_rows = total_dedup;
    res.used_rows = static_cast<int>(sub_rows.size());

    std::vector<std::map<int, BigInt>> rows;
    rows.reserve(sub_rows.size());
    for (const auto& sp : sub_rows) {
        std::map<int, BigInt> m;
        for (const auto& pr : sp) {
            if (pr.second != 0) m[pr.first] = BigInt(pr.second);
        }
        if (!m.empty()) rows.push_back(std::move(m));
    }

    int n_rows = static_cast<int>(rows.size());
    std::vector<std::unordered_set<int>> col_rows(static_cast<size_t>(n_vars));
    for (int ri = 0; ri < n_rows; ++ri) {
        for (const auto& pr : rows[static_cast<size_t>(ri)]) {
            col_rows[static_cast<size_t>(pr.first)].insert(ri);
        }
    }

    std::vector<bool> row_used(static_cast<size_t>(n_rows), false);
    std::vector<bool> col_done(static_cast<size_t>(n_vars), false);

    struct PivCand {
        long long score;
        int ri;
        int col;
        bool operator>(const PivCand& o) const {
            if (score != o.score) return score > o.score;
            if (ri != o.ri) return ri > o.ri;
            return col > o.col;
        }
    };
    std::priority_queue<PivCand, std::vector<PivCand>, std::greater<PivCand>> pq;
    auto push_best_for_row = [&](int ri) {
        if (row_used[static_cast<size_t>(ri)]) return;
        const auto& rmap = rows[static_cast<size_t>(ri)];
        if (rmap.empty()) return;
        long long rdeg = static_cast<long long>(rmap.size()) - 1;
        int bc = -1;
        long long bscore = (1LL << 60);
        for (const auto& pr : rmap) {
            if (!pr.second.is_unit()) continue;
            long long cdeg = static_cast<long long>(
                col_rows[static_cast<size_t>(pr.first)].size()) - 1;
            long long sc = rdeg * cdeg;
            if (sc < bscore) {
                bscore = sc;
                bc = pr.first;
                if (sc == 0) break;
            }
        }
        if (bc >= 0) pq.push({bscore, ri, bc});
    };
    for (int ri = 0; ri < n_rows; ++ri) push_best_for_row(ri);

    // Stage 1: Exact sparse Markowitz unit-pivot (+-1) elimination over Z
    while (!pq.empty()) {
        PivCand top = pq.top();
        pq.pop();
        int ri = top.ri;
        int best_c = top.col;
        if (row_used[static_cast<size_t>(ri)] || col_done[static_cast<size_t>(best_c)]) continue;
        auto& rmap = rows[static_cast<size_t>(ri)];
        auto pit = rmap.find(best_c);
        if (pit == rmap.end() || !pit->second.is_unit()) {
            push_best_for_row(ri);
            continue;
        }
        long long rdeg = static_cast<long long>(rmap.size()) - 1;
        long long cdeg = static_cast<long long>(
            col_rows[static_cast<size_t>(best_c)].size()) - 1;
        long long cur_score = rdeg * cdeg;
        if (cur_score != top.score) {
            push_best_for_row(ri);
            continue;
        }

        row_used[static_cast<size_t>(ri)] = true;
        col_done[static_cast<size_t>(best_c)] = true;
        ++res.stage1_unit_pivots;
        int psign = pit->second.sign;
        assert(psign == 1 || psign == -1);

        std::vector<int> targets(col_rows[static_cast<size_t>(best_c)].begin(),
                                 col_rows[static_cast<size_t>(best_c)].end());
        std::vector<int> touched_cols;
        touched_cols.reserve(rmap.size());
        for (const auto& pr : rmap) {
            col_rows[static_cast<size_t>(pr.first)].erase(ri);
            if (pr.first != best_c) touched_cols.push_back(pr.first);
        }

        for (int ori : targets) {
            if (ori == ri || row_used[static_cast<size_t>(ori)]) continue;
            auto& omap = rows[static_cast<size_t>(ori)];
            auto it = omap.find(best_c);
            if (it == omap.end()) continue;
            BigInt factor = (psign == 1) ? it->second : -(it->second);
            for (const auto& pr : rmap) {
                int col = pr.first;
                const BigInt& bval = pr.second;
                if (col == best_c) {
                    omap.erase(best_c);
                    col_rows[static_cast<size_t>(best_c)].erase(ori);
                } else {
                    auto oit = omap.find(col);
                    BigInt cur_v = (oit == omap.end()) ? BigInt(0) : oit->second;
                    BigInt nv = cur_v - factor * bval;
                    if (nv.is_zero()) {
                        if (oit != omap.end()) {
                            omap.erase(oit);
                            col_rows[static_cast<size_t>(col)].erase(ori);
                        }
                    } else {
                        res.peak_digits = std::max(res.peak_digits, nv.digits10());
                        omap[col] = std::move(nv);
                        col_rows[static_cast<size_t>(col)].insert(ori);
                    }
                }
            }
            push_best_for_row(ori);
        }
        for (int tc : touched_cols) {
            if (col_rows[static_cast<size_t>(tc)].size() == 1) {
                int sole_r = *col_rows[static_cast<size_t>(tc)].begin();
                push_best_for_row(sole_r);
            }
        }
        rmap.clear();
    }

    int rem = n_vars - res.stage1_unit_pivots;
    res.rem_cols = rem;
    if (rem == 0) {
        res.all_unit_pivots = true;
        return res;
    }

    // Stage 2: Total (row, col) globally-minimum-|val| unimodular Euclidean reduction
    // on the remaining `rem` columns! Any subset of valid integer relator rows whose
    // Z-row-span reaches `rem` unit (+-1) pivots certifies H_1(K_trunc; Z) = 0 over Z.
    std::vector<int> rem_cols;
    rem_cols.reserve(static_cast<size_t>(rem));
    for (int c = 0; c < n_vars; ++c) {
        if (!col_done[static_cast<size_t>(c)]) rem_cols.push_back(c);
    }

    std::vector<std::vector<BigInt>> all_rem_rows;
    for (int ri = 0; ri < n_rows; ++ri) {
        if (row_used[static_cast<size_t>(ri)] || rows[static_cast<size_t>(ri)].empty()) continue;
        std::vector<BigInt> v(static_cast<size_t>(rem), BigInt(0));
        bool any = false;
        for (int j = 0; j < rem; ++j) {
            auto it = rows[static_cast<size_t>(ri)].find(rem_cols[static_cast<size_t>(j)]);
            if (it != rows[static_cast<size_t>(ri)].end()) {
                v[static_cast<size_t>(j)] = it->second;
                any = true;
            }
        }
        if (any) all_rem_rows.push_back(std::move(v));
    }

    auto row_key = [](const std::vector<BigInt>& v) {
        int nnz = 0;
        size_t max_limbs = 0;
        uint32_t top_limb = 0;
        for (const auto& x : v) {
            if (!x.is_zero()) {
                ++nnz;
                bool gt = x.d.size() > max_limbs ||
                          (x.d.size() == max_limbs && x.d.back() > top_limb);
                if (gt) {
                    max_limbs = x.d.size();
                    top_limb = x.d.back();
                }
            }
        }
        return std::make_tuple(nnz, max_limbs, top_limb);
    };
    std::sort(all_rem_rows.begin(), all_rem_rows.end(),
              [&](const auto& a, const auto& b) { return row_key(a) < row_key(b); });

    size_t cap_rows = std::min<size_t>(all_rem_rows.size(), 200);
    std::vector<std::vector<BigInt>> dense(all_rem_rows.begin(),
                                           all_rem_rows.begin() + static_cast<ptrdiff_t>(cap_rows));
    res.dense_rows = static_cast<int>(dense.size());

    int r_top = 0;
    for (int c_top = 0; c_top < rem; ++c_top) {
        while (true) {
            int best_r = -1, best_c = -1;
            for (int r = r_top; r < static_cast<int>(dense.size()); ++r) {
                for (int c = c_top; c < rem; ++c) {
                    if (!dense[static_cast<size_t>(r)][static_cast<size_t>(c)].is_zero()) {
                        bool sm = best_r < 0 ||
                                  BigInt::cmp_abs(
                                      dense[static_cast<size_t>(r)][static_cast<size_t>(c)],
                                      dense[static_cast<size_t>(best_r)][static_cast<size_t>(best_c)]) < 0;
                        if (sm) {
                            best_r = r;
                            best_c = c;
                            if (dense[static_cast<size_t>(r)][static_cast<size_t>(c)].is_unit())
                                break;
                        }
                    }
                }
                if (best_r >= 0 &&
                    dense[static_cast<size_t>(best_r)][static_cast<size_t>(best_c)].is_unit())
                    break;
            }
            if (best_r < 0) return res;
            if (best_r != r_top) {
                std::swap(dense[static_cast<size_t>(r_top)], dense[static_cast<size_t>(best_r)]);
            }
            if (best_c != c_top) {
                for (auto& row : dense) {
                    std::swap(row[static_cast<size_t>(c_top)], row[static_cast<size_t>(best_c)]);
                }
            }

            bool any_other = false;
            for (int r = r_top + 1; r < static_cast<int>(dense.size()); ++r) {
                if (!dense[static_cast<size_t>(r)][static_cast<size_t>(c_top)].is_zero()) {
                    any_other = true;
                    auto qr = BigInt::divmod(
                        dense[static_cast<size_t>(r)][static_cast<size_t>(c_top)],
                        dense[static_cast<size_t>(r_top)][static_cast<size_t>(c_top)]);
                    if (!qr.first.is_zero()) {
                        for (int j = c_top; j < rem; ++j) {
                            dense[static_cast<size_t>(r)][static_cast<size_t>(j)] =
                                dense[static_cast<size_t>(r)][static_cast<size_t>(j)] -
                                qr.first * dense[static_cast<size_t>(r_top)][static_cast<size_t>(j)];
                            res.peak_digits = std::max(
                                res.peak_digits,
                                dense[static_cast<size_t>(r)][static_cast<size_t>(j)].digits10());
                        }
                    }
                }
            }
            if (!any_other) {
                if (dense[static_cast<size_t>(r_top)][static_cast<size_t>(c_top)].is_unit()) {
                    ++r_top;
                    break;
                }
                // Unimodular column reduction across row r_top if pivot is not yet +-1
                bool col_reduced = false;
                for (int j = c_top + 1; j < rem; ++j) {
                    if (dense[static_cast<size_t>(r_top)][static_cast<size_t>(j)].is_zero())
                        continue;
                    auto qr = BigInt::divmod(
                        dense[static_cast<size_t>(r_top)][static_cast<size_t>(j)],
                        dense[static_cast<size_t>(r_top)][static_cast<size_t>(c_top)]);
                    if (!qr.first.is_zero()) {
                        for (int r = r_top; r < static_cast<int>(dense.size()); ++r) {
                            dense[static_cast<size_t>(r)][static_cast<size_t>(j)] =
                                dense[static_cast<size_t>(r)][static_cast<size_t>(j)] -
                                qr.first * dense[static_cast<size_t>(r)][static_cast<size_t>(c_top)];
                            res.peak_digits = std::max(
                                res.peak_digits,
                                dense[static_cast<size_t>(r)][static_cast<size_t>(j)].digits10());
                        }
                    }
                    if (!dense[static_cast<size_t>(r_top)][static_cast<size_t>(j)].is_zero()) {
                        for (auto& row : dense) {
                            std::swap(row[static_cast<size_t>(c_top)],
                                      row[static_cast<size_t>(j)]);
                        }
                        col_reduced = true;
                        break;
                    }
                }
                if (!col_reduced) return res;
            }
        }
    }
    res.all_unit_pivots = (r_top == rem);
    return res;
}

static IntegralZCertResult certify_integral_Z_perfect_3126(
    int n_vars, const std::vector<std::vector<std::pair<int, int>>>& raw_rows) {
    int total_dedup = static_cast<int>(raw_rows.size());
    if (raw_rows.size() > 9000) {
        std::vector<size_t> ord(raw_rows.size());
        for (size_t i = 0; i < ord.size(); ++i) ord[i] = i;
        std::sort(ord.begin(), ord.end(), [&](size_t a, size_t b) {
            if (raw_rows[a].size() != raw_rows[b].size())
                return raw_rows[a].size() < raw_rows[b].size();
            return a < b;
        });
        std::vector<std::vector<std::pair<int, int>>> sub;
        sub.reserve(5500);
        for (size_t i = 0; i < 5500; ++i) sub.push_back(raw_rows[ord[i]]);
        auto r = certify_integral_Z_perfect_subset(n_vars, sub, total_dedup);
        if (r.all_unit_pivots) return r;
    }
    return certify_integral_Z_perfect_subset(n_vars, raw_rows, total_dedup);
}

static void verify_integral_Z_abelianization() {
    std::cout << "=== Part 1: Exact Integral Z-Abelianization H_1(K_trunc; Z) over Model3125 ===\n";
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
                tree_ua[static_cast<size_t>(d)] = tree_ua[static_cast<size_t>(c)];
                tree_ua[static_cast<size_t>(d)].push_back(x);
                if ((x & 1) == 0) tree_dir_edge[c][x / 2] = true;
                else tree_dir_edge[d][x / 2] = true;
                q.push(d);
            }
        }
    }
    int edge_gen[3125][4]{};
    int ngen = 0;
    size_t max_gen_len = 0;
    for (int c = 0; c < 3125; ++c) {
        assert(depth[static_cast<size_t>(c)] != -1);
        for (int g = 0; g < 2; ++g) {
            int x = 2 * g;
            int d = act[c][x];
            if (!tree_dir_edge[c][g]) {
                ++ngen;
                edge_gen[c][x] = ngen;
                edge_gen[d][x ^ 1] = -ngen;
                Word w = tree_ua[static_cast<size_t>(c)];
                w.push_back(x);
                Word tdi = inv_word(tree_ua[static_cast<size_t>(d)]);
                w.insert(w.end(), tdi.begin(), tdi.end());
                w = free_reduce(w);
                max_gen_len = std::max(max_gen_len, w.size());
            }
        }
    }
    assert(max_depth == 11 && ngen == 3126 && max_gen_len == 22);

    auto uabw_to_ua = [](const Word& w, int koff) {
        Word w0 = {1, 2, 0};
        if (koff > 0) for (int i = 0; i < koff; ++i) w0.push_back(2);
        else for (int i = 0; i < -koff; ++i) w0.push_back(3);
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
    auto fifth_ua = [](const Word& rt) {
        Word r5;
        for (int i = 0; i < 5; ++i) r5.insert(r5.end(), rt.begin(), rt.end());
        return cyc_reduce(r5);
    };
    std::array<int, 3126> flat_acc{};
    std::vector<int> touched;
    touched.reserve(128);
    auto trace_norm_row = [&](int start_c, const Word& rel_ua) {
        int c = start_c;
        touched.clear();
        for (int x : rel_ua) {
            int g = edge_gen[c][x];
            if (g > 0) {
                int idx = g - 1;
                if (flat_acc[static_cast<size_t>(idx)] == 0) touched.push_back(idx);
                flat_acc[static_cast<size_t>(idx)] += 1;
            } else if (g < 0) {
                int idx = -g - 1;
                if (flat_acc[static_cast<size_t>(idx)] == 0) touched.push_back(idx);
                flat_acc[static_cast<size_t>(idx)] -= 1;
            }
            c = act[c][x];
        }
        assert(c == start_c);
        std::sort(touched.begin(), touched.end());
        touched.erase(std::unique(touched.begin(), touched.end()), touched.end());
        std::vector<std::pair<int, int>> sp;
        sp.reserve(touched.size());
        for (int idx : touched) {
            int v = flat_acc[static_cast<size_t>(idx)];
            flat_acc[static_cast<size_t>(idx)] = 0;
            if (v != 0) sp.emplace_back(idx, v);
        }
        if (!sp.empty() && sp[0].second < 0) {
            for (auto& pr : sp) pr.second = -pr.second;
        }
        return sp;
    };

    const auto roots_ua2 = gen_primitive_roots(4, 2);
    const auto roots_ua3 = gen_primitive_roots(4, 3);
    const auto roots_uabw3 = gen_primitive_roots(8, 3);
    assert(roots_ua2.size() == 4 && roots_ua3.size() == 8);
    std::cout << "  Schreier tree on Q_3125: max_depth=11 ngen=3126 max_gen_ua_len=22 "
              << "(primitive roots: ua2=" << roots_ua2.size()
              << ", ua3=" << roots_ua3.size()
              << ", uabw3=" << roots_uabw3.size() << ")\n";

    struct OffCase {
        const char* name;
        int koff;
    };
    std::vector<OffCase> cases = {
        {"tw1_plus", 1}, {"tw1_minus", -1}, {"tw2_plus", 2}, {"tw2_minus", -2}
    };

    for (const auto& oc : cases) {
        Word tw_ua = cyc_reduce(uabw_to_ua({3, 7, 2, 6}, oc.koff));

        struct StageDef {
            const char* label;
            std::vector<Word> rels;
        };
        std::vector<StageDef> stages;
        stages.push_back({"tw_only(1)", {tw_ua}});
        {
            std::vector<Word> r = {tw_ua};
            for (const auto& rt : roots_ua2) r.push_back(fifth_ua(rt));
            stages.push_back({"ua2(5)", std::move(r)});
        }
        {
            // Level-1 step-norms: u^5 = 1 and (a u^{-m})^5 = 1 for m = 0..4, plus [a, w_k] = 1
            std::vector<Word> r = {tw_ua, fifth_ua({0})};
            for (int m = 0; m < 5; ++m) {
                Word rt = {2};
                for (int j = 0; j < m; ++j) rt.push_back(1);
                r.push_back(fifth_ua(rt));
            }
            stages.push_back({"lv1_tw(7)", std::move(r)});
        }
        {
            std::vector<Word> r = {tw_ua};
            for (const auto& rt : roots_ua3) r.push_back(fifth_ua(rt));
            stages.push_back({"ua3(9)", std::move(r)});
        }
        {
            std::vector<Word> r = {tw_ua};
            for (const auto& rt : roots_uabw3) r.push_back(fifth_ua(uabw_to_ua(rt, oc.koff)));
            assert(r.size() == 73);
            stages.push_back({"uabw3(73)", std::move(r)});
        }

        std::cout << "  [" << oc.name << ", k=" << oc.koff << "]\n";
        for (const auto& st : stages) {
            std::vector<std::vector<std::pair<int, int>>> rows;
            rows.reserve(st.rels.size() * 3125);
            for (const auto& rel : st.rels) {
                for (int c = 0; c < 3125; ++c) {
                    auto sp = trace_norm_row(c, rel);
                    if (!sp.empty()) rows.push_back(std::move(sp));
                }
            }
            std::sort(rows.begin(), rows.end());
            rows.erase(std::unique(rows.begin(), rows.end()), rows.end());

            // Exact mod-p dimension profile across 7 primes p in {2, 3, 5, 7, 11, 13, 17}
            std::array<int, 7> modp_dims{};
            auto run_prime = [&](int idx, auto ptag) {
                constexpr int P = decltype(ptag)::value;
                VecEch<P> E;
                for (const auto& sp : rows) E.insert(sp);
                modp_dims[static_cast<size_t>(idx)] = 3126 - E.rnk;
            };
            run_prime(0, std::integral_constant<int, 2>{});
            run_prime(1, std::integral_constant<int, 3>{});
            run_prime(2, std::integral_constant<int, 5>{});
            run_prime(3, std::integral_constant<int, 7>{});
            run_prime(4, std::integral_constant<int, 11>{});
            run_prime(5, std::integral_constant<int, 13>{});
            run_prime(6, std::integral_constant<int, 17>{});

            bool all_modp_zero = true;
            for (int d : modp_dims) {
                if (d != 0) all_modp_zero = false;
            }

            std::string st_name(st.label);
            if (st_name == "lv1_tw(7)" || st_name == "ua3(9)" || st_name == "uabw3(73)") {
                assert(all_modp_zero);
            }

            std::cout << "    " << std::left << std::setw(11) << st.label
                      << " rows=" << std::setw(5) << rows.size()
                      << " mod_p(2,3,5,7,11,13,17)=("
                      << modp_dims[0] << "," << modp_dims[1] << "," << modp_dims[2] << ","
                      << modp_dims[3] << "," << modp_dims[4] << "," << modp_dims[5] << ","
                      << modp_dims[6] << ")";

            if (all_modp_zero) {
                IntegralZCertResult hz = certify_integral_Z_perfect_3126(3126, rows);
                assert(hz.all_unit_pivots);
                std::cout << " => H_1(K; Z) = 0 [3126/3126 Z-unit pivots: stage1="
                          << hz.stage1_unit_pivots << " + dense=" << hz.rem_cols
                          << " (from " << hz.dense_rows << " rows), peak_digits="
                          << hz.peak_digits << "]\n";
            } else {
                std::cout << " => H_1(K; Z) != 0\n";
            }
        }
    }
}

// ============================================================================
// Part 2: Row-Paste Certificates, Felsch Rigidity Closures & Model3125 Orders
// ============================================================================

namespace RowPasteCheck {
static int rStep(int x, int m) {
    int base = x % 5, inv = x / 5;
    return ((base + (m % 5) + 5) % 5) + inv * 5;
}
static int rFlip(int x) { return (x + 5) % 10; }
static Word rOpp(const Word& w) {
    Word r(w.size());
    for (size_t i = 0; i < w.size(); ++i) r[i] = rFlip(w[w.size() - 1 - i]);
    return r;
}
static Word rMove(int m, const Word& w) {
    Word r(w.size());
    for (size_t i = 0; i < w.size(); ++i) r[i] = rStep(w[i], m);
    return r;
}
static Word rOrient(int m, int i, int k, const Word& w) {
    Word v = rMove(m, i == 0 ? w : rOpp(w));
    Word r(v.begin() + k, v.end());
    r.insert(r.end(), v.begin(), v.begin() + k);
    return r;
}
static Word rPaste(int k, const Word& u, const Word& v) {
    assert(static_cast<int>(u.size()) >= k && static_cast<int>(v.size()) >= k);
    for (int i = 0; i < k; ++i) assert(u[static_cast<size_t>(i)] == v[static_cast<size_t>(i)]);
    Word out(u.begin() + k, u.end());
    Word tail(v.begin() + k, v.end());
    Word opp = rOpp(tail);
    out.insert(out.end(), opp.begin(), opp.end());
    return out;
}
} // namespace RowPasteCheck

struct CompactFelsch4 {
    std::vector<Word> scans[4];
    void add_rel(Word w, bool fifth) {
        w = cyc_reduce(w);
        if (w.empty()) return;
        int per = static_cast<int>(w.size());
        if (fifth) {
            Word rt = w;
            for (int i = 1; i < 5; ++i) w.insert(w.end(), rt.begin(), rt.end());
        }
        int rots = fifth ? per : static_cast<int>(w.size());
        for (Word v : {w, inv_word(w)}) {
            for (int i = 0; i < rots; ++i) {
                scans[v[0]].emplace_back(v.begin() + 1, v.end());
                std::rotate(v.begin(), v.begin() + 1, v.end());
            }
        }
    }
    struct Node {
        int p;
        int e[4];
    };
    struct Edge {
        int a, x, b;
    };
    std::vector<Node> nodes;
    std::vector<Edge> pend;
    std::vector<std::pair<int, int>> mrg;
    long long coinc = 0;

    int find(int a) {
        while (a != nodes[static_cast<size_t>(a)].p) {
            nodes[static_cast<size_t>(a)].p =
                nodes[static_cast<size_t>(nodes[static_cast<size_t>(a)].p)].p;
            a = nodes[static_cast<size_t>(a)].p;
        }
        return a;
    }
    int step(int a, int x) { return find(nodes[static_cast<size_t>(find(a))].e[x]); }
    void conn(int a, int x, int b) {
        int f = step(a, x), r = step(b, x ^ 1);
        if (f) {
            if (f != b) mrg.emplace_back(f, b);
            return;
        }
        if (r) {
            if (r != a) mrg.emplace_back(r, a);
            return;
        }
        nodes[static_cast<size_t>(a)].e[x] = b;
        nodes[static_cast<size_t>(b)].e[x ^ 1] = a;
        pend.push_back({a, x, b});
    }
    void set_e(int a, int x, int b) {
        int f = step(a, x);
        if (f) {
            if (f != b) mrg.emplace_back(f, b);
            return;
        }
        nodes[static_cast<size_t>(a)].e[x] = b;
        pend.push_back({a, x, b});
    }
    void ident() {
        while (!mrg.empty()) {
            auto pr = mrg.back();
            mrg.pop_back();
            int a = find(pr.first), b = find(pr.second);
            if (a == b) continue;
            ++coinc;
            if (a > b) std::swap(a, b);
            nodes[static_cast<size_t>(b)].p = a;
            for (int x = 0; x < 4; ++x) {
                int t = find(nodes[static_cast<size_t>(b)].e[x]);
                if (t) {
                    set_e(a, x, t);
                    set_e(t, x ^ 1, a);
                }
            }
        }
    }
    void scan(int a, int b, const Word& w) {
        int i = 0, j = static_cast<int>(w.size()) - 1, z = 0;
        while (i <= j && (z = step(b, w[static_cast<size_t>(i)]))) {
            b = z;
            ++i;
        }
        if (i > j) {
            if (a != b) mrg.emplace_back(a, b);
            return;
        }
        while (i < j && (z = step(a, w[static_cast<size_t>(j)] ^ 1))) {
            a = z;
            --j;
        }
        if (i == j) conn(b, w[static_cast<size_t>(i)], a);
    }
    void prop() {
        while (!pend.empty()) {
            Edge e = pend.back();
            pend.pop_back();
            e.a = find(e.a);
            e.b = find(e.b);
            for (const Word& w : scans[e.x]) {
                scan(e.a, e.b, w);
                if (!mrg.empty()) ident();
            }
        }
    }
    std::tuple<int, int, long long> run(const std::vector<Word>& sub, int cap) {
        nodes.assign(2, {0, {0, 0, 0, 0}});
        nodes[1].p = 1;
        pend.clear();
        mrg.clear();
        coinc = 0;
        for (const Word& w : sub) {
            int a = 1;
            for (int x : w) {
                if (!step(a, x)) {
                    int n = static_cast<int>(nodes.size());
                    nodes.push_back({n, {0, 0, 0, 0}});
                    conn(a, x, n);
                }
                a = step(a, x);
            }
            if (a != 1) {
                mrg.emplace_back(a, 1);
                ident();
            }
            prop();
        }
        for (int i = 1; i < static_cast<int>(nodes.size()); ++i) {
            if (i != find(i)) continue;
            for (int x = 0; x < 4; ++x) {
                if (step(find(i), x)) continue;
                int n = static_cast<int>(nodes.size());
                if (n > cap) return {-1, n - 1, coinc};
                nodes.push_back({n, {0, 0, 0, 0}});
                conn(find(i), x, n);
                prop();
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

static Word make_wk_ua(int k) {
    Word w = {1, 2, 0};
    if (k > 0) for (int i = 0; i < k; ++i) w.push_back(2);
    else for (int i = 0; i < -k; ++i) w.push_back(3);
    w.insert(w.end(), {1, 1, 3, 0, 0});
    return free_reduce(w);
}

static Word conj_ua(const Word& x, const Word& g) {
    Word r = inv_word(g);
    r.insert(r.end(), x.begin(), x.end());
    r.insert(r.end(), g.begin(), g.end());
    return free_reduce(r);
}

static Word comm_ua(const Word& x, const Word& y) {
    Word r = inv_word(x);
    Word cy = conj_ua(x, y);
    r.insert(r.end(), cy.begin(), cy.end());
    return free_reduce(r);
}

static void verify_wk_collapse_and_rigidity() {
    std::cout << "=== Part 2: Row-Paste Certificates, Felsch Rigidity & Model3125 Orders ===\n";
    using namespace RowPasteCheck;
    const Word s2 = {0, 0, 0, 0, 0};
    const Word s5 = {0, 3, 1, 4, 2};
    const Word s6 = {0, 4, 3, 2, 1};

    // 2A: Replay all four BS26 row-paste proofs
    {
        Word s0 = {1, 5, 7};
        Word p1 = rPaste(2, rOrient(0, 0, 0, s5), rOrient(3, 1, 0, s0));
        Word p2 = rPaste(2, rOrient(0, 0, 0, p1), rOrient(4, 1, 0, s0));
        Word p3 = rPaste(3, rOrient(0, 0, 2, p2), rOrient(3, 0, 2, p1));
        Word pf = rOrient(3, 1, 0, p3);
        assert(pf == Word{0});
    }
    {
        Word s0 = {1, 0, 7};
        Word p36 = rPaste(1, rOrient(0, 0, 0, s0), rOrient(4, 1, 0, s0));
        Word p38 = rPaste(1, rOrient(0, 0, 1, s0), rOrient(3, 1, 0, s0));
        Word p476 = rPaste(2, rOrient(0, 0, 0, s6), rOrient(4, 0, 0, s0));
        Word p513 = rPaste(2, rOrient(0, 0, 0, p476), rOrient(3, 0, 2, p36));
        Word p521 = rPaste(2, rOrient(0, 0, 0, p476), rOrient(4, 0, 2, p38));
        Word p989 = rPaste(3, rOrient(0, 0, 3, p521), rOrient(1, 0, 0, s2));
        Word p1057 = rPaste(3, rOrient(0, 0, 0, p989), rOrient(0, 1, 1, p513));
        Word pf = rOrient(2, 1, 0, p1057);
        assert(pf == Word{0});
    }
    {
        Word s0 = {1, 0, 0, 7};
        Word p210 = rPaste(2, rOrient(0, 0, 0, s2), rOrient(0, 0, 1, s0));
        Word p266 = rPaste(2, rOrient(0, 0, 0, s6), rOrient(4, 0, 0, s0));
        Word p363 = rPaste(3, rOrient(0, 0, 1, p266), rOrient(1, 0, 0, s0));
        Word p456 = rPaste(3, rOrient(0, 0, 1, p363), rOrient(3, 0, 1, p210));
        Word p537 = rPaste(1, rOrient(0, 0, 0, p456), rOrient(3, 0, 1, p456));
        Word p580 = rPaste(2, rOrient(0, 0, 0, p537), rOrient(2, 1, 1, p363));
        assert(p580 == Word{0});
    }
    {
        Word s0 = {1, 5, 5, 7};
        Word p43 = rPaste(2, rOrient(0, 0, 2, s0), rOrient(0, 0, 2, s0));
        Word p93 = rPaste(2, rOrient(0, 0, 1, p43), rOrient(4, 0, 3, p43));
        Word p168 = rPaste(1, rOrient(0, 0, 0, p93), rOrient(1, 0, 1, s0));
        Word p210 = rPaste(2, rOrient(0, 0, 0, s2), rOrient(0, 1, 1, s0));
        Word p277 = rPaste(2, rOrient(0, 0, 0, p210), rOrient(0, 1, 1, s0));
        Word p338 = rPaste(2, rOrient(0, 0, 4, p210), rOrient(0, 0, 4, s6));
        Word p434 = rPaste(2, rOrient(0, 0, 2, p277), rOrient(1, 1, 2, s0));
        Word p4197 = rPaste(3, rOrient(0, 0, 2, p338), rOrient(2, 1, 3, p210));
        Word p4264 = rPaste(3, rOrient(0, 0, 4, p338), rOrient(3, 1, 4, p277));
        Word p4315 = rPaste(2, rOrient(0, 0, 0, p4197), rOrient(3, 1, 3, s0));
        Word p4500 = rPaste(3, rOrient(0, 0, 0, p4264), rOrient(1, 1, 4, p168));
        Word p4592 = rPaste(3, rOrient(0, 0, 1, p4315), rOrient(2, 0, 1, p434));
        Word p4795 = rPaste(3, rOrient(0, 0, 1, p4500), rOrient(3, 1, 1, p434));
        Word p5103 = rPaste(3, rOrient(0, 0, 2, p4795), rOrient(1, 1, 4, p4315));
        Word p9877 = rPaste(3, rOrient(0, 0, 0, p5103), rOrient(0, 1, 0, p4592));
        Word pf = rOrient(2, 1, 0, p9877);
        assert(pf == Word{0});
    }
    std::cout << "  Row-paste certificates verified: k=-1 (3 pastes, 2 fifths), "
              << "k=+1 (7 pastes, 3 fifths), k=+2 (6 pastes, 3 fifths), k=-2 (15 pastes, 3 fifths)\n";

    // 2B: Pure Felsch L=2 w_k=1 closures over <u> and L=3 [a^u, w_k]=1 closures over <a, w_k>
    const auto roots2 = gen_primitive_roots(4, 2);
    const auto roots3 = gen_primitive_roots(4, 3);
    struct WkSpec {
        int k;
        int exp_def;
    };
    for (const auto& sp : std::vector<WkSpec>{{1, 11}, {-1, 38}, {2, 30}, {-2, 58}}) {
        CompactFelsch4 F;
        F.add_rel(make_wk_ua(sp.k), false);
        for (const auto& r : roots2) F.add_rel(r, true);
        auto res = F.run({{0}}, 10000);
        assert(std::get<0>(res) == 1 && std::get<1>(res) == sp.exp_def);
        std::cout << "  Felsch L=2 (w_" << sp.k << " = 1) over <u>: live=1 defined="
                  << std::get<1>(res) << " coinc=" << std::get<2>(res) << "\n";
    }

    Word a_ua = {2}, b_ua = {1, 2, 0};
    for (int k_rig : {2, -2}) {
        Word wk = make_wk_ua(k_rig);
        CompactFelsch4 F;
        F.add_rel(comm_ua(a_ua, wk), false);
        F.add_rel(comm_ua(b_ua, wk), false);
        for (const auto& r : roots3) F.add_rel(r, true);
        auto res = F.run({a_ua, wk}, 50000);
        std::cout << "  Felsch L=3 TwistGroup(" << k_rig << ") + [a^u, w_k]=1 over <a, w_k>: "
                  << "live=" << std::get<0>(res) << " defined=" << std::get<1>(res)
                  << " coinc=" << std::get<2>(res) << "\n";
        assert(std::get<0>(res) == 125);
    }

    // 2C: Exact subgroup orders |<alpha_k, beta_k>| and |<w_k, u>| in Model3125
    // Right multiplication in Model3125: (v, s) * (w, t) = (v + shift_s(w), s + t)
    struct MEl {
        int v[5];
        int s;
    };
    auto mmul = [](const MEl& x, const MEl& y) {
        MEl r{};
        for (int i = 0; i < 5; ++i) r.v[i] = (x.v[i] + y.v[(i + x.s) % 5]) % 5;
        r.s = (x.s + y.s) % 5;
        return r;
    };
    auto minv = [](const MEl& x) {
        MEl r{};
        r.s = (5 - x.s) % 5;
        for (int i = 0; i < 5; ++i) r.v[i] = (5 - x.v[(i + r.s) % 5]) % 5;
        return r;
    };
    auto menc = [](const MEl& x) {
        return x.v[0] + 5 * x.v[1] + 25 * x.v[2] + 125 * x.v[3] + 625 * x.s;
    };
    MEl m1{{0, 0, 0, 0, 0}, 0};
    MEl mu{{0, 0, 0, 0, 0}, 1};
    MEl ma{{1, 0, 0, 0, 4}, 0};
    MEl gens4[4] = {mu, minv(mu), ma, minv(ma)};
    auto eval_m = [&](const Word& w) {
        MEl cur = m1;
        for (int g : w) cur = mmul(cur, gens4[g]);
        return cur;
    };
    auto sub_order = [&](const std::vector<MEl>& gs) {
        std::vector<bool> vis(3125, false);
        std::queue<MEl> bfs;
        vis[static_cast<size_t>(menc(m1))] = true;
        bfs.push(m1);
        int cnt = 0;
        while (!bfs.empty()) {
            MEl cur = bfs.front();
            bfs.pop();
            ++cnt;
            for (const auto& g : gs) {
                for (MEl nxt : {mmul(cur, g), mmul(cur, minv(g))}) {
                    int id = menc(nxt);
                    if (!vis[static_cast<size_t>(id)]) {
                        vis[static_cast<size_t>(id)] = true;
                        bfs.push(nxt);
                    }
                }
            }
        }
        return cnt;
    };

    for (int k : {1, -1, 2, -2}) {
        Word alpha = {0, 0};
        int p1 = 1 - k;
        if (p1 > 0) for (int i = 0; i < p1; ++i) alpha.push_back(2);
        else for (int i = 0; i < -p1; ++i) alpha.push_back(3);

        Word beta = {3, 1};
        int p2 = -k;
        if (p2 > 0) for (int i = 0; i < p2; ++i) beta.push_back(2);
        else for (int i = 0; i < -p2; ++i) beta.push_back(3);

        int ord_ab = sub_order({eval_m(alpha), eval_m(beta)});
        int ord_wu = sub_order({eval_m(make_wk_ua(k)), mu});
        std::cout << "  Model3125 k=" << std::setw(2) << k
                  << ": |<alpha_k, beta_k>|=" << std::setw(4) << ord_ab
                  << " (index " << (3125 / ord_ab) << "), |<w_k, u>|=" << ord_wu << "\n";
        assert(ord_wu == 3125);
        if (k == 1 || k == -1 || k == 2) assert(ord_ab == 3125);
        if (k == -2) assert(ord_ab < 3125 && (3125 % ord_ab == 0) && ((3125 / ord_ab) % 5 == 0));
    }
}

// ============================================================================
// Part 3: Concentric 5-Row Balls & Wreath-Lifted Fin 5 x Omega_0 Witnesses
// ============================================================================

static inline int shift10(int g, int s) {
    int base = g >> 1;
    int sign = g & 1;
    return (((base + (s % 5) + 5) % 5) << 1) | sign;
}

static Word shift_word10(const Word& w, int s) {
    Word r(w.size());
    for (size_t i = 0; i < w.size(); ++i) r[i] = shift10(w[i], s);
    return r;
}

struct FlatRowTable10 {
    std::vector<uint32_t> parent;
    std::array<std::vector<uint32_t>, 10> next;
    std::vector<std::pair<uint32_t, uint32_t>> coinc_q;
    long long coinc = 0;

    explicit FlatRowTable10(size_t reserve_cap = 4096) {
        parent.reserve(reserve_cap);
        for (int g = 0; g < 10; ++g) next[static_cast<size_t>(g)].reserve(reserve_cap);
        new_node(); // 0 = sentinel (undefined)
        new_node(); // 1 = basepoint H_D = <a, w_k>
    }

    uint32_t new_node() {
        uint32_t id = static_cast<uint32_t>(parent.size());
        parent.push_back(id);
        for (int g = 0; g < 10; ++g) next[static_cast<size_t>(g)].push_back(0);
        return id;
    }

    uint32_t find(uint32_t x) {
        while (x && parent[x] != x) {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        return x;
    }

    void set_e(uint32_t a, int g, uint32_t b) {
        a = find(a);
        b = find(b);
        uint32_t f = find(next[static_cast<size_t>(g)][a]);
        if (f) {
            if (f != b) coinc_q.emplace_back(f, b);
            return;
        }
        next[static_cast<size_t>(g)][a] = b;
    }

    void flush_coinc() {
        while (!coinc_q.empty()) {
            auto pr = coinc_q.back();
            coinc_q.pop_back();
            uint32_t a = find(pr.first);
            uint32_t b = find(pr.second);
            if (a == b) continue;
            if (a > b) std::swap(a, b);
            parent[b] = a;
            ++coinc;
            for (int g = 0; g < 10; ++g) {
                uint32_t t = find(next[static_cast<size_t>(g)][b]);
                next[static_cast<size_t>(g)][b] = 0;
                if (t) {
                    set_e(a, g, t);
                    set_e(t, g ^ 1, a);
                }
            }
        }
    }

    void link_pair(uint32_t a, int g, uint32_t b) {
        set_e(a, g, b);
        set_e(b, g ^ 1, a);
        flush_coinc();
    }

    uint32_t step_or_create(uint32_t v, int g) {
        v = find(v);
        uint32_t nv = find(next[static_cast<size_t>(g)][v]);
        if (nv) return nv;
        uint32_t w = new_node();
        link_pair(v, g, w);
        return find(w);
    }

    void trace_loop(uint32_t v, const Word& w) {
        if (w.empty()) return;
        v = find(v);
        int l = 0, r = static_cast<int>(w.size()) - 1;
        uint32_t vl = v, vr = v;
        while (l < r) {
            uint32_t nl = find(next[static_cast<size_t>(w[static_cast<size_t>(l)])][find(vl)]);
            if (nl) {
                vl = nl;
                ++l;
                continue;
            }
            uint32_t nr = find(next[static_cast<size_t>(w[static_cast<size_t>(r)] ^ 1)][find(vr)]);
            if (nr) {
                vr = nr;
                --r;
                continue;
            }
            vl = step_or_create(vl, w[static_cast<size_t>(l)]);
            ++l;
        }
        link_pair(find(vl), w[static_cast<size_t>(l)], find(vr));
    }

    uint32_t eval_if_defined(uint32_t v, const Word& w) {
        v = find(v);
        for (int g : w) {
            uint32_t nv = next[static_cast<size_t>(g)][v];
            if (!nv) return 0;
            v = find(nv);
        }
        return v;
    }

    size_t count_live() {
        size_t live = 0;
        for (size_t i = 1; i < parent.size(); ++i) {
            if (find(static_cast<uint32_t>(i)) == static_cast<uint32_t>(i)) ++live;
        }
        return live;
    }
};

static std::string fmt_ua_word(const Word& w) {
    static const char SYM[4] = {'u', 'U', 'a', 'A'};
    if (w.empty()) return "1";
    std::string s;
    s.reserve(w.size());
    for (int g : w) s.push_back(SYM[g]);
    return s;
}

// Complete a snapshot of FlatRowTable10 into global order-5 permutations on Omega_0,
// lift to Fin 5 x Omega_0 (5 * |Omega_0| points), verify generator laws across 100% of Omega,
// and determine the exact {u, a} TwistLocalWitness ballF2 radius n_exact!
static void complete_and_audit_wreath_witness(FlatRowTable10 T, int k, int round_id,
                                              int max_audit_radius) {
    // Fixed-point pass closing every active partial generator chain on live vertices into a 5-cycle:
    while (true) {
        long long prev_coinc = T.coinc;
        size_t cur_sz = T.parent.size();
        for (int gi = 0; gi < 5; ++gi) {
            int fwd = 2 * gi;
            int bwd = 2 * gi + 1;
            Word g5 = {fwd, fwd, fwd, fwd, fwd};
            size_t snap_sz = T.parent.size();
            for (size_t v = 1; v < snap_sz; ++v) {
                if (T.find(static_cast<uint32_t>(v)) != static_cast<uint32_t>(v)) continue;
                if (T.next[static_cast<size_t>(fwd)][v] != 0 ||
                    T.next[static_cast<size_t>(bwd)][v] != 0) {
                    T.trace_loop(static_cast<uint32_t>(v), g5);
                }
            }
        }
        if (T.coinc == prev_coinc && T.parent.size() == cur_sz) break;
    }

    // Reindex live vertices of Omega_0 densely to 0 .. M0 - 1 (with basepoint find(1) -> 0!)
    uint32_t root = T.find(1);
    std::vector<uint32_t> remap(T.parent.size(), UINT32_MAX);
    remap[root] = 0;
    uint32_t M0 = 1;
    for (size_t v = 1; v < T.parent.size(); ++v) {
        uint32_t rv = T.find(static_cast<uint32_t>(v));
        if (rv == static_cast<uint32_t>(v) && rv != root) {
            remap[rv] = M0++;
        }
    }

    // Materialize the 5 permutations tau_0..tau_4 and inverses on [0 .. M0-1],
    // freeing T.next[g] channel-by-channel so peak RAM never holds both copies!
    std::vector<uint32_t> live_roots;
    live_roots.reserve(M0);
    for (size_t v = 1; v < T.parent.size(); ++v) {
        if (T.find(static_cast<uint32_t>(v)) == static_cast<uint32_t>(v)) {
            live_roots.push_back(static_cast<uint32_t>(v));
        }
    }
    assert(live_roots.size() == M0);

    std::array<std::vector<uint32_t>, 10> perm;
    for (int g = 0; g < 10; ++g) {
        perm[static_cast<size_t>(g)].assign(M0, 0);
        const auto& ng = T.next[static_cast<size_t>(g)];
        auto& pg = perm[static_cast<size_t>(g)];
        for (uint32_t rv : live_roots) {
            uint32_t id = remap[rv];
            uint32_t nv = ng[rv];
            pg[id] = nv ? remap[T.find(nv)] : id; // self-loop (1-cycle) if isolated
        }
        std::vector<uint32_t>().swap(T.next[static_cast<size_t>(g)]);
    }

    // Free remaining T & index tables before full-domain audit!
    {
        std::vector<uint32_t>().swap(live_roots);
        std::vector<uint32_t>().swap(remap);
        FlatRowTable10 empty_tbl(2);
        std::swap(T, empty_tbl);
    }

    // 1. Full-domain verification on Omega_0 (and therefore on Fin 5 x Omega_0 by BS26!):
    //    check tau_i(tau_i^-1(x)) == x and tau_i^5(x) == x at EVERY x in [0 .. M0-1]!
    for (int gi = 0; gi < 5; ++gi) {
        const auto& pf = perm[static_cast<size_t>(2 * gi)];
        const auto& pb = perm[static_cast<size_t>(2 * gi + 1)];
        for (uint32_t x = 0; x < M0; ++x) {
            assert(pb[pf[x]] == x && pf[pb[x]] == x);
            uint32_t y = pf[pf[pf[pf[pf[x]]]]];
            assert(y == x);
        }
    }

    // Wreath action evaluation on Fin 5 x Omega_0 (matching Lean left action via right-to-left
    // or right coset action: note fixing/moving basepoint (0, 0) agrees in both conventions,
    // because rho(w)(p) = p <=> rho(w^-1)(p) = p! Let's evaluate exact Lean left action:
    //   wreathU(layer, x)   = ((layer + 1) % 5, x)
    //   wreathU^-1(layer,x) = ((layer + 4) % 5, x)
    //   wreathA(layer, x)   = (layer, tau_{layer}(x))
    //   wreathA^-1(layer,x) = (layer, tau_{layer}^-1(x))
    // Wait: check cj(wreathA, wreathU)(0, x) = (wreathU^-1 * wreathA * wreathU)(0, x):
    //   In Lean Perm multiplication, (f * g)(p) = f(g(p)) — RIGHT-TO-LEFT!
    //   So applying word w = [w_0, w_1, ..., w_{L-1}] as Lean Perm product w_0 * w_1 * ... * w_{L-1}
    //   applies w_{L-1} first, down to w_0!
    //   Let's check on cj(a, u) = [U, a, u] = [1, 2, 0] applied right-to-left to (0, x):
    //     step 0 ('u'=0): (1, x)
    //     step 1 ('a'=2): (1, tau_1(x))
    //     step 2 ('U'=1): (0, tau_1(x))!
    //   And wk = b * a^k * c^-1 applied right-to-left to (0, 0):
    //     c^-1 = [U, U, A, u, u]: (0,0) -> (2,0) -> (2, tau_2^-1(0)) -> (0, C(0))
    //     a^k: -> (0, a^k(C(0)))
    //     b:   -> (0, b(a^k(C(0))))!
    //   WAIT: in FlatRowTable10, trace_loop(1, wk) traced wk = [b, a^k, C] LEFT-TO-RIGHT:
    //     x -> x . b -> x . b . a^k -> x . b . a^k . C!
    //   So if tau_i(x) := FlatRowTable10.next[2*i][x] (which is the RIGHT action x . a_i!),
    //   then to make Lean's LEFT action (f * g)(p) = f(g(p)) match x . (w_0 w_1 ... w_{L-1}),
    //   we define rho(g)(p) = p . g^-1 (the standard left action induced by a right action,
    //   as noted in ActionResults.md L77!), OR apply w left-to-right!
    //   Wait: check rho(g)(p) = p . g^-1!
    //     (rho(x * y))(p) = p . (x * y)^-1 = (p . y^-1) . x^-1 = rho(x)(rho(y)(p)) — TRUE HOMOMORPHISM!
    //     Let's check rho(cj(a, u))(0, x) = rho(u^-1 * a * u)(0, x):
    //       1. rho(u)(0, x) = (0, x) . u^-1: if right-u is (i - 1, x), then left-rho(u) is (i + 1, x)!
    //       2. rho(a)(1, x) = (1, x) . a_1^-1 = (1, tau_1^-1(x)), so rho(a^-1)(1, x) = (1, tau_1(x))!
    //       3. rho(u^-1)(1, y) = (0, y)!
    //     Then rho(wk)(0, 0) = (0, ((0 . C^-1?)...)) = (0, 0 . (b a^k C)^-1) = (0, 0) because 0 . (b a^k C) = 0!
    //   Let's verify BOTH directly on basepoint (0, 0) right now with assertions!!
    auto apply_left_hom_gen = [&](int sym, std::pair<int, uint32_t> pt) -> std::pair<int, uint32_t> {
        // sym: 0 = u, 1 = U, 2 = a, 3 = A
        // Right action on (layer, x):
        //   (layer, x) . u   = ((layer + 4) % 5, x)
        //   (layer, x) . U   = ((layer + 1) % 5, x)
        //   (layer, x) . a   = (layer, perm[2*layer][x])
        //   (layer, x) . A   = (layer, perm[2*layer + 1][x])
        // Left homomorphism rho(w)(pt) := pt . (w^-1):
        //   rho(u)(layer, x) = (layer, x) . U = ((layer + 1) % 5, x)   (matches wreathU!)
        //   rho(U)(layer, x) = (layer, x) . u = ((layer + 4) % 5, x)   (matches wreathU^-1!)
        //   rho(a)(layer, x) = (layer, x) . A = (layer, perm[2*layer + 1][x])
        //   rho(A)(layer, x) = (layer, x) . a = (layer, perm[2*layer][x])
        if (sym == 0) return {(pt.first + 1) % 5, pt.second};
        if (sym == 1) return {(pt.first + 4) % 5, pt.second};
        if (sym == 2) return {pt.first, perm[static_cast<size_t>(2 * pt.first + 1)][pt.second]};
        return {pt.first, perm[static_cast<size_t>(2 * pt.first)][pt.second]};
    };
    auto eval_left_hom = [&](const Word& w, std::pair<int, uint32_t> pt) {
        // In Equiv.Perm, (g_0 * g_1 * ... * g_{m-1})(pt) applies g_{m-1} first down to g_0!
        for (int idx = static_cast<int>(w.size()) - 1; idx >= 0; --idx) {
            pt = apply_left_hom_gen(w[static_cast<size_t>(idx)], pt);
        }
        return pt;
    };

    const std::pair<int, uint32_t> base_p = {0, 0};
    const Word fA = {2};
    const Word fWk = make_wk_ua(k);
    const Word fTw = comm_ua(fA, fWk);
    const Word fE = comm_ua(fA, {1, 2, 0});

    assert(eval_left_hom(fA, base_p) == base_p);
    assert(eval_left_hom(fWk, base_p) == base_p);
    assert(eval_left_hom(fTw, base_p) == base_p);
    auto moved_E = eval_left_hom(fE, base_p);
    if (moved_E == base_p) {
        std::cout << "    [WreathAudit k=" << k << " round=" << round_id << "] "
                  << "|Omega_0|=" << M0 << " E(p)==p (COLLAPSED under g5 closure!)\n";
        assert(k == 1 || k == -1);
        return;
    }

    // Sweep ballF2(n) level-by-level n = 1 .. max_audit_radius!
    // Note: since u^5 = a^5 = 1 holds globally on Fin 5 x Omega_0, every word in ballF2(n)
    // equals a reduced word of length <= n with no inverse-adjacent pairs and no x^3!
    // Wait: to match `ballF2 n` in BS26 100% WITHOUT relying on x^3 -> x^-2 shortening (which could
    // change length 3 to length 2, only making the reduced set LARGER or SMALLER — wait: x^3 has
    // length 3 while x^-2 has length 2 <= 3, so every word of length <= n reduces via free
    // cancellation + x^3 -> x^-2 + x^4 -> x^-1 to a word of length <= n with <= 2 consecutive
    // equal letters!), every single word in `ballF2 n` has the EXACT SAME ρ-image as a word of
    // length <= n with no `g g^-1` and no `g g g`!
    int certified_n = 0;
    std::string fail_reason;
    Word first_fail_v;
    size_t fail_layer_words = 0;
    size_t fail_layer_fifth = 0;
    size_t fail_layer_twist = 0;

    std::vector<Word> prev_layer = {{}};
    for (int n = 1; n <= max_audit_radius; ++n) {
        std::vector<Word> cur_layer;
        cur_layer.reserve(prev_layer.size() * 3);
        for (const auto& w : prev_layer) {
            for (int g = 0; g < 4; ++g) {
                if (!w.empty() && (w.back() ^ 1) == g) continue;
                size_t m = w.size();
                if (m >= 2 && w[m - 1] == g && w[m - 2] == g) continue;
                Word nw = w;
                nw.push_back(g);
                cur_layer.push_back(std::move(nw));
            }
        }

        // Parallel exhaustive check across 100% of cur_layer (no early break), recording both
        // total fifth-power / twist-conjugate failure counts and the lexicographically first failure
        unsigned int nth = std::min(16U, std::max(1U, std::thread::hardware_concurrency()));
        if (cur_layer.size() < 4096) nth = 1;
        std::mutex fail_mtx;
        size_t best_fail_idx = SIZE_MAX;
        size_t total_fifth_fails = 0;
        size_t total_twist_fails = 0;

        auto worker = [&](size_t lo, size_t hi) {
            size_t loc_fifth = 0;
            size_t loc_twist = 0;
            size_t loc_best_idx = SIZE_MAX;
            Word loc_best_v;
            std::string loc_best_reason;
            for (size_t idx = lo; idx < hi; ++idx) {
                const Word& v = cur_layer[idx];
                // 1. Check rho(v^5)(base_p) == base_p (apply v five times!)
                std::pair<int, uint32_t> q = base_p;
                for (int r = 0; r < 5; ++r) q = eval_left_hom(v, q);
                if (q != base_p) {
                    ++loc_fifth;
                    if (idx < loc_best_idx) {
                        loc_best_idx = idx;
                        loc_best_v = v;
                        loc_best_reason = "fifth(v^5)";
                    }
                }
                // 2. Check rho(v^-1 * fTw * v)(base_p) == base_p:
                //    in left hom, rho(v^-1 * fTw * v)(base_p) == base_p <=>
                //    rho(fTw)(rho(v)(base_p)) == rho(v)(base_p)!
                std::pair<int, uint32_t> pv = eval_left_hom(v, base_p);
                if (eval_left_hom(fTw, pv) != pv) {
                    ++loc_twist;
                    if (idx < loc_best_idx) {
                        loc_best_idx = idx;
                        loc_best_v = v;
                        loc_best_reason = "twist([a,w_k]^v)";
                    }
                }
            }
            if (loc_fifth > 0 || loc_twist > 0) {
                std::lock_guard<std::mutex> lk(fail_mtx);
                total_fifth_fails += loc_fifth;
                total_twist_fails += loc_twist;
                if (loc_best_idx < best_fail_idx) {
                    best_fail_idx = loc_best_idx;
                    first_fail_v = std::move(loc_best_v);
                    fail_reason = std::move(loc_best_reason);
                }
            }
        };

        if (nth == 1) {
            worker(0, cur_layer.size());
        } else {
            std::vector<std::thread> pool;
            size_t chunk = (cur_layer.size() + nth - 1) / nth;
            for (unsigned int t = 0; t < nth; ++t) {
                size_t lo = t * chunk;
                size_t hi = std::min(cur_layer.size(), lo + chunk);
                if (lo < hi) pool.emplace_back(worker, lo, hi);
            }
            for (auto& th : pool) th.join();
        }

        if (best_fail_idx != SIZE_MAX) {
            fail_layer_words = cur_layer.size();
            fail_layer_fifth = total_fifth_fails;
            fail_layer_twist = total_twist_fails;
            assert(fail_layer_fifth == 0);
            break;
        }
        certified_n = n;
        prev_layer = std::move(cur_layer);
    }

    uint64_t omega_pts = 5ULL * static_cast<uint64_t>(M0);
    std::cout << "    [WreathAudit k=" << k << " round=" << round_id << "] "
              << "|Omega_0|=" << M0 << " |Fin5 x Omega_0|=" << omega_pts
              << " E(p)=(" << moved_E.first << "," << moved_E.second << ")!=p"
              << " certified_ballF2_radius=" << certified_n;
    if (!first_fail_v.empty()) {
        std::cout << " first_fail@" << (certified_n + 1) << "=" << fail_reason
                  << ":" << fmt_ua_word(first_fail_v)
                  << " (layer_words=" << fail_layer_words
                  << " fifth_fails=" << fail_layer_fifth
                  << " twist_fails=" << fail_layer_twist << ")";
    }
    std::cout << "\n";

    // Also test W_42(u, a) and the 12 (k=2) / 14 (k=-2) residual commutators [W_42, g E g^-1]
    // on Fin 5 x Omega_0! (x=u=0, X=U=1, y=a=2, Y=A=3)
    if (k == 2 || k == -2) {
        auto parse_xy = [](const std::string& s) {
            Word w;
            w.reserve(s.size());
            for (char ch : s) {
                if (ch == 'x') w.push_back(0);
                else if (ch == 'X') w.push_back(1);
                else if (ch == 'y') w.push_back(2);
                else if (ch == 'Y') w.push_back(3);
            }
            return w;
        };
        const Word fW42 = parse_xy("YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx");
        assert(fW42.size() == 42);
        const std::vector<std::string> conj_strs = (k == 2)
            ? std::vector<std::string>{
                  "yxyyxxyxy", "XYX", "yxyyXXyXXyxy", "", "yxyyx", "yxyy",
                  "XYXXYxYXX", "XYXYXYYXX", "yxyyxyxy", "YXYX", "yxyyXXyXXyxyX", "yxyyxxyXX"}
            : std::vector<std::string>{
                  "yxyyxxyxy", "XYXYXYxy", "yxyyx", "XYXYXXyx", "yxyyxxyXyx", "yxyyxYX",
                  "XYXYXYYXyyxy", "yxyyXYxx", "XYXYXYYX", "XYXYXXyyx", "yxYx",
                  "yxyyxxyxyx", "yxyyXyx", "yxyyXYxYx"};
        bool w42_moves_base = (eval_left_hom(fW42, base_p) != base_p);
        uint32_t sample_lim = std::min<uint32_t>(M0, 50000U);
        bool w42_moves_any = w42_moves_base;
        for (uint32_t sx = 0; sx < sample_lim && !w42_moves_any; ++sx) {
            if (eval_left_hom(fW42, {0, sx}) != std::make_pair(0, sx)) w42_moves_any = true;
        }
        int comm_move_base = 0, comm_move_sample = 0;
        for (const auto& gs : conj_strs) {
            Word g = parse_xy(gs);
            Word gi = inv_word(g);
            Word gEg = g;
            gEg.insert(gEg.end(), fE.begin(), fE.end());
            gEg.insert(gEg.end(), gi.begin(), gi.end());
            Word R_s = comm_ua(fW42, free_reduce(gEg));
            bool mb = (eval_left_hom(R_s, base_p) != base_p);
            if (mb) ++comm_move_base;
            bool ms = mb;
            for (uint32_t sx = 0; sx < sample_lim && !ms; ++sx) {
                if (eval_left_hom(R_s, {0, sx}) != std::make_pair(0, sx)) ms = true;
            }
            if (ms) ++comm_move_sample;
        }
        std::cout << "      [ResidualBasisProbe k=" << k << " round=" << round_id << "] "
                  << "W42_moves_base=" << (w42_moves_base ? 1 : 0)
                  << " W42_moves_sample=" << (w42_moves_any ? 1 : 0)
                  << " [W42,gEg^-1]_move_base=" << comm_move_base << "/" << conj_strs.size()
                  << " move_sample(50k)=" << comm_move_sample << "/" << conj_strs.size() << "\n";
    }
}

static void run_concentric_row_ball(int k, int max_rounds, bool full_mode) {
    // Build w_k = b * a^k * C in 10-symbol row alphabet {0=a,1=A, 2=b,3=B, 4=c,5=C, 6=d,7=D, 8=e,9=E}
    Word wk = {2};
    if (k > 0) for (int i = 0; i < k; ++i) wk.push_back(0);
    else for (int i = 0; i < -k; ++i) wk.push_back(1);
    wk.push_back(5);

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
            cyc.reserve(tws.size());
            for (size_t j = 0; j < tws.size(); ++j) cyc.push_back(tws[(rot + j) % tws.size()]);
            tw_rots.push_back(std::move(cyc));
        }
    }

    // L <= 4 reduced words on 10 symbols (no g g^-1, no g^3) -> step-norm relators graded by L
    std::vector<Word> roots10;
    {
        Word cur;
        auto gen10 = [&](auto& self) -> void {
            if (!cur.empty()) roots10.push_back(cur);
            if (cur.size() == 4) return;
            for (int g = 0; g < 10; ++g) {
                if (!cur.empty() && (cur.back() ^ 1) == g) continue;
                size_t m = cur.size();
                if (m >= 2 && cur[m - 1] == g && cur[m - 2] == g) continue;
                cur.push_back(g);
                self(self);
                cur.pop_back();
            }
        };
        gen10(gen10);
    }
    std::vector<std::pair<int, Word>> norm_rels;
    norm_rels.reserve(roots10.size() * 5);
    for (const auto& r : roots10) {
        for (int s = 0; s < 5; ++s) {
            Word nr;
            nr.reserve(r.size() * 5);
            for (int j = 0; j < 5; ++j) {
                Word rs = shift_word10(r, j * s);
                nr.insert(nr.end(), rs.begin(), rs.end());
            }
            nr = free_reduce(nr);
            if (!nr.empty()) norm_rels.push_back({static_cast<int>(r.size()), std::move(nr)});
        }
    }

    // Also precompute reduced L == 5 roots on 10 symbols (no g g^-1, no g^3) for d <= round - 5:
    std::vector<Word> roots10_L5;
    {
        Word cur;
        auto gen10_5 = [&](auto& self) -> void {
            if (cur.size() == 5) {
                roots10_L5.push_back(cur);
                return;
            }
            for (int g = 0; g < 10; ++g) {
                if (!cur.empty() && (cur.back() ^ 1) == g) continue;
                size_t m = cur.size();
                if (m >= 2 && cur[m - 1] == g && cur[m - 2] == g) continue;
                cur.push_back(g);
                self(self);
                cur.pop_back();
            }
        };
        gen10_5(gen10_5);
    }

    size_t reserve_sz = (full_mode && (k == 2 || k == -2)) ? 55000000ULL : 4000000ULL;
    FlatRowTable10 T(reserve_sz);
    T.trace_loop(1, {0});
    T.trace_loop(1, wk);
    const Word E10 = {1, 3, 0, 2};
    {
        uint32_t v = 1;
        for (int g : E10) v = T.step_or_create(v, g);
    }

    std::cout << "  [RowBall k=" << k << ", |tw0|=" << tw0.size()
              << ", norm_rels_L1..4=" << norm_rels.size()
              << ", roots_L5=" << roots10_L5.size() << "]\n";

    Word nr_buf;
    nr_buf.reserve(30);
    for (int round = 1; round <= max_rounds; ++round) {
        auto t0 = std::chrono::steady_clock::now();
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
                    if (dist[nv] == -1) {
                        dist[nv] = dist[v] + 1;
                        bfs.push_back(nv);
                    }
                }
            }
        }

        for (uint32_t v : bfs) {
            int d = dist[v];
            for (const auto& tw : tw_rots) T.trace_loop(T.find(v), tw);
            int allowed_L = std::min(6, std::max(1, round - d));
            int cap_L4 = std::min(4, allowed_L);
            for (const auto& pr : norm_rels) {
                if (pr.first <= cap_L4) T.trace_loop(T.find(v), pr.second);
            }
            if (allowed_L >= 5) {
                for (const auto& r5 : roots10_L5) {
                    for (int s = 0; s < 5; ++s) {
                        nr_buf.clear();
                        for (int j = 0; j < 5; ++j) {
                            for (int g : r5) nr_buf.push_back(shift10(g, j * s));
                        }
                        T.trace_loop(T.find(v), nr_buf);
                    }
                    if (allowed_L >= 6) {
                        int last1 = r5[4], last2 = r5[3];
                        for (int g6 = 0; g6 < 10; ++g6) {
                            if ((last1 ^ 1) == g6) continue;
                            if (last1 == g6 && last2 == g6) continue;
                            for (int s = 0; s < 5; ++s) {
                                nr_buf.clear();
                                for (int j = 0; j < 5; ++j) {
                                    for (int g : r5) nr_buf.push_back(shift10(g, j * s));
                                    nr_buf.push_back(shift10(g6, j * s));
                                }
                                T.trace_loop(T.find(v), nr_buf);
                            }
                        }
                    }
                }
            }
        }
        // Free dist & bfs immediately before snapshot/audit
        {
            std::vector<int>().swap(dist);
            std::vector<uint32_t>().swap(bfs);
        }

        size_t alloc = T.parent.size() - 1;
        size_t live = T.count_live();
        uint32_t e1 = T.eval_if_defined(1, E10);
        uint32_t r1 = T.find(1);
        double secs = std::chrono::duration<double>(
            std::chrono::steady_clock::now() - t0).count();

        std::cout << "    round=" << round
                  << " alloc=" << alloc
                  << " live=" << live
                  << " coinc=" << T.coinc
                  << " E(1)==1? " << (e1 == r1 ? "YES (COLLAPSED!)" : "NO")
                  << " (" << std::fixed << std::setprecision(2) << secs << "s)\n";

        if ((k == 1 || k == -1) && round == 4) assert(live == 25 && e1 == r1);

        if (e1 == r1 && live <= 25) break;

        // Audit wreath-lifted TwistLocalWitness at key rounds!
        if (((k == 1 || k == -1) && round == 3) ||
            ((k == 2 || k == -2) && (round == 4 || round == 5)) ||
            (full_mode && (k == 2 || k == -2) && round >= 6)) {
            if (round == max_rounds) {
                complete_and_audit_wreath_witness(std::move(T), k, round, 18);
                return;
            } else {
                FlatRowTable10 snap = T;
                complete_and_audit_wreath_witness(std::move(snap), k, round, 16);
            }
        }
    }
}

int main(int argc, char** argv) {
    bool full_mode = false;
    bool part3_only = false;
    int override_max_round = -1;
    for (int i = 1; i < argc; ++i) {
        std::string arg(argv[i]);
        if (arg == "--full") full_mode = true;
        else if (arg == "--part3-only") part3_only = true;
        else if (arg == "--max-round" && i + 1 < argc) {
            override_max_round = std::stoi(argv[++i]);
        }
    }

    auto t_start = std::chrono::steady_clock::now();
    if (!part3_only) {
        verify_integral_Z_abelianization();
        verify_wk_collapse_and_rigidity();
    }

    std::cout << "=== Part 3: Concentric 5-Row Balls & Wreath-Lifted TwistLocalWitness Audit ===\n";
    run_concentric_row_ball(1, 5, false);
    run_concentric_row_ball(-1, 5, false);
    int tw2_rounds = override_max_round > 0 ? override_max_round : (full_mode ? 6 : 5);
    run_concentric_row_ball(2, tw2_rounds, full_mode);
    run_concentric_row_ball(-2, tw2_rounds, full_mode);

    double total_s = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - t_start).count();
    std::cout << "ALL CHECKS PASSED (" << (full_mode ? "--full" : "default")
              << ", " << std::fixed << std::setprecision(2) << total_s << "s)\n";
    return 0;
}
