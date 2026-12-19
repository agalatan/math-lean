// gemini-6135, #103 (resolves burnside-joint Open Problem O4 on W_52 = [x, d, d, d])
// Self-contained exact mod-5 verifier proving that matching the 52-letter target
// W_52 = [x, d, d, d] (d = x x^y x^{-1} (x^y)^{-1}) through degree 11 over F_5 requires
// AT LEAST FOURTEEN nonzero-vector fifth-power roots (allowing arbitrarily many zero-vector
// roots and arbitrary factor ordering), and that 14 roots (5 lines: 1 pair + 4 triples)
// are sharp for the prefix-subtracted linear span relaxation at degrees 10 and 11.
//
// Compile & run (keep assertions enabled; do not pass -DNDEBUG):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror code/FourteenFactorsW52.cpp -o /tmp/FourteenFactorsW52
//   /tmp/FourteenFactorsW52          # full unconditional >= 14 proof + 14-root sharpness (~5s)
//   /tmp/FourteenFactorsW52 --deg11  # also checks degree-11 ranks (285/287) on the 24 delta=0 tuples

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
#include <string>
#include <vector>

static constexpr int RECIP[5] = {0, 1, 3, 2, 4};
inline int mod5(int k) { int r = k % 5; return r < 0 ? r + 5 : r; }
inline int bit_width32(int i) { return 1 << (31 - __builtin_clz(static_cast<unsigned>(i))); }

static std::vector<uint8_t> times_series(const std::vector<uint8_t>& a, const std::vector<uint8_t>& b, int cap) {
    std::vector<uint8_t> out(cap, 0);
    int la = std::min(static_cast<int>(a.size()), cap), lb = static_cast<int>(b.size());
    for (int i = 1; i < la; ++i) {
        if (!a[i]) continue;
        uint8_t ai = a[i];
        for (int j = 1; j < lb; ++j) {
            int wj = bit_width32(j);
            if (1LL * i * wj >= cap) break;
            if (!b[j]) continue;
            int k = (i - 1) * wj + j;
            out[k] = static_cast<uint8_t>((out[k] + ai * b[j]) % 5);
        }
    }
    return out;
}

static std::vector<uint8_t> word_series(const std::string& w, int cap) {
    std::vector<uint8_t> a(cap, 0);
    a[1] = 1;
    for (char c : w) {
        int bit = (c == 'y' || c == 'Y') ? 1 : 0;
        if (c == 'x' || c == 'y') {
            for (int i = cap / 2 - 1; i >= 1; --i)
                a[2 * i + bit] = static_cast<uint8_t>((a[2 * i + bit] + a[i]) % 5);
        } else {
            for (int i = 1; i < cap / 2; ++i)
                a[2 * i + bit] = static_cast<uint8_t>(mod5(a[2 * i + bit] - a[i]));
        }
    }
    return a;
}

static std::string inv_str(const std::string& w) {
    std::string out;
    out.reserve(w.size());
    for (auto it = w.rbegin(); it != w.rend(); ++it) {
        char c = *it;
        out.push_back((c >= 'A' && c <= 'Z') ? static_cast<char>(c - 'A' + 'a') : static_cast<char>(c - 'a' + 'A'));
    }
    return out;
}

static std::string comm_str(const std::string& a, const std::string& b) { return inv_str(a) + inv_str(b) + a + b; }

static bool is_lyndon(const std::string& w) {
    for (size_t i = 1; i < w.size(); ++i) if (!(w < w.substr(i))) return false;
    return true;
}

static std::string lyndon_bracket(const std::string& w) {
    if (w.size() == 1) return w;
    size_t i = 1;
    while (!is_lyndon(w.substr(i))) ++i;
    return comm_str(lyndon_bracket(w.substr(0, i)), lyndon_bracket(w.substr(i)));
}

struct LinearSpan {
    std::map<int, std::vector<uint8_t>> piv;

    bool push(std::vector<uint8_t> v) {
        const int n = static_cast<int>(v.size());
        for (int j = 0; j < n; ++j) {
            if (!v[j]) continue;
            auto it = piv.find(j);
            if (it == piv.end()) {
                int inv = RECIP[v[j]];
                for (int i = j; i < n; ++i) v[i] = static_cast<uint8_t>((v[i] * inv) % 5);
                piv.emplace(j, std::move(v));
                return true;
            }
            int c = 5 - v[j];
            const auto& row = it->second;
            for (int i = j; i < n; ++i) v[i] = static_cast<uint8_t>((v[i] + c * row[i]) % 5);
        }
        return false;
    }

    bool contains(std::vector<uint8_t> v) const {
        const int n = static_cast<int>(v.size());
        for (int j = 0; j < n; ++j) {
            if (!v[j]) continue;
            auto it = piv.find(j);
            if (it == piv.end()) return false;
            int c = 5 - v[j];
            const auto& row = it->second;
            for (int i = j; i < n; ++i) v[i] = static_cast<uint8_t>((v[i] + c * row[i]) % 5);
        }
        return true;
    }

    int size() const { return static_cast<int>(piv.size()); }
};

struct DegreeContext {
    int degree, N, rootCap, vecLen;
    std::vector<std::string> dirs = {"x", "xy", "xyy", "xyyy", "xyyyy", "y"};
    std::vector<std::pair<int, std::vector<uint8_t>>> gens;
    std::vector<uint8_t> target;
    std::vector<std::vector<std::vector<uint8_t>>> roots, logs;
    std::vector<std::vector<uint8_t>> rowsByDir[6];
    std::vector<std::vector<uint8_t>> zero_rows;
    std::vector<std::vector<std::vector<std::vector<uint8_t>>>> fixed_diff;

    explicit DegreeContext(int deg, bool build_all_fixed)
        : degree(deg), N(2 << deg), rootCap(2 << (deg - 4)), vecLen(N - 32) {
        for (int i = 4; i < rootCap; ++i) {
            std::string bits;
            for (int b = 30 - __builtin_clz(i); b >= 0; --b) bits.push_back(((i >> b) & 1) ? 'y' : 'x');
            if (is_lyndon(bits)) {
                gens.emplace_back(static_cast<int>(bits.size()) - 1, word_series(lyndon_bracket(bits), rootCap));
            }
        }
        for (char c : {'x', 'y'}) gens.emplace_back(4, word_series(std::string(5, c), rootCap));
        std::stable_sort(gens.begin(), gens.end(), [](const auto& a, const auto& b) { return a.first < b.first; });

        std::string d = "xYxyXYXy";
        std::string w52 = comm_str(comm_str(comm_str("x", d), d), d);
        auto full_t = word_series(w52, N);
        full_t[1] = 0;
        for (int i = 0; i < 1024; ++i) assert(full_t[i] == 0);
        target.assign(full_t.begin() + 32, full_t.end());

        roots.resize(6, std::vector<std::vector<uint8_t>>(5));
        logs.resize(6, std::vector<std::vector<uint8_t>>(5));
        for (int i = 0; i < 6; ++i) {
            auto a = word_series(dirs[i], rootCap);
            for (int q = 0; q < 5; ++q) {
                roots[i][q] = a;
                logs[i][q] = log5(a);
                a = times_series(a, gens[0].second, rootCap);
            }
            rowsByDir[i] = build_rows(dirs[i]);
            assert(static_cast<int>(rowsByDir[i].size()) == (deg == 10 ? 57 : 128));
        }
        zero_rows = build_rows("");
        assert(static_cast<int>(zero_rows.size()) == (deg == 10 ? 1 : 3));

        if (build_all_fixed) {
            fixed_diff.resize(6, std::vector<std::vector<std::vector<uint8_t>>>(5));
            for (int i = 0; i < 6; ++i)
                for (int q = 0; q < 5; ++q)
                    fixed_diff[i][q] = differences(roots[i][q], 1, 1);
        }
    }

    void check_primitives_and_support() const {
        const int expected_prim[8] = {0, 0, 1, 2, 3, 8, 9, 18};
        for (int n = 2; n <= degree - 4; ++n) {
            int m = 1 << n;
            std::map<long long, std::vector<uint8_t>> split;
            for (int col = 0; col < m; ++col) {
                for (int mask = 1; mask < m - 1; ++mask) {
                    int left = 1, right = 1;
                    for (int i = n - 1; i >= 0; --i) {
                        int bit = (col >> i) & 1;
                        if ((mask >> i) & 1) left = left * 2 + bit;
                        else right = right * 2 + bit;
                    }
                    long long key = 1LL * left * (2 * m) + right;
                    auto& row = split[key];
                    if (row.empty()) row.assign(m, 0);
                    row[col] = static_cast<uint8_t>((row[col] + 1) % 5);
                }
            }
            LinearSpan rel, lie;
            for (const auto& [_, row] : split) rel.push(row);
            assert(m - rel.size() == expected_prim[n]);
            for (const auto& [cost, z] : gens) {
                if (cost == n - 1) {
                    assert(z[1] == 1);
                    std::vector<uint8_t> v(z.begin() + m, z.begin() + 2 * m);
                    for (const auto& [_, row] : split) {
                        int dot = 0;
                        for (int i = 0; i < m; ++i) dot = (dot + row[i] * v[i]) % 5;
                        assert(dot == 0);
                    }
                    assert(lie.push(v));
                }
            }
            assert(lie.size() == expected_prim[n]);
        }

        // Independent degree-5 tensor powers across all 6 projective lines
        LinearSpan tensors;
        for (const auto& s : dirs) {
            auto f = fifth(word_series(s, rootCap));
            assert(tensors.push(std::vector<uint8_t>(f.begin() + 32, f.begin() + 64)));
        }
        assert(tensors.size() == 6);

        // 64-mask support verification
        const int exp_rk[7] = {0, 0, 0, degree == 10 ? 154 : 321, degree == 10 ? 184 : 364,
                               degree == 10 ? 197 : 381, degree == 10 ? 198 : 382};
        int admitted_by_lines[7] = {0};
        for (int mask = 0; mask < 64; ++mask) {
            int lines = __builtin_popcount(static_cast<unsigned>(mask));
            if (lines < 3) continue;
            LinearSpan S;
            for (const auto& v : zero_rows) S.push(v);
            for (int i = 0; i < 6; ++i)
                if ((mask >> i) & 1)
                    for (const auto& v : rowsByDir[i]) S.push(v);
            assert(S.size() == exp_rk[lines]);
            bool ok = S.contains(target);
            bool allowed = (lines >= 5) || (degree == 10 && lines == 4 && (mask & 1));
            assert(ok == allowed);
            if (ok) admitted_by_lines[lines]++;
        }
        if (degree == 11) {
            assert(admitted_by_lines[3] == 0 && admitted_by_lines[4] == 0 &&
                   admitted_by_lines[5] == 6 && admitted_by_lines[6] == 1);
        }
    }

    std::vector<uint8_t> fifth(std::vector<uint8_t> a) const {
        a[1] = 0;
        auto sq = times_series(a, a, N);
        return times_series(times_series(sq, sq, N), a, N);
    }

    std::vector<uint8_t> log5(const std::vector<uint8_t>& a) const {
        auto v = fifth(a), s = times_series(v, v, N);
        std::vector<uint8_t> out(vecLen);
        for (int i = 0; i < vecLen; ++i) out[i] = static_cast<uint8_t>((v[i + 32] + 2 * s[i + 32]) % 5);
        return out;
    }

    std::vector<uint8_t> cut(const std::vector<uint8_t>& v, int d) const {
        return std::vector<uint8_t>(v.begin(), v.begin() + ((2 << d) - 32));
    }

    static std::vector<uint8_t> sub_vec(const std::vector<uint8_t>& v, const std::vector<uint8_t>& w) {
        std::vector<uint8_t> out(v.size());
        for (size_t i = 0; i < v.size(); ++i) out[i] = static_cast<uint8_t>(mod5(v[i] - w[i]));
        return out;
    }

    static void add_scaled(std::vector<uint8_t>& v, const std::vector<uint8_t>& w, int k = 1) {
        k = mod5(k);
        if (!k) return;
        for (size_t i = 0; i < v.size(); ++i) v[i] = static_cast<uint8_t>((v[i] + k * w[i]) % 5);
    }

    std::vector<std::vector<uint8_t>> build_rows(const std::string& s) const {
        LinearSpan S;
        auto visit = [&](auto& self, const std::vector<uint8_t>& a, int k, int budget) -> void {
            S.push(log5(a));
            for (int j = k; j < static_cast<int>(gens.size()); ++j) {
                const auto& [cost, b] = gens[j];
                auto z = a;
                for (int e = 1; e <= 4 && e * cost <= budget; ++e) {
                    z = times_series(z, b, rootCap);
                    self(self, z, j + 1, budget - e * cost);
                }
            }
        };
        visit(visit, word_series(s, rootCap), 0, degree - 5);
        std::vector<std::vector<uint8_t>> out;
        for (auto& [_, row] : S.piv) out.push_back(row);
        return out;
    }

    std::vector<std::vector<uint8_t>> differences(const std::vector<uint8_t>& base, int start, int keep) const {
        LinearSpan S;
        auto visit = [&](auto& self, const std::vector<uint8_t>& a, const std::vector<uint8_t>& prefix, int k, int budget) -> void {
            if (k > start && gens[k - 1].first > keep) S.push(sub_vec(log5(a), log5(prefix)));
            for (int j = k; j < static_cast<int>(gens.size()); ++j) {
                const auto& [cost, b] = gens[j];
                auto z = a;
                for (int e = 1; e <= 4 && e * cost <= budget; ++e) {
                    z = times_series(z, b, rootCap);
                    self(self, z, cost <= keep ? z : prefix, j + 1, budget - e * cost);
                }
            }
        };
        visit(visit, base, base, start, degree - 5);
        std::vector<std::vector<uint8_t>> out;
        for (auto& [_, row] : S.piv) out.push_back(row);
        return out;
    }

    std::vector<std::vector<uint8_t>> linear_cols(const std::vector<uint8_t>& base, int cost, int d) const {
        auto ref = log5(base);
        std::vector<std::vector<uint8_t>> out;
        for (const auto& [c, b] : gens)
            if (c == cost) out.push_back(cut(sub_vec(log5(times_series(base, b, rootCap)), ref), d));
        return out;
    }
};

int main(int argc, char** argv) {
    bool check_deg11_pin = (argc > 1 && std::string(argv[1]) == "--deg11");
    auto t0 = std::chrono::steady_clock::now();

    // Step 1: Verify degree-10 and degree-11 primitive bases and 64-mask support (>= 5 lines, each >= 2 roots)
    DegreeContext C10(10, true);
    C10.check_primitives_and_support();
    DegreeContext C11(11, check_deg11_pin);
    C11.check_primitives_and_support();
    std::cout << "[Step 1] Verified primitive bases and 64-mask support at degrees 10 and 11 (>= 5 lines, mult >= 2).\n";

    // Step 2: Verify 5-line (2 pairs + 3 unrestricted -> 0/60) & 5-line sharpness (1 pair + 4 unrestricted -> 30/30)
    {
        std::vector<std::vector<uint8_t>> high[6];
        for (int i = 0; i < 6; ++i) high[i] = C10.differences(C10.roots[i][0], 0, 3);
        int two_pairs_cnt = 0;
        for (int absent = 0; absent < 6; ++absent) {
            for (int e = 0; e < 6; ++e) {
                for (int f = e + 1; f < 6; ++f) {
                    if (e == absent || f == absent) continue;
                    ++two_pairs_cnt;
                    std::vector<std::vector<uint8_t>> free_r = C10.zero_rows;
                    for (int i = 0; i < 6; ++i)
                        if (i != absent && i != e && i != f)
                            free_r.insert(free_r.end(), C10.rowsByDir[i].begin(), C10.rowsByDir[i].end());
                    const int exp_u[3] = {6, 15, 33}, exp_p[3] = {8, 19, 39};
                    for (int idx = 0; idx < 3; ++idx) {
                        int d = 6 + idx;
                        LinearSpan S;
                        for (const auto& v : free_r) S.push(C10.cut(v, d));
                        assert(S.size() == exp_u[idx]);
                        for (int p : {e, f})
                            for (const auto& col : C10.linear_cols(C10.roots[p][0], d - 5, d))
                                assert(S.push(col));
                        assert(S.size() == exp_p[idx]);
                    }
                    LinearSpan S10;
                    for (const auto& v : free_r) S10.push(v);
                    for (int p : {e, f}) for (const auto& v : high[p]) S10.push(v);
                    assert(S10.size() == 173 && !S10.contains(C10.target));
                }
            }
        }
        assert(two_pairs_cnt == 60);

        // 14-root sharpness on 5 lines: 1 absent + 1 paired + 4 unrestricted (2 + 3*4 = 14 roots)
        for (const DegreeContext* ctx : {&C10, &C11}) {
            int admitted = 0;
            for (int absent = 0; absent < 6; ++absent) {
                for (int paired = 0; paired < 6; ++paired) {
                    if (paired == absent) continue;
                    std::vector<std::vector<uint8_t>> free_r = ctx->zero_rows;
                    for (int i = 0; i < 6; ++i)
                        if (i != absent && i != paired)
                            free_r.insert(free_r.end(), ctx->rowsByDir[i].begin(), ctx->rowsByDir[i].end());
                    for (int d : {6, 7, 8}) {
                        LinearSpan S;
                        for (const auto& v : free_r) S.push(ctx->cut(v, d));
                        for (const auto& col : ctx->linear_cols(ctx->roots[paired][0], d - 5, d))
                            assert(S.push(col));
                    }
                    LinearSpan Sfull;
                    for (const auto& v : free_r) Sfull.push(v);
                    for (const auto& v : ctx->differences(ctx->roots[paired][0], 0, 3)) Sfull.push(v);
                    assert(Sfull.size() == (ctx->degree == 10 ? 190 : 374));
                    if (Sfull.contains(ctx->target)) ++admitted;
                }
            }
            assert(admitted == 30);
        }
    }
    std::cout << "[Step 2] Verified 5-line bounds: <= 13 roots excluded (0/60 at rk 173); 14 roots (1 pair + 4 triples) admitted in 30/30 spans (rk 190 at deg 10, rk 374 at deg 11).\n";

    // Precompute tails(7), tails(8), and degree-6 moment relation
    LinearSpan deg6_cols;
    std::vector<uint8_t> sum_deg6((2 << 6) - 32, 0);
    for (int i = 0; i < 6; ++i) {
        auto c6 = C10.linear_cols(C10.roots[i][0], 1, 6)[0];
        deg6_cols.push(c6);
        DegreeContext::add_scaled(sum_deg6, c6, 1);
    }
    assert(deg6_cols.size() == 5);
    for (uint8_t x : sum_deg6) assert(x == 0);

    LinearSpan low7, next8, baseZ10;
    for (int i = 0; i < 6; ++i)
        for (int a = 0; a < 5; ++a)
            for (const auto& v : C10.fixed_diff[i][a]) {
                low7.push(C10.cut(v, 7));
                next8.push(C10.cut(v, 8));
            }
    assert(low7.size() == 10 && next8.size() == 33);
    for (const auto& v : C10.zero_rows) baseZ10.push(v);

    // Step 3: Exhaustive 13-Factor (1 Triple + 5 Pairs across 6 lines) Exclusion (Open Problem O4)
    // Case 3A: Nonzero common moment (lambda != 0, normalized to 1)
    int nz_deg7_masks = 0, nz_deg8_pass = 0;
    for (int t = 0; t < 6; ++t) {
        std::array<int, 5> P{};
        int idx = 0;
        for (int i = 0; i < 6; ++i) if (i != t) P[idx++] = i;
        for (int kt = 1; kt <= 4; ++kt) {
            for (int a1 = 0; a1 < 5; ++a1) {
                for (int a2 = a1; a2 < 5; ++a2) {
                    int a3 = mod5(3 * (a1 + a2 - RECIP[kt]));
                    assert(mod5(kt * (a1 + a2 - 2 * a3)) == 1);
                    auto trip = C10.logs[t][a1];
                    DegreeContext::add_scaled(trip, C10.logs[t][a2], 1);
                    DegreeContext::add_scaled(trip, C10.logs[t][a3], 3);
                    std::vector<uint8_t> trip_scaled(C10.vecLen, 0);
                    DegreeContext::add_scaled(trip_scaled, trip, kt);
                    auto trip7 = C10.cut(trip_scaled, 7);

                    for (int n = 0; n < 125; ++n) {
                        std::array<int, 5> m = {0, 0, n % 5, (n / 5) % 5, (n / 25) % 5};
                        auto sum7 = trip7;
                        for (int pi = 0; pi < 5; ++pi) {
                            int line = P[pi];
                            auto d7 = C10.cut(DegreeContext::sub_vec(C10.logs[line][mod5(m[pi] + 3)],
                                                                     C10.logs[line][mod5(m[pi] - 3)]), 7);
                            DegreeContext::add_scaled(sum7, d7, 1);
                        }
                        if (!low7.contains(sum7)) continue;
                        for (int mask = 0; mask < 32; ++mask) {
                            ++nz_deg7_masks;
                            auto sum8 = C10.cut(trip_scaled, 8);
                            for (int pi = 0; pi < 5; ++pi) {
                                int k = 1 + ((mask >> pi) & 1);
                                int half = (3 * RECIP[k]) % 5;
                                int line = P[pi];
                                auto d8 = C10.cut(DegreeContext::sub_vec(C10.logs[line][mod5(m[pi] + half)],
                                                                         C10.logs[line][mod5(m[pi] - half)]), 8);
                                DegreeContext::add_scaled(sum8, d8, k);
                            }
                            if (next8.contains(sum8)) ++nz_deg8_pass;
                        }
                    }
                }
            }
        }
    }
    assert(nz_deg7_masks == 2304 && nz_deg8_pass == 0);

    // Case 3B & 3C: Zero common moment (lambda == 0), (a1, a2, a3) = (mt + delta, mt - delta, mt), delta in {0, 1, 2}
    int z_delta_nz_deg8 = 0, z_delta0_unpinned = 0, z_delta0_pinned10 = 0, z_delta0_pinned11 = 0;
    for (int t = 0; t < 6; ++t) {
        std::array<int, 5> P{};
        int idx = 0;
        for (int i = 0; i < 6; ++i) if (i != t) P[idx++] = i;
        for (int n = 0; n < 125; ++n) {
            std::array<int, 5> m = {0, 0, n % 5, (n / 5) % 5, (n / 25) % 5};
            LinearSpan S10_pairs = baseZ10;
            for (int pi = 0; pi < 5; ++pi)
                for (const auto& v : C10.fixed_diff[P[pi]][m[pi]]) S10_pairs.push(v);

            for (int mt = 0; mt < 5; ++mt) {
                // Subcase 3B: delta in {1, 2} (three distinct quadratic labels on triple line t)
                for (int delta : {1, 2}) {
                    int a1 = mod5(mt + delta), a2 = mod5(mt - delta), a3 = mt;
                    LinearSpan S8;
                    for (int pi = 0; pi < 5; ++pi)
                        for (const auto& v : C10.fixed_diff[P[pi]][m[pi]]) S8.push(C10.cut(v, 8));
                    for (int q : {a1, a2, a3})
                        for (const auto& v : C10.fixed_diff[t][q]) S8.push(C10.cut(v, 8));
                    auto base_trip = C10.logs[t][a1];
                    DegreeContext::add_scaled(base_trip, C10.logs[t][a2], 1);
                    DegreeContext::add_scaled(base_trip, C10.logs[t][a3], 3);
                    for (int kt = 1; kt <= 4; ++kt) {
                        std::vector<uint8_t> M0(C10.vecLen, 0);
                        DegreeContext::add_scaled(M0, base_trip, kt);
                        if (S8.contains(C10.cut(M0, 8))) ++z_delta_nz_deg8;
                    }
                }

                // Subcase 3C: delta == 0 (a1 = a2 = a3 = mt)
                LinearSpan S10 = S10_pairs;
                for (const auto& v : C10.fixed_diff[t][mt]) S10.push(v);
                if (!S10.contains(C10.target)) continue;
                ++z_delta0_unpinned;

                // Degree-8 cubic pinning modulo triple line t + all 15 quartic columns of the 5 paired lines
                LinearSpan S8_t;
                for (const auto& v : C10.fixed_diff[t][mt]) S8_t.push(C10.cut(v, 8));
                assert(S8_t.size() == 5);
                for (int pi = 0; pi < 5; ++pi)
                    for (const auto& col : C10.linear_cols(C10.roots[P[pi]][m[pi]], 3, 8))
                        S8_t.push(col);
                assert(S8_t.size() == 17);
                for (int pi = 0; pi < 5; ++pi)
                    for (const auto& col : C10.linear_cols(C10.roots[P[pi]][m[pi]], 2, 8))
                        assert(S8_t.push(col));
                assert(S8_t.size() == 27); // All 10 cubic differences across the 5 pairs vanish!

                LinearSpan R10 = baseZ10;
                for (const auto& v : C10.fixed_diff[t][mt]) R10.push(v);
                for (int pi = 0; pi < 5; ++pi)
                    for (const auto& v : C10.differences(C10.roots[P[pi]][m[pi]], 1, 2)) R10.push(v);
                assert(R10.size() == 120);
                if (R10.contains(C10.target)) ++z_delta0_pinned10;

                if (check_deg11_pin) {
                    LinearSpan R11;
                    for (const auto& v : C11.zero_rows) R11.push(v);
                    for (const auto& v : C11.fixed_diff[t][mt]) R11.push(v);
                    for (int pi = 0; pi < 5; ++pi)
                        for (const auto& v : C11.differences(C11.roots[P[pi]][m[pi]], 1, 2)) R11.push(v);
                    assert(R11.size() == (t == 0 ? 285 : 287));
                    if (R11.contains(C11.target)) ++z_delta0_pinned11;
                }
            }
        }
    }
    assert(z_delta_nz_deg8 == 0 && z_delta0_unpinned == 24 && z_delta0_pinned10 == 0 && z_delta0_pinned11 == 0);

    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[Step 3] Excluded all 13-factor (1 triple + 5 pairs) configurations (" << secs << "s):\n"
              << "   lambda != 0: 2304 deg-7 candidates -> 0 at deg 8\n"
              << "   lambda == 0, delta != 0: 30000 candidates -> 0 at deg 8\n"
              << "   lambda == 0, delta == 0: 24 deg-10 unpinned tuples -> all pin rk8=(5->17->27) -> rk10=120 (0/24 hit target)"
              << (check_deg11_pin ? ", rk11=285/287 (0/24 hit target)" : "") << "\n"
              << "FOURTEEN NONZERO-VECTOR FIFTH-POWER FACTORS ARE NECESSARY FOR W_52!\n";
    return 0;
}
