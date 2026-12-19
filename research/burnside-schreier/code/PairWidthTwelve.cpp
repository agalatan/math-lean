// gemini-6135, #120
// Self-contained exact mod-5 and integral (Z) Magnus verifier establishing:
//   1. Exact minimum projective-line support phase transition (n = 6..11) and explicit integral
//      (Z) fifth-power decompositions in F(x, y) / gamma_{n+1}(F) (Z = 1):
//        - W_1^{-2} W_2 : 1 single integral fifth power through degree 8 (mod gamma_9(F));
//                         5 integral fifth powers on single vertical line `v` at degree 9.
//        - W_1, W_2     : 3 integral fifth powers on `v` through degree 7 (mod gamma_8(F));
//                         5 integral fifth powers on `v` through degree 9 (mod gamma_{10}(F));
//                         min_lines jumps from 1 (`v`) at n = 6..9 to 5 (`01234`) at n = 10..11.
//   2. Unconditional 13-factor lower bound (m >= 13) excluding ALL 12-factor products
//        W_1^a W_2^b Z = prod_{i=1}^{12} w_i^5
//      for EVERY (a, b) != (0, 0) (mod 5) and EVERY Z in gamma_5(P) (P = <p, y>, p = y^(y^x)),
//      across both nonexceptional (a + 2b != 0, degree 11) and exceptional (a + 2b == 0, E = V-2U,
//      through degree 12, including rank-1 cubic x quartic bilinear elimination of E4B on 0123v).
//
// Compile & run (keep assertions enabled; do not pass -DNDEBUG):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror code/PairWidthTwelve.cpp -o /tmp/PairWidthTwelve
//   /tmp/PairWidthTwelve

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
#include <tuple>
#include <utility>
#include <vector>

static constexpr int RECIP[5] = {0, 1, 3, 2, 4};

// ============================================================================
// Section 1. Truncated Integral (Z) and Full Mod-5 Noncommutative Magnus Rings
// ============================================================================

struct MagZ {
    int deg, N;
    explicit MagZ(int d) : deg(d), N(1 << (d + 1)) {}

    std::vector<__int128> unit(int i) const {
        std::vector<__int128> v(N, 0);
        v[i] = 1;
        return v;
    }
    std::vector<__int128> gen_x() const { auto v = unit(1); v[2] = 1; return v; }
    std::vector<__int128> gen_y() const { auto v = unit(1); v[3] = 1; return v; }

    std::vector<__int128> mul(const std::vector<__int128>& a,
                              const std::vector<__int128>& b) const {
        std::vector<__int128> r(N, 0);
        std::vector<std::pair<int, __int128>> B;
        for (int j = 1; j < N; ++j) if (b[j]) B.emplace_back(j, b[j]);
        for (int i = 1; i < N; ++i) if (a[i]) {
            __int128 ai = a[i];
            int lim = N >> (31 - __builtin_clz(i));
            for (const auto& [j, bj] : B) {
                if (j >= lim) break;
                r[(i - 1) * (1 << (31 - __builtin_clz(j))) + j] += ai * bj;
            }
        }
        return r;
    }

    std::vector<__int128> inv(const std::vector<__int128>& a) const {
        auto one = unit(1), two = one;
        two[1] = 2;
        auto r = one;
        for (int s = 1; s <= deg; s *= 2) {
            auto ar = mul(a, r);
            std::vector<__int128> d(N, 0);
            for (int i = 1; i < N; ++i) d[i] = two[i] - ar[i];
            r = mul(r, d);
        }
        return r;
    }

    std::vector<__int128> conj(const std::vector<__int128>& u,
                               const std::vector<__int128>& v) const {
        return mul(mul(inv(v), u), v);
    }

    std::vector<__int128> comm(const std::vector<__int128>& u,
                               const std::vector<__int128>& v) const {
        return mul(mul(inv(u), inv(v)), mul(u, v));
    }

    std::vector<__int128> pow_int(std::vector<__int128> a, long long e) const {
        if (e < 0) { a = inv(a); e = -e; }
        auto r = unit(1);
        while (e > 0) {
            if (e & 1) r = mul(r, a);
            e >>= 1;
            if (e) a = mul(a, a);
        }
        return r;
    }

    std::vector<__int128> pow5(const std::vector<__int128>& a) const {
        auto a2 = mul(a, a);
        return mul(mul(a2, a2), a);
    }
};

struct Mag5Full {
    int deg, N;
    explicit Mag5Full(int d) : deg(d), N(1 << (d + 1)) {}

    std::vector<uint8_t> unit(int i) const {
        std::vector<uint8_t> v(N, 0);
        v[i] = 1;
        return v;
    }

    std::vector<uint8_t> from_Z(const std::vector<__int128>& z) const {
        std::vector<uint8_t> r(N, 0);
        for (int i = 1; i < N; ++i) r[i] = static_cast<uint8_t>(((z[i] % 5) + 5) % 5);
        return r;
    }

    std::vector<uint8_t> mul(const std::vector<uint8_t>& a,
                             const std::vector<uint8_t>& b) const {
        std::vector<uint8_t> r(N, 0);
        std::vector<std::pair<int, uint8_t>> B;
        for (int j = 1; j < N; ++j) if (b[j]) B.emplace_back(j, b[j]);
        for (int i = 1; i < N; ++i) if (a[i]) {
            int ai = a[i], lim = N >> (31 - __builtin_clz(i));
            for (const auto& [j, bj] : B) {
                if (j >= lim) break;
                int h = (i - 1) * (1 << (31 - __builtin_clz(j))) + j;
                r[h] = static_cast<uint8_t>((r[h] + ai * bj) % 5);
            }
        }
        return r;
    }

    std::vector<uint8_t> inv(const std::vector<uint8_t>& a) const {
        auto one = unit(1), two = one;
        two[1] = 2;
        auto r = one;
        for (int s = 1; s <= deg; s *= 2) {
            auto ar = mul(a, r);
            std::vector<uint8_t> d(N, 0);
            for (int i = 1; i < N; ++i) d[i] = static_cast<uint8_t>((two[i] + 5 - ar[i]) % 5);
            r = mul(r, d);
        }
        return r;
    }

    std::vector<uint8_t> pow_int(std::vector<uint8_t> a, int e) const {
        if (e < 0) { a = inv(a); e = -e; }
        auto r = unit(1);
        while (e > 0) {
            if (e & 1) r = mul(r, a);
            e >>= 1;
            if (e) a = mul(a, a);
        }
        return r;
    }

    std::vector<uint8_t> pow5(const std::vector<uint8_t>& a) const {
        auto a2 = mul(a, a);
        return mul(mul(a2, a2), a);
    }

    std::vector<uint8_t> log1(const std::vector<uint8_t>& u) const {
        auto u1 = u;
        u1[1] = 0;
        auto u2 = mul(u1, u1);
        std::vector<uint8_t> r(N, 0);
        for (int i = 2; i < N; ++i) r[i] = static_cast<uint8_t>((u1[i] + 2 * u2[i]) % 5);
        return r;
    }
};

static bool is_lyndon(const std::string& s) {
    int n = static_cast<int>(s.size());
    for (int i = 1; i < n; ++i) if (s.substr(i) <= s) return false;
    return true;
}

static bool solve_f5_linear(const std::vector<std::vector<uint8_t>>& cols,
                            const std::vector<uint8_t>& rhs,
                            std::vector<int>& sol) {
    int nv = static_cast<int>(cols.size());
    int ne = static_cast<int>(rhs.size());
    std::vector<std::vector<uint8_t>> mat;
    for (int i = 0; i < ne; ++i) {
        bool nz = (rhs[i] != 0);
        for (int j = 0; j < nv && !nz; ++j) if (cols[j][i]) nz = true;
        if (!nz) continue;
        std::vector<uint8_t> row(nv + 1);
        for (int j = 0; j < nv; ++j) row[j] = cols[j][i];
        row[nv] = rhs[i];
        mat.push_back(std::move(row));
    }
    int rt = 0;
    std::vector<int> pcol;
    for (int c = 0; c < nv && rt < static_cast<int>(mat.size()); ++c) {
        int pr = -1;
        for (int r = rt; r < static_cast<int>(mat.size()); ++r) {
            if (mat[r][c]) { pr = r; break; }
        }
        if (pr < 0) continue;
        std::swap(mat[rt], mat[pr]);
        int ip = RECIP[mat[rt][c]];
        for (int j = c; j <= nv; ++j) mat[rt][j] = static_cast<uint8_t>((mat[rt][j] * ip) % 5);
        for (int r = 0; r < static_cast<int>(mat.size()); ++r) {
            if (r != rt && mat[r][c]) {
                int f = 5 - mat[r][c];
                for (int j = c; j <= nv; ++j) {
                    mat[r][j] = static_cast<uint8_t>((mat[r][j] + f * mat[rt][j]) % 5);
                }
            }
        }
        pcol.push_back(c);
        ++rt;
    }
    for (int r = rt; r < static_cast<int>(mat.size()); ++r) if (mat[r][nv]) return false;
    sol.assign(nv, 0);
    for (int r = 0; r < rt; ++r) {
        int v = mat[r][nv];
        sol[pcol[r]] = (v <= 2) ? v : (v - 5);
    }
    return true;
}

static void verify_phase_transition_and_integral_widths() {
    std::cout << "=== Part 1: Projective-Line Phase Transition & Integral Fifth Powers ===\n";
    const int MAXD = 11;
    MagZ MZ_all(MAXD);
    auto xZ = MZ_all.gen_x(), yZ = MZ_all.gen_y();
    auto rZ = MZ_all.conj(yZ, xZ), pZ = MZ_all.conj(yZ, rZ);
    auto W1Z = MZ_all.comm(MZ_all.comm(MZ_all.comm(pZ, MZ_all.inv(yZ)), yZ), pZ);
    auto W2Z = MZ_all.comm(MZ_all.mul(MZ_all.mul(pZ, yZ), pZ),
                           MZ_all.mul(MZ_all.mul(MZ_all.inv(yZ), pZ), MZ_all.inv(yZ)));
    auto ExcZ = MZ_all.mul(MZ_all.pow_int(W1Z, -2), W2Z);
    auto DZ = MZ_all.comm(xZ, yZ);

    // Direct check before any projection that W1 and W2 vanish mod 5 in positive degrees < 6
    for (int i = 2; i < 64; ++i) {
        assert(W1Z[i] % 5 == 0 && W2Z[i] % 5 == 0);
    }

    auto eval_lyn_Z = [&](auto& self, const std::string& w) -> std::vector<__int128> {
        if (w.size() == 1) return (w[0] == '0') ? xZ : yZ;
        for (size_t i = 1; i < w.size(); ++i) {
            if (is_lyndon(w.substr(i))) {
                return MZ_all.comm(self(self, w.substr(0, i)), self(self, w.substr(i)));
            }
        }
        assert(false);
        return {};
    };

    std::array<std::vector<std::pair<std::string, std::vector<__int128>>>, 12> lynZ;
    for (int d = 2; d <= MAXD; ++d) {
        for (int m = 0; m < (1 << d); ++m) {
            std::string b(d, '0');
            for (int k = 0; k < d; ++k) if ((m >> (d - 1 - k)) & 1) b[k] = '1';
            if (is_lyndon(b)) lynZ[d].emplace_back(b, eval_lyn_Z(eval_lyn_Z, b));
        }
    }

    std::array<std::vector<std::vector<__int128>>, 8> dirsZ;
    for (int d = 2; d <= 7; ++d) {
        for (const auto& [_, v] : lynZ[d]) dirsZ[d].push_back(v);
    }
    dirsZ[5].push_back(MZ_all.pow5(xZ));
    dirsZ[5].push_back(MZ_all.pow5(yZ));

    std::array<std::vector<__int128>, 6> gZ;
    for (int k = 0; k < 5; ++k) gZ[k] = MZ_all.mul(xZ, MZ_all.pow_int(yZ, k));
    gZ[5] = yZ;

    auto truncZ = [](const std::vector<__int128>& v, int deg) {
        return std::vector<__int128>(v.begin(), v.begin() + (1 << (deg + 1)));
    };

    // 1A) Exact minimum projective-line support (Z = 1) at degrees n = 6..11
    const std::array<std::array<int, 3>, 6> expected_min_lines = {{
        {1, 1, 0}, // n = 6
        {1, 1, 0}, // n = 7
        {1, 1, 0}, // n = 8
        {1, 1, 1}, // n = 9
        {5, 5, 4}, // n = 10
        {5, 5, 5}, // n = 11
    }};

    for (int n = 6; n <= 11; ++n) {
        Mag5Full M5(n);
        auto L_W1 = M5.log1(M5.from_Z(truncZ(W1Z, n)));
        auto L_W2 = M5.log1(M5.from_Z(truncZ(W2Z, n)));
        auto L_E  = M5.log1(M5.from_Z(truncZ(ExcZ, n)));

        std::vector<std::pair<std::vector<uint8_t>, int>> let_list;
        for (int d = 2; d <= n - 4; ++d) {
            for (const auto& dz : dirsZ[d]) let_list.emplace_back(M5.from_Z(truncZ(dz, n)), d);
        }
        std::array<std::vector<std::vector<uint8_t>>, 7> line_cols;
        for (int k = 0; k < 6; ++k) {
            auto gk = M5.from_Z(truncZ(gZ[k], n));
            auto visit = [&](auto& self, const std::vector<uint8_t>& w, int j, int room) -> void {
                line_cols[k].push_back(M5.log1(M5.pow5(w)));
                for (int i = std::max(0, j); i < static_cast<int>(let_list.size()); ++i) {
                    int d = let_list[i].second;
                    if (d > 1 && d - 1 <= room) {
                        self(self, M5.mul(w, let_list[i].first), i, room - (d - 1));
                    }
                }
            };
            visit(visit, gk, -1, n - 5);
        }
        if (n >= 10) {
            auto d0 = M5.from_Z(truncZ(DZ, n));
            auto visit_z = [&](auto& self, const std::vector<uint8_t>& w, int j, int rm) -> void {
                line_cols[6].push_back(M5.log1(M5.pow5(w)));
                for (int i = std::max(1, j); i < static_cast<int>(let_list.size()); ++i) {
                    int d = let_list[i].second;
                    if (d > 2 && d - 2 <= rm) {
                        self(self, M5.mul(w, let_list[i].first), i, rm - (d - 2));
                    }
                }
            };
            visit_z(visit_z, d0, 0, n - 10);
        }

        auto reduce_to_basis = [&](const std::vector<std::vector<uint8_t>>& cols) {
            std::vector<std::vector<uint8_t>> rows(M5.N), out;
            for (auto v : cols) {
                for (int i = 2; i < M5.N; ++i) {
                    if (!v[i]) continue;
                    if (rows[i].empty()) {
                        int c = RECIP[v[i]];
                        for (int j = i; j < M5.N; ++j) {
                            v[j] = static_cast<uint8_t>((v[j] * c) % 5);
                        }
                        rows[i] = std::move(v);
                        break;
                    }
                    int c = 5 - v[i];
                    for (int j = i; j < M5.N; ++j) {
                        if (rows[i][j]) {
                            v[j] = static_cast<uint8_t>((v[j] + c * rows[i][j]) % 5);
                        }
                    }
                }
            }
            for (auto& r : rows) if (!r.empty()) out.push_back(std::move(r));
            return out;
        };
        for (int k = 0; k < 7; ++k) {
            if (!line_cols[k].empty()) line_cols[k] = reduce_to_basis(line_cols[k]);
        }

        auto min_lines_for = [&](const std::vector<uint8_t>& targ, bool with_z) {
            for (int sz = 0; sz <= 6; ++sz) {
                std::vector<int> mask(6, 0);
                std::fill(mask.end() - sz, mask.end(), 1);
                do {
                    std::vector<std::vector<uint8_t>> rows(M5.N);
                    auto ins = [&](std::vector<uint8_t> v) {
                        for (int i = 2; i < M5.N; ++i) {
                            if (!v[i]) continue;
                            if (rows[i].empty()) {
                                int c = RECIP[v[i]];
                                for (int j = i; j < M5.N; ++j) {
                                    v[j] = static_cast<uint8_t>((v[j] * c) % 5);
                                }
                                rows[i] = std::move(v);
                                return true;
                            }
                            int c = 5 - v[i];
                            for (int j = i; j < M5.N; ++j) {
                                if (rows[i][j]) {
                                    v[j] = static_cast<uint8_t>((v[j] + c * rows[i][j]) % 5);
                                }
                            }
                        }
                        return false;
                    };
                    if (with_z) for (const auto& vc : line_cols[6]) ins(vc);
                    for (int k = 0; k < 6; ++k) {
                        if (mask[k]) for (const auto& vc : line_cols[k]) ins(vc);
                    }
                    if (!ins(targ)) return sz;
                } while (std::next_permutation(mask.begin(), mask.end()));
            }
            return 7;
        };

        int mw1_noz = min_lines_for(L_W1, false), mw1_z = min_lines_for(L_W1, true);
        int mw2_noz = min_lines_for(L_W2, false), mw2_z = min_lines_for(L_W2, true);
        int me_noz  = min_lines_for(L_E,  false), me_z  = min_lines_for(L_E,  true);
        assert(mw1_noz == expected_min_lines[n - 6][0] && mw1_z == mw1_noz);
        assert(mw2_noz == expected_min_lines[n - 6][1] && mw2_z == mw2_noz);
        assert(me_noz  == expected_min_lines[n - 6][2] && me_z  == me_noz);
        std::cout << "  [min_lines n=" << n << "] W1=" << mw1_noz
                  << " W2=" << mw2_noz << " W1^{-2}W2=" << me_noz << "\n";
    }

    // 1B) Exact constructive integral (Z) fifth-power decompositions across all 2^{n+1}-1 monomials
    auto lift_Z = [&](int deg, const std::vector<std::vector<__int128>>& rtsZ,
                      const std::vector<__int128>& targ_full, int& out_width) -> bool {
        MagZ MZ(deg);
        auto T = truncZ(targ_full, deg);
        auto P = MZ.unit(1);
        for (const auto& rw : rtsZ) P = MZ.mul(P, MZ.pow5(truncZ(rw, deg)));
        auto R = MZ.mul(MZ.inv(P), T);
        if (R[2] != 0 || R[3] != 0) return false;
        assert(R[5] % 5 == 0);
        auto rs = MZ.unit(1), cur5 = rs;
        bool has_col = false;
        for (int d = 2; d <= deg; ++d) {
            for (const auto& [bstr, cZ_full] : lynZ[d]) {
                int idx = 1;
                for (char ch : bstr) idx = (idx << 1) | (ch - '0');
                __int128 diff = R[idx] - cur5[idx];
                if (diff == 0) continue;
                if (diff % 5 != 0) return false;
                long long e = static_cast<long long>(diff / 5);
                has_col = true;
                rs = MZ.mul(rs, MZ.pow_int(truncZ(cZ_full, deg), e));
                cur5 = MZ.pow5(rs);
            }
        }
        if (cur5 != R) return false;
        auto chk = has_col ? MZ.mul(P, MZ.pow5(rs)) : P;
        assert(chk == T);
        out_width = static_cast<int>(rtsZ.size()) + (has_col ? 1 : 0);
        return true;
    };

    auto solve_v_integral = [&](const std::vector<__int128>& targ_full, int deg,
                                const std::vector<std::pair<std::vector<__int128>, int>>& seed) {
        MagZ MZ(deg);
        Mag5Full M5(deg);
        auto T5 = M5.from_Z(truncZ(targ_full, deg));
        int m0 = static_cast<int>(seed.size());
        std::vector<std::vector<__int128>> baseZ(m0);
        std::vector<std::vector<uint8_t>> base5(m0);
        std::vector<int> sgn(m0);
        for (int i = 0; i < m0; ++i) {
            baseZ[i] = truncZ(seed[i].first, deg);
            base5[i] = M5.from_Z(baseZ[i]);
            sgn[i] = seed[i].second;
        }
        std::array<std::vector<std::vector<uint8_t>>, 6> dirs5;
        for (int d = 3; d <= deg - 4; ++d) {
            for (const auto& dz : dirsZ[d]) dirs5[d].push_back(M5.from_Z(truncZ(dz, deg)));
        }
        auto eval_P5 = [&](const std::vector<std::vector<uint8_t>>& b5) {
            auto P = M5.unit(1);
            for (int i = 0; i < m0; ++i) P = M5.mul(P, M5.pow5(M5.pow_int(b5[i], sgn[i])));
            return P;
        };
        auto P0 = eval_P5(base5);
        for (int idx = 2; idx < 128 && idx < M5.N; ++idx) assert(P0[idx] == T5[idx]);

        for (int ds = 7; ds <= deg; ++ds) {
            int hi = 1 << (ds + 1);
            for (int iter = 0; iter < 8; ++iter) {
                auto P_cur = eval_P5(base5);
                auto err = M5.mul(M5.inv(P_cur), T5);
                std::vector<uint8_t> rhs(hi - 128);
                bool any = false;
                for (int idx = 128; idx < hi; ++idx) {
                    rhs[idx - 128] = err[idx];
                    if (err[idx]) any = true;
                }
                if (!any) break;
                auto invP = M5.inv(P_cur);
                std::vector<std::vector<uint8_t>> fac(m0);
                std::vector<std::vector<uint8_t>> pref(m0 + 1, M5.unit(1));
                std::vector<std::vector<uint8_t>> suff(m0 + 1, M5.unit(1));
                for (int i = 0; i < m0; ++i) {
                    fac[i] = M5.pow5(M5.pow_int(base5[i], sgn[i]));
                    pref[i + 1] = M5.mul(pref[i], fac[i]);
                }
                for (int i = m0 - 1; i >= 0; --i) suff[i] = M5.mul(fac[i], suff[i + 1]);
                std::vector<std::vector<uint8_t>> cols;
                std::vector<std::tuple<int, int, int>> vmap;
                for (int dw = 3; dw <= ds - 4; ++dw) {
                    for (int ri = 0; ri < m0; ++ri) {
                        for (int bi = 0; bi < static_cast<int>(dirs5[dw].size()); ++bi) {
                            auto b_new = M5.mul(base5[ri], dirs5[dw][bi]);
                            auto f_new = M5.pow5(M5.pow_int(b_new, sgn[ri]));
                            auto P_new = M5.mul(M5.mul(pref[ri], f_new), suff[ri + 1]);
                            auto dlt = M5.mul(invP, P_new);
                            std::vector<uint8_t> col(hi - 128);
                            for (int idx = 128; idx < hi; ++idx) col[idx - 128] = dlt[idx];
                            cols.push_back(std::move(col));
                            vmap.emplace_back(ri, dw, bi);
                        }
                    }
                }
                std::vector<int> sol;
                bool ok = solve_f5_linear(cols, rhs, sol);
                assert(ok);
                for (size_t vi = 0; vi < sol.size(); ++vi) {
                    if (!sol[vi]) continue;
                    auto [ri, dw, bi] = vmap[vi];
                    base5[ri] = M5.mul(base5[ri], M5.pow_int(dirs5[dw][bi], sol[vi]));
                    baseZ[ri] = MZ.mul(baseZ[ri], MZ.pow_int(truncZ(dirsZ[dw][bi], deg), sol[vi]));
                }
            }
            auto P_chk = eval_P5(base5);
            for (int idx = 2; idx < hi; ++idx) assert(P_chk[idx] == T5[idx]);
        }
        std::vector<std::vector<__int128>> rtsZ(m0);
        for (int i = 0; i < m0; ++i) rtsZ[i] = MZ.pow_int(baseZ[i], sgn[i]);
        int zw = -1;
        bool okZ = lift_Z(deg, rtsZ, targ_full, zw);
        assert(okZ);
        return std::make_pair(m0, zw);
    };

    // W1^{-2} W2 is a SINGLE integral fifth power through degree 8 (mod gamma_9(F))!
    for (int n : {6, 7, 8}) {
        int zw = -1;
        bool ok = lift_Z(n, {}, ExcZ, zw);
        assert(ok && zw == 1);
    }
    std::cout << "  [integral Z=1] W1^{-2}W2 mod gamma_9(F) (deg 6..8): m_F5=0, m_Z=1\n";

    // Explicit degree-7 vertical-line v roots:
    //   W1: ((y D [D, y]^3)^2, (y D^4)^{-2})
    //   W2: ((y D^2 [D, y])^2, (y D^3)^{-2})
    // Verify both exact mod-5 agreement across all degree <= 7 monomials AND m_Z = 3 Z-lift!
    {
        Mag5Full M5_7(7);
        auto w1_r1 = MZ_all.pow_int(
            MZ_all.mul(MZ_all.mul(yZ, DZ), MZ_all.pow_int(dirsZ[3][1], 3)), 2);
        auto w1_r2 = MZ_all.pow_int(MZ_all.mul(yZ, MZ_all.pow_int(DZ, 4)), -2);
        auto w2_r1 = MZ_all.pow_int(
            MZ_all.mul(MZ_all.mul(yZ, MZ_all.pow_int(DZ, 2)), dirsZ[3][1]), 2);
        auto w2_r2 = MZ_all.pow_int(MZ_all.mul(yZ, MZ_all.pow_int(DZ, 3)), -2);

        auto p1_5 = M5_7.mul(M5_7.pow5(M5_7.from_Z(truncZ(w1_r1, 7))),
                             M5_7.pow5(M5_7.from_Z(truncZ(w1_r2, 7))));
        auto p2_5 = M5_7.mul(M5_7.pow5(M5_7.from_Z(truncZ(w2_r1, 7))),
                             M5_7.pow5(M5_7.from_Z(truncZ(w2_r2, 7))));
        assert(p1_5 == M5_7.from_Z(truncZ(W1Z, 7)));
        assert(p2_5 == M5_7.from_Z(truncZ(W2Z, 7)));

        int w1_z7 = -1, w2_z7 = -1;
        assert(lift_Z(7, {w1_r1, w1_r2}, W1Z, w1_z7) && w1_z7 == 3);
        assert(lift_Z(7, {w2_r1, w2_r2}, W2Z, w2_z7) && w2_z7 == 3);
    }
    std::cout << "  [integral Z=1] W1, W2 mod gamma_8(F) (deg 7, line v): m_F5=2, m_Z=3\n";

    auto [w1_f9, w1_z9] = solve_v_integral(W1Z, 9, {
        {MZ_all.mul(yZ, DZ), 1},
        {MZ_all.mul(yZ, MZ_all.pow_int(DZ, 2)), -2},
        {MZ_all.mul(yZ, MZ_all.pow_int(DZ, 3)), 2},
        {MZ_all.mul(yZ, MZ_all.pow_int(DZ, 4)), -1},
    });
    assert(w1_f9 == 4 && w1_z9 == 5);
    auto [w2_f9, w2_z9] = solve_v_integral(W2Z, 9, {
        {MZ_all.mul(yZ, DZ), 2},
        {MZ_all.mul(yZ, MZ_all.pow_int(DZ, 2)), 1},
        {MZ_all.mul(yZ, MZ_all.pow_int(DZ, 3)), -1},
        {MZ_all.mul(yZ, MZ_all.pow_int(DZ, 4)), -2},
    });
    assert(w2_f9 == 4 && w2_z9 == 5);
    auto [ex_f9, ex_z9] = solve_v_integral(ExcZ, 9, {
        {MZ_all.mul(MZ_all.mul(yZ, DZ), MZ_all.pow_int(dirsZ[3][0], 2)), 1},
        {MZ_all.mul(yZ, DZ), -1},
        {MZ_all.mul(MZ_all.mul(yZ, MZ_all.pow_int(DZ, 2)), dirsZ[3][1]), 1},
        {MZ_all.mul(yZ, MZ_all.pow_int(DZ, 2)), -1},
    });
    assert(ex_f9 == 4 && ex_z9 == 5);
    std::cout << "  [integral Z=1] W1, W2, W1^{-2}W2 mod gamma_10(F) (deg 9, line v): "
              << "m_F5=4, m_Z=5\n";
}

// ============================================================================
// Section 2. Projected Mod-5 Engine for the Unconditional 13-Factor Bound
// ============================================================================

struct MagnusMod5 {
    int degree, N, M;
    std::vector<int> indices;

    explicit MagnusMod5(int deg) : degree(deg), N(1 << (deg + 1)) {
        for (int i = 32; i < N; ++i) {
            int len = 31 - __builtin_clz(i);
            std::string w(len, '0');
            for (int b = 0; b < len; ++b) if ((i >> (len - 1 - b)) & 1) w[b] = '1';
            bool ok = true;
            for (int j = 1; j < len; ++j) {
                if (w.substr(j) + w.substr(0, j) < w) { ok = false; break; }
            }
            if (ok) indices.push_back(i);
        }
        M = static_cast<int>(indices.size());
    }

    std::vector<uint8_t> unit(int i) const {
        std::vector<uint8_t> v(N, 0);
        v[i] = 1;
        return v;
    }

    std::vector<uint8_t> add(const std::vector<uint8_t>& a,
                             const std::vector<uint8_t>& b,
                             int k = 1) const {
        k = ((k % 5) + 5) % 5;
        auto r = a;
        if (!k) return r;
        for (int i = 1; i < N; ++i) {
            if (b[i]) r[i] = static_cast<uint8_t>((r[i] + k * b[i]) % 5);
        }
        return r;
    }

    std::vector<uint8_t> mul(const std::vector<uint8_t>& a,
                             const std::vector<uint8_t>& b) const {
        std::vector<uint8_t> r(N, 0);
        std::vector<std::pair<int, uint8_t>> B;
        for (int j = 1; j < N; ++j) if (b[j]) B.emplace_back(j, b[j]);
        for (int i = 1; i < N; ++i) if (a[i]) {
            int ai = a[i], limit = N >> (31 - __builtin_clz(i));
            for (const auto& [j, bj] : B) {
                if (j >= limit) break;
                int h = (i - 1) * (1 << (31 - __builtin_clz(j))) + j;
                r[h] = static_cast<uint8_t>((r[h] + ai * bj) % 5);
            }
        }
        return r;
    }

    std::vector<uint8_t> inv(const std::vector<uint8_t>& a) const {
        auto one = unit(1), two = add(one, one), r = one;
        for (int i = 1; i <= degree; i *= 2) r = mul(r, add(two, mul(a, r), -1));
        return r;
    }

    std::vector<uint8_t> cm(const std::vector<uint8_t>& a, const std::vector<uint8_t>& b) const {
        return mul(mul(inv(a), inv(b)), mul(a, b));
    }

    std::vector<uint8_t> log1(const std::vector<uint8_t>& u) const {
        return add(u, mul(u, u), -3);
    }

    std::vector<uint8_t> log5(const std::vector<uint8_t>& w) const {
        auto z = add(w, unit(1), -1), z2 = mul(z, z);
        return log1(mul(mul(z2, z2), z));
    }

    std::vector<uint8_t> project(const std::vector<uint8_t>& v) const {
        std::vector<uint8_t> a(M, 0);
        for (int i = 0; i < M; ++i) a[i] = v[indices[i]];
        return a;
    }

    int cut_len(int d) const {
        int lim = 1 << (d + 1), idx = 0;
        while (idx < M && indices[idx] < lim) ++idx;
        return idx;
    }
};

static std::vector<uint8_t> p_add(const std::vector<uint8_t>& a,
                                  const std::vector<uint8_t>& b,
                                  int k = 1) {
    k = ((k % 5) + 5) % 5;
    auto r = a;
    if (!k) return r;
    for (size_t i = 0; i < r.size(); ++i) {
        if (b[i]) r[i] = static_cast<uint8_t>((r[i] + k * b[i]) % 5);
    }
    return r;
}

static bool p_nz(const std::vector<uint8_t>& a) {
    for (uint8_t x : a) if (x) return true;
    return false;
}

struct Span {
    int M;
    std::vector<std::vector<uint8_t>> rows;
    int rk = 0;

    explicit Span(int m) : M(m), rows(m) {}

    bool insert(std::vector<uint8_t> w) {
        int lim = std::min(M, static_cast<int>(w.size()));
        for (int i = 0; i < lim; ++i) {
            uint8_t wi = w[i];
            if (!wi) continue;
            if (rows[i].empty()) {
                uint8_t c = static_cast<uint8_t>(RECIP[wi]);
                for (int j = i; j < lim; ++j) w[j] = static_cast<uint8_t>((w[j] * c) % 5);
                rows[i] = std::move(w);
                ++rk;
                return true;
            }
            uint8_t c = static_cast<uint8_t>(5 - wi);
            const uint8_t* rptr = rows[i].data();
            for (int j = i; j < lim; ++j) {
                if (rptr[j]) w[j] = static_cast<uint8_t>((w[j] + c * rptr[j]) % 5);
            }
        }
        return false;
    }

    void include(const std::vector<std::vector<uint8_t>>& vs) {
        for (const auto& v : vs) insert(v);
    }

    std::vector<uint8_t> reduce(std::vector<uint8_t> w) const {
        int lim = std::min(M, static_cast<int>(w.size()));
        for (int i = 0; i < lim; ++i) {
            if (w[i] && !rows[i].empty()) {
                uint8_t c = static_cast<uint8_t>(5 - w[i]);
                const uint8_t* rptr = rows[i].data();
                for (int j = i; j < lim; ++j) {
                    if (rptr[j]) w[j] = static_cast<uint8_t>((w[j] + c * rptr[j]) % 5);
                }
            }
        }
        return w;
    }

    bool contains(const std::vector<uint8_t>& v) const { return !p_nz(reduce(v)); }
};

struct ProjSetup {
    MagnusMod5 E;
    std::vector<uint8_t> one, x, y, D, W1, W2, u, v, exc;
    std::vector<std::vector<uint8_t>> xp, yp, extra;
    std::vector<std::pair<std::vector<uint8_t>, int>> letters;
    std::array<std::vector<uint8_t>, 6> g_line;

    explicit ProjSetup(int deg) : E(deg) {
        one = E.unit(1);
        x = E.add(one, E.unit(2));
        y = E.add(one, E.unit(3));
        xp = {one, x};
        yp = {one, y};
        for (int i = 2; i <= 5; ++i) {
            xp.push_back(E.mul(xp.back(), x));
            yp.push_back(E.mul(yp.back(), y));
        }
        D = E.cm(x, y);
        std::vector<std::vector<uint8_t>> layer = {D};
        for (int d = 2; d <= deg - 4; ++d) {
            for (const auto& z : layer) letters.emplace_back(z, d);
            if (d < deg - 4) {
                std::vector<std::vector<uint8_t>> nxt;
                for (const auto& lv : layer) {
                    nxt.push_back(E.cm(lv, x));
                    nxt.push_back(E.cm(lv, y));
                }
                layer = std::move(nxt);
            }
        }
        letters.emplace_back(xp[5], 5);
        letters.emplace_back(yp[5], 5);
        assert(letters[0].second == 2 && letters[2].second == 3 && letters[3].second == 4
               && letters[6].second == 4 && letters[7].second == 5);

        auto q = y, r = E.mul(E.mul(E.inv(x), y), x), p = E.mul(E.mul(E.inv(r), q), r);
        W1 = E.cm(E.cm(E.cm(p, E.inv(q)), q), p);
        W2 = E.cm(E.mul(E.mul(p, q), p), E.mul(E.mul(E.inv(q), p), E.inv(q)));
        u = E.project(E.log1(E.add(W1, one, -1)));
        v = E.project(E.log1(E.add(W2, one, -1)));
        exc = p_add(v, u, -2);

        auto c_gen = E.mul(E.inv(q), p);
        auto tail = [&](auto& self, const std::vector<uint8_t>& w, int j, int k) -> void {
            if (j >= 5) extra.push_back(E.project(E.add(w, one, -1)));
            if (k + 1 <= deg) self(self, E.cm(w, q), j + 1, k + 1);
            if (k + 3 <= deg) self(self, E.cm(w, c_gen), j + 1, k + 3);
        };
        tail(tail, E.cm(c_gen, q), 2, 4);

        for (int k = 0; k < 5; ++k) g_line[k] = E.mul(x, yp[k]);
        g_line[5] = y;
    }

    std::vector<uint8_t> at_g(int k, int a) const {
        auto w = g_line[k];
        for (int i = 0; i < a; ++i) w = E.mul(w, D);
        return w;
    }

    std::vector<std::vector<uint8_t>> make_cols(const std::vector<uint8_t>& g0,
                                                int m = 1,
                                                int start = 0,
                                                int match = -1) const {
        std::vector<std::vector<uint8_t>> vs;
        auto visit = [&](auto& self, const std::vector<uint8_t>& w, int j, int room,
                         const std::vector<uint8_t>* base_ptr) -> void {
            auto vp = E.project(E.log5(w));
            const std::vector<uint8_t>* next_base = base_ptr;
            std::vector<uint8_t> local_base;
            if (match >= 0 && j <= match) {
                local_base = std::move(vp);
                next_base = &local_base;
            } else {
                vs.push_back(next_base ? p_add(vp, *next_base, -1) : std::move(vp));
            }
            for (int i = std::max(start, j); i < static_cast<int>(letters.size()); ++i) {
                const auto& [c, d] = letters[i];
                if (d > m && d - m <= room) {
                    self(self, E.mul(w, c), i, room - (d - m), next_base);
                }
            }
        };
        visit(visit, g0, -1, E.degree - 5 * m, nullptr);
        return vs;
    }

    std::vector<std::vector<uint8_t>> to_basis(
        const std::vector<std::vector<uint8_t>>& vs) const {
        Span s(E.M);
        s.include(vs);
        std::vector<std::vector<uint8_t>> out;
        for (auto& rw : s.rows) if (!rw.empty()) out.push_back(std::move(rw));
        return out;
    }
};

static void verify_nonexceptional_twelve(const ProjSetup& S11) {
    std::cout << "\n=== Part 2: Complete Nonexceptional 12-Factor Exclusion (Deg 11) ===\n";
    const auto& E = S11.E;
    Span H_span(E.M);
    H_span.include(S11.extra);

    std::array<std::vector<std::vector<uint8_t>>, 6> full_line, all_diff_line;
    std::array<std::array<std::vector<uint8_t>, 5>, 6> col_ka;
    std::array<std::array<std::vector<std::vector<uint8_t>>, 5>, 6> m0_b;
    for (int k = 0; k < 6; ++k) {
        full_line[k] = S11.to_basis(S11.make_cols(S11.g_line[k]));
        all_diff_line[k] = S11.to_basis(S11.make_cols(S11.g_line[k], 1, 0, 0));
        for (int a = 0; a < 5; ++a) {
            auto ga = S11.at_g(k, a);
            col_ka[k][a] = E.project(E.log5(ga));
            m0_b[k][a] = S11.to_basis(S11.make_cols(ga, 1, 1, 0));
        }
    }
    auto z_cols = S11.make_cols(S11.D, 2);
    assert(E.M == 434 && S11.extra.size() == 20 && z_cols.size() == 3);

    // S30 4-line + z support rank checks
    auto check_s30 = [&](const std::vector<int>& lines, bool with_z, int exp_rk, bool has_exc) {
        Span s = H_span;
        for (int k : lines) s.include(full_line[k]);
        if (with_z) s.include(z_cols);
        assert(s.rk == exp_rk);
        assert(s.contains(S11.exc) == has_exc);
        assert(!s.contains(S11.u));
    };
    check_s30({0, 1, 2, 5}, true,  364, false);
    check_s30({0, 1, 3, 5}, true,  364, false);
    check_s30({0, 1, 2, 3}, true,  370, false);
    check_s30({0, 1, 2, 3, 5}, false, 380, true); // 0123v without z misses U -> n_z >= 1 mandatory!

    // N0) 6 pairs across all 6 lines (0, 1, 2, 3, 4, v)
    {
        Span s_rel = H_span;
        for (int k = 0; k < 6; ++k) s_rel.include(all_diff_line[k]);
        assert(s_rel.contains(S11.exc));
        int total_n0 = 0;
        for (int lam = 0; lam < 5; ++lam) {
            std::array<int, 6> mu = {
                (1 + lam) % 5, (1 + lam) % 5, (1 + lam) % 5, (1 + lam) % 5, (1 + lam) % 5, lam
            };
            struct Opt { int i, j, m; std::vector<uint8_t> d; };
            std::array<std::vector<Opt>, 6> opts;
            for (int k = 0; k < 6; ++k) {
                if (mu[k] == 0) {
                    opts[k].push_back({-1, -1, 0, std::vector<uint8_t>(E.M, 0)});
                } else {
                    std::array<std::vector<uint8_t>, 5> rb;
                    for (int a = 0; a < 5; ++a) rb[a] = s_rel.reduce(col_ka[k][a]);
                    for (int i = 0; i < 5; ++i) {
                        for (int j = 0; j < i; ++j) {
                            int m = (mu[k] * RECIP[(i - j + 5) % 5]) % 5;
                            auto df = p_add(rb[i], rb[j], -1);
                            auto sc = p_add(std::vector<uint8_t>(E.M, 0), df, m);
                            opts[k].push_back({i, j, m, std::move(sc)});
                        }
                    }
                }
            }
            std::vector<std::array<Opt, 6>> hits;
            std::array<Opt, 6> cur;
            auto dfs = [&](auto& self, int k, const std::vector<uint8_t>& rem) -> void {
                if (k == 6) { if (!p_nz(rem)) hits.push_back(cur); return; }
                for (const auto& o : opts[k]) {
                    cur[k] = o;
                    self(self, k + 1, p_add(rem, o.d, -1));
                }
            };
            dfs(dfs, 0, s_rel.reduce(S11.u));
            for (const auto& cfg : hits) {
                auto test_m = [&](auto& self2, int k, Span sp, std::vector<uint8_t> wr) -> void {
                    if (k == 6) {
                        for (int t = 0; t < 5; ++t) {
                            if (sp.contains(p_add(wr, S11.exc, t))) ++total_n0;
                        }
                        return;
                    }
                    if (cfg[k].i >= 0) {
                        sp.include(m0_b[k][cfg[k].i]);
                        sp.include(m0_b[k][cfg[k].j]);
                        auto term = p_add(col_ka[k][cfg[k].i], col_ka[k][cfg[k].j], -1);
                        self2(self2, k + 1, std::move(sp), p_add(wr, term, -cfg[k].m));
                    } else {
                        for (int a = 0; a < 5; ++a) {
                            Span sp2 = sp;
                            sp2.include(m0_b[k][a]);
                            self2(self2, k + 1, std::move(sp2), wr);
                        }
                    }
                };
                test_m(test_m, 0, H_span, S11.u);
            }
        }
        assert(total_n0 == 0);
        std::cout << "  [N0: 6 pairs on 01234v, all lam=0..4] survivors=0\n";
    }

    // S32 prerequisite on 01234: 4 pairs on 0123 + unrestricted line 4 + unrestricted z -> 0!
    {
        Span free4z = H_span;
        free4z.include(full_line[4]);
        free4z.include(z_cols);
        Span s_rel = free4z;
        for (int k = 0; k < 4; ++k) s_rel.include(all_diff_line[k]);
        assert(s_rel.rk == 368 && s_rel.contains(S11.exc));
        struct Opt { int i, j, m; std::vector<uint8_t> d; };
        std::array<std::vector<Opt>, 4> opts;
        for (int k = 0; k < 4; ++k) {
            std::array<std::vector<uint8_t>, 5> rb;
            for (int a = 0; a < 5; ++a) rb[a] = s_rel.reduce(col_ka[k][a]);
            for (int i = 0; i < 5; ++i) {
                for (int j = 0; j < i; ++j) {
                    int m = RECIP[(i - j + 5) % 5];
                    opts[k].push_back({i, j, m, p_add(rb[i], rb[j], -1)});
                }
            }
        }
        std::vector<std::array<Opt, 4>> hits;
        std::array<Opt, 4> cur;
        auto dfs = [&](auto& self, int k, const std::vector<uint8_t>& rem) -> void {
            if (k == 4) { if (!p_nz(rem)) hits.push_back(cur); return; }
            for (const auto& o : opts[k]) { cur[k] = o; self(self, k + 1, p_add(rem, o.d, -o.m)); }
        };
        dfs(dfs, 0, s_rel.reduce(S11.u));
        assert(hits.size() == 10);
        int surv = 0;
        for (const auto& cfg : hits) {
            Span sp = free4z;
            auto wr = S11.u;
            for (int k = 0; k < 4; ++k) {
                sp.include(m0_b[k][cfg[k].i]);
                sp.include(m0_b[k][cfg[k].j]);
                wr = p_add(wr, p_add(col_ka[k][cfg[k].i], col_ka[k][cfg[k].j], -1), -cfg[k].m);
            }
            for (int t = 0; t < 5; ++t) if (sp.contains(p_add(wr, S11.exc, t))) ++surv;
        }
        assert(surv == 0);
    }

    // N1) 2 triples + 3 pairs on 01234 (all slope-difference orbits t0 = 0, t1 in {1, 2})
    {
        int total_n1 = 0;
        for (int t1 : {1, 2}) {
            int t0 = 0;
            std::vector<int> P;
            for (int k = 0; k < 5; ++k) if (k != t0 && k != t1) P.push_back(k);
            Span free_t = H_span;
            free_t.include(full_line[t0]);
            free_t.include(full_line[t1]);
            Span s_rel = free_t;
            for (int pk : P) s_rel.include(all_diff_line[pk]);

            struct Opt { int i, j, m; std::vector<uint8_t> d; };
            std::array<std::vector<Opt>, 3> opts;
            for (int ri = 0; ri < 3; ++ri) {
                int pk = P[ri];
                std::array<std::vector<uint8_t>, 5> rb;
                for (int a = 0; a < 5; ++a) rb[a] = s_rel.reduce(col_ka[pk][a]);
                for (int i = 0; i < 5; ++i) {
                    for (int j = 0; j < i; ++j) {
                        int m = RECIP[(i - j + 5) % 5];
                        auto df = p_add(rb[i], rb[j], -1);
                        opts[ri].push_back({i, j, m, p_add(std::vector<uint8_t>(E.M, 0), df, m)});
                    }
                }
            }
            struct Trip { int kt, a1, a2, a3; std::vector<uint8_t> bv; };
            auto make_trips = [&](int tk) {
                std::vector<Trip> out;
                for (int kt = 1; kt <= 4; ++kt) {
                    for (int a1 = 0; a1 < 5; ++a1) {
                        for (int a2 = a1; a2 < 5; ++a2) {
                            int rhs = (a1 + a2 - RECIP[kt] + 25) % 5;
                            int a3 = (3 * rhs) % 5;
                            std::vector<uint8_t> bv(E.M, 0);
                            bv = p_add(bv, col_ka[tk][a1], kt);
                            bv = p_add(bv, col_ka[tk][a2], kt);
                            bv = p_add(bv, col_ka[tk][a3], (-2 * kt + 10) % 5);
                            out.push_back({kt, a1, a2, a3, std::move(bv)});
                        }
                    }
                }
                return out;
            };
            auto trips0 = make_trips(t0), trips1 = make_trips(t1);

            for (const auto& o0 : opts[0])
            for (const auto& o1 : opts[1])
            for (const auto& o2 : opts[2]) {
                auto rem = p_add(p_add(p_add(s_rel.reduce(S11.u), o0.d, -1), o1.d, -1), o2.d, -1);
                if (p_nz(rem)) continue;
                Span sp_p = free_t;
                auto wr = S11.u;
                const Opt* arr[3] = {&o0, &o1, &o2};
                for (int ri = 0; ri < 3; ++ri) {
                    int pk = P[ri];
                    sp_p.include(m0_b[pk][arr[ri]->i]);
                    sp_p.include(m0_b[pk][arr[ri]->j]);
                    auto df = p_add(col_ka[pk][arr[ri]->i], col_ka[pk][arr[ri]->j], -1);
                    wr = p_add(wr, df, -arr[ri]->m);
                }
                bool any_t = false;
                for (int t = 0; t < 5; ++t) if (sp_p.contains(p_add(wr, S11.exc, t))) any_t = true;
                if (!any_t) continue;

                Span sp_base = H_span;
                for (int ri = 0; ri < 3; ++ri) {
                    int pk = P[ri];
                    sp_base.include(m0_b[pk][arr[ri]->i]);
                    sp_base.include(m0_b[pk][arr[ri]->j]);
                }
                Span sp_td = sp_base;
                sp_td.include(all_diff_line[t0]);
                sp_td.include(all_diff_line[t1]);
                auto exc_red = sp_td.reduce(S11.exc);
                for (const auto& tr0 : trips0) {
                    auto r0 = p_add(wr, tr0.bv, -1);
                    auto r0_red = sp_td.reduce(r0);
                    for (const auto& tr1 : trips1) {
                        auto r01_red = p_add(r0_red, sp_td.reduce(tr1.bv), -1);
                        for (int t = 0; t < 5; ++t) {
                            if (!p_nz(p_add(r01_red, exc_red, t))) {
                                Span sp_ex = sp_base;
                                sp_ex.include(m0_b[t0][tr0.a1]);
                                if (tr0.a2 != tr0.a1) sp_ex.include(m0_b[t0][tr0.a2]);
                                if (tr0.a3 != tr0.a1 && tr0.a3 != tr0.a2) {
                                    sp_ex.include(m0_b[t0][tr0.a3]);
                                }
                                sp_ex.include(m0_b[t1][tr1.a1]);
                                if (tr1.a2 != tr1.a1) sp_ex.include(m0_b[t1][tr1.a2]);
                                if (tr1.a3 != tr1.a1 && tr1.a3 != tr1.a2) {
                                    sp_ex.include(m0_b[t1][tr1.a3]);
                                }
                                if (sp_ex.contains(p_add(p_add(r0, tr1.bv, -1), S11.exc, t))) {
                                    ++total_n1;
                                }
                            }
                        }
                    }
                }
            }
        }
        assert(total_n1 == 0);
        std::cout << "  [N1: 2 triples + 3 pairs on 01234] survivors=0\n";
    }

    // N2) 0123v with n_z >= 1: 5 pairs + 2z (verticalPair) and 1 triple + 4 pairs + 1z (N2a, N2b)
    {
        // 5 pairs + arbitrary z_cols (S32 verticalPair)
        Span s_vp = H_span;
        s_vp.include(z_cols);
        for (int k = 0; k < 4; ++k) s_vp.include(all_diff_line[k]);
        for (int i = 0; i < 5; ++i) {
            for (int j = 0; j < i; ++j) {
                int mv = (4 * RECIP[(i - j + 5) % 5]) % 5;
                auto wr = p_add(S11.u, p_add(col_ka[5][i], col_ka[5][j], -1), -mv);
                Span t = s_vp;
                t.include(m0_b[5][i]);
                t.include(m0_b[5][j]);
                assert(t.rk == 364);
                for (int b = 0; b < 5; ++b) assert(!t.contains(p_add(wr, S11.exc, b)));
            }
        }

        // N2a: triple on v + 4 free-matched pairs on 0..3 + full z_cols
        int n2a = 0;
        for (int kt = 1; kt <= 4; ++kt)
        for (int a1 = 0; a1 < 5; ++a1)
        for (int a2 = a1; a2 < 5; ++a2) {
            int rhs = (a1 + a2 - 4 * RECIP[kt] + 25) % 5;
            int a3 = (3 * rhs) % 5;
            std::vector<uint8_t> bv(E.M, 0);
            bv = p_add(bv, col_ka[5][a1], kt);
            bv = p_add(bv, col_ka[5][a2], kt);
            bv = p_add(bv, col_ka[5][a3], (-2 * kt + 10) % 5);
            Span sp = s_vp;
            sp.include(m0_b[5][a1]);
            if (a2 != a1) sp.include(m0_b[5][a2]);
            if (a3 != a1 && a3 != a2) sp.include(m0_b[5][a3]);
            auto rem = p_add(S11.u, bv, -1);
            for (int t = 0; t < 5; ++t) if (sp.contains(p_add(rem, S11.exc, t))) ++n2a;
        }
        assert(n2a == 0);

        // N2b: moment-0 triple on finite line kt_line in 0..3 + pair(v) + 3 matched + full z_cols
        int n2b = 0;
        for (int kt_line = 0; kt_line < 4; ++kt_line) {
            Span sp_rel = H_span;
            sp_rel.include(z_cols);
            for (int k = 0; k < 4; ++k) if (k != kt_line) sp_rel.include(all_diff_line[k]);
            struct Trip0 { int a1, a2, a3; std::vector<uint8_t> bv; };
            std::vector<Trip0> trips;
            for (int ma = 0; ma < 5; ++ma) {
                trips.push_back({ma, ma, ma, std::vector<uint8_t>(E.M, 0)});
                for (int d = 1; d <= 2; ++d) {
                    for (int kt = 1; kt <= 4; ++kt) {
                        int a1 = (ma + d) % 5, a2 = (ma + 5 - d) % 5;
                        std::vector<uint8_t> bv(E.M, 0);
                        bv = p_add(bv, col_ka[kt_line][a1], kt);
                        bv = p_add(bv, col_ka[kt_line][a2], kt);
                        bv = p_add(bv, col_ka[kt_line][ma], (-2 * kt + 10) % 5);
                        trips.push_back({a1, a2, ma, std::move(bv)});
                    }
                }
            }
            for (int i = 0; i < 5; ++i)
            for (int j = 0; j < i; ++j) {
                int mv = (4 * RECIP[(i - j + 5) % 5]) % 5;
                auto vp = p_add(std::vector<uint8_t>(E.M, 0),
                                p_add(col_ka[5][i], col_ka[5][j], -1), mv);
                Span sp_v = sp_rel;
                sp_v.include(m0_b[5][i]);
                sp_v.include(m0_b[5][j]);
                for (const auto& tr : trips) {
                    Span sp = sp_v;
                    sp.include(m0_b[kt_line][tr.a1]);
                    if (tr.a2 != tr.a1) sp.include(m0_b[kt_line][tr.a2]);
                    if (tr.a3 != tr.a1 && tr.a3 != tr.a2) sp.include(m0_b[kt_line][tr.a3]);
                    auto rem = p_add(p_add(S11.u, vp, -1), tr.bv, -1);
                    for (int t = 0; t < 5; ++t) if (sp.contains(p_add(rem, S11.exc, t))) ++n2b;
                }
            }
        }
        assert(n2b == 0);
        std::cout << "  [N2: 0123v + z (5p+2z, N2a triple=v, N2b triple=0..3)] survivors=0\n";
    }
}

struct CubicChoice {
    int s, b1, b2, b1p, b2p;
    std::vector<uint8_t> vec;
};

static std::vector<std::vector<CubicChoice>> mitm_cubic_pairs(
    int M,
    const std::vector<uint8_t>& exc,
    const Span& Q,
    const std::array<std::array<std::array<std::array<std::vector<uint8_t>, 5>, 5>, 5>, 6>& cub,
    const std::vector<std::tuple<int, int, int, int>>& pairs_db) {

    std::vector<int> fcoords;
    for (int i = 0; i < M; ++i) if (Q.rows[i].empty()) fcoords.push_back(i);
    int K = static_cast<int>(fcoords.size());
    auto compress = [&](const std::vector<uint8_t>& vr) {
        std::vector<uint8_t> c(K);
        for (int i = 0; i < K; ++i) c[i] = vr[fcoords[i]];
        return c;
    };

    std::vector<std::vector<CubicChoice>> aopts;
    std::vector<int> aidx;
    for (int idx = 0; idx < static_cast<int>(pairs_db.size()); ++idx) {
        auto [k, a, d1, d2] = pairs_db[idx];
        if (!d1 && !d2) continue;
        std::map<std::vector<uint8_t>, CubicChoice> uniq;
        for (int s : {1, 2}) {
            int is = RECIP[s], st1 = (is * d1) % 5, st2 = (is * d2) % 5;
            for (int b1 = 0; b1 < 5; ++b1) {
                int b1p = (b1 + 5 - st1) % 5;
                for (int b2 = 0; b2 < 5; ++b2) {
                    int b2p = (b2 + 5 - st2) % 5;
                    auto diff = p_add(cub[k][a][b1][b2], cub[k][a][b1p][b2p], -1);
                    auto red = compress(Q.reduce(p_add(std::vector<uint8_t>(M, 0), diff, s)));
                    if (uniq.find(red) == uniq.end()) uniq[red] = {s, b1, b2, b1p, b2p, red};
                }
            }
        }
        std::vector<CubicChoice> opts;
        for (auto& [_, ch] : uniq) opts.push_back(std::move(ch));
        aopts.push_back(std::move(opts));
        aidx.push_back(idx);
    }

    auto target = compress(Q.reduce(exc));
    int na = static_cast<int>(aopts.size()), mid = na / 2;
    std::map<std::vector<uint8_t>, std::vector<std::vector<CubicChoice>>> lmap;
    std::vector<CubicChoice> cur_l;
    auto dl = [&](auto& self, int i, const std::vector<uint8_t>& sum) -> void {
        if (i == mid) { lmap[sum].push_back(cur_l); return; }
        for (const auto& ch : aopts[i]) {
            cur_l.push_back(ch);
            self(self, i + 1, p_add(sum, ch.vec, 1));
            cur_l.pop_back();
        }
    };
    dl(dl, 0, std::vector<uint8_t>(K, 0));

    std::vector<std::vector<CubicChoice>> hits;
    std::vector<CubicChoice> cur_r;
    auto dr = [&](auto& self, int i, const std::vector<uint8_t>& rem) -> void {
        if (i == na) {
            auto it = lmap.find(rem);
            if (it != lmap.end()) {
                for (const auto& lv : it->second) {
                    std::vector<CubicChoice> full(pairs_db.size(), {0, 0, 0, 0, 0, {}});
                    for (int t = 0; t < mid; ++t) full[aidx[t]] = lv[t];
                    for (int t = mid; t < na; ++t) full[aidx[t]] = cur_r[t - mid];
                    hits.push_back(std::move(full));
                }
            }
            return;
        }
        for (const auto& ch : aopts[i]) {
            cur_r.push_back(ch);
            self(self, i + 1, p_add(rem, ch.vec, -1));
            cur_r.pop_back();
        }
    };
    dr(dr, mid, target);
    return hits;
}

static void verify_exceptional_twelve(const ProjSetup& S11, const ProjSetup& S12) {
    std::cout << "\n=== Part 3: Complete Exceptional 12-Factor Exclusion (Deg 11 & 12) ===\n";
    const auto& E11 = S11.E;
    const auto& E12 = S12.E;

    // Verify y^c-conjugation invariance of E mod H at degrees 11 and 12
    for (const ProjSetup* PS : {&S11, &S12}) {
        Span h(PS->E.M);
        h.include(PS->extra);
        for (int c = 0; c < 5; ++c) {
            auto w1c = PS->E.mul(PS->E.mul(PS->E.inv(PS->yp[c]), PS->W1), PS->yp[c]);
            auto w2c = PS->E.mul(PS->E.mul(PS->E.inv(PS->yp[c]), PS->W2), PS->yp[c]);
            auto uc = PS->E.project(PS->E.log1(PS->E.add(w1c, PS->one, -1)));
            auto vc = PS->E.project(PS->E.log1(PS->E.add(w2c, PS->one, -1)));
            assert(h.contains(p_add(p_add(vc, uc, -2), PS->exc, -1)));
        }
    }

    // Shared lazy degree-12 basis cache for (k, a, match_val in {0, 1, 2})
    using BasisVec = std::vector<std::vector<uint8_t>>;
    std::array<std::array<std::array<BasisVec, 3>, 5>, 6> c12_cache;
    std::array<std::array<std::array<bool, 3>, 5>, 6> c12_ready{};
    auto get_c12 = [&](int k, int a, int mv) -> const BasisVec& {
        if (!c12_ready[k][a][mv]) {
            c12_cache[k][a][mv] = S12.to_basis(S12.make_cols(S12.at_g(k, a), 1, 1, mv));
            c12_ready[k][a][mv] = true;
        }
        return c12_cache[k][a][mv];
    };

    // E1) 5 pairs + 2z on 01234 and 0123v: filter 625 tuples at deg 11, then verify deg 12 -> 0!
    {
        auto z_diff11 = S11.to_basis(S11.make_cols(S11.D, 2, 0, 0));
        auto z_diff12 = S12.to_basis(S12.make_cols(S12.D, 2, 0, 0));
        for (bool use_v : {false, true}) {
            std::array<int, 5> L5 = {0, 1, 2, 3, use_v ? 5 : 4};
            std::array<std::array<BasisVec, 5>, 5> tails11;
            for (int j = 0; j < 5; ++j) {
                int k = L5[j];
                int mv = use_v ? (k == 5 ? 1 : 2) : 0;
                for (int a = 0; a < 5; ++a) {
                    tails11[j][a] = S11.to_basis(S11.make_cols(S11.at_g(k, a), 1, 1, mv));
                }
            }
            Span bz11(E11.M);
            bz11.include(S11.extra);
            bz11.include(z_diff11);
            int surv12 = 0;
            Span s0 = bz11;
            s0.include(tails11[0][0]);
            for (int a1 = 0; a1 < 5; ++a1) {
                Span s1 = s0; s1.include(tails11[1][a1]);
                for (int a2 = 0; a2 < 5; ++a2) {
                    Span s2 = s1; s2.include(tails11[2][a2]);
                    for (int a3 = 0; a3 < 5; ++a3) {
                        Span s3 = s2; s3.include(tails11[3][a3]);
                        for (int a4 = 0; a4 < 5; ++a4) {
                            Span s4 = s3; s4.include(tails11[4][a4]);
                            if (!s4.contains(S11.exc)) continue;
                            int tup[5] = {0, a1, a2, a3, a4};
                            Span s12(E12.M);
                            s12.include(S12.extra);
                            s12.include(z_diff12);
                            for (int j = 0; j < 5; ++j) {
                                int k = L5[j];
                                int mv = use_v ? (k == 5 ? 1 : 2) : 0;
                                s12.include(get_c12(k, tup[j], mv));
                            }
                            if (s12.contains(S12.exc)) ++surv12;
                        }
                    }
                }
            }
            assert(surv12 == 0);
        }
        std::cout << "  [E1: 5 pairs + 2z on 01234 and 0123v, deg 11->12] survivors=0\n";
    }

    // E2 & E3) Single-z degree-2 vanishing + joint degree-7 independence of (B_{t1}, B_{t2})
    //          + all 4 finite pair choices on the 7 deg-11 0123v tuples at degree 12!
    {
        auto z11 = S11.make_cols(S11.D, 2);
        int c7 = E11.cut_len(7);
        auto cut7 = [&](const std::vector<uint8_t>& w) {
            return std::vector<uint8_t>(w.begin(), w.begin() + c7);
        };
        for (bool use_v : {false, true}) {
            std::array<int, 5> L5 = {0, 1, 2, 3, use_v ? 5 : 4};
            Span t(E11.M), s7(c7);
            t.include(S11.extra);
            for (const auto& ex : S11.extra) s7.insert(cut7(ex));
            s7.insert(cut7(S11.exc));
            for (int k : L5) {
                t.include(S11.make_cols(S11.g_line[k]));
                auto c0 = E11.project(E11.log5(S11.g_line[k]));
                for (int li : {1, 2}) {
                    auto d = E11.project(E11.log5(E11.mul(S11.g_line[k], S11.letters[li].first)));
                    s7.insert(cut7(p_add(d, c0, -1)));
                }
            }
            // Single z-root test (E2): ell(D) is outside H + 5 lines, differences inside
            assert(t.contains(S11.exc));
            assert(t.contains(p_add(z11[1], z11[0], -1)));
            assert(t.contains(p_add(z11[2], z11[0], -1)));
            assert(!t.contains(z11[0]));

            // Joint independence of every pair (B_{t1}, B_{t2}) of second moments at deg 7 (E3)
            auto B_col = [&](int k) {
                auto c0 = E11.project(E11.log5(S11.at_g(k, 0)));
                auto c1 = E11.project(E11.log5(S11.at_g(k, 1)));
                auto c2 = E11.project(E11.log5(S11.at_g(k, 2)));
                return cut7(p_add(p_add(c2, c1, -2), c0, 1));
            };
            for (int i = 0; i < 5; ++i) {
                for (int j = i + 1; j < 5; ++j) {
                    Span st = s7;
                    assert(st.insert(B_col(L5[i])));
                    assert(st.insert(B_col(L5[j])));
                }
            }
        }

        const std::vector<std::string> seven = {
            "00002", "01232", "01233", "02411", "02412", "03142", "03144"
        };
        std::array<int, 5> L5v = {0, 1, 2, 3, 5};
        int e3_surv12 = 0;
        for (const auto& tup : seven) {
            for (int pj = 0; pj < 4; ++pj) {
                Span sp(E12.M);
                sp.include(S12.extra);
                for (int j = 0; j < 5; ++j) {
                    int k = L5v[j], a = tup[j] - '0';
                    sp.include(get_c12(k, a, (j == pj) ? 2 : 0));
                }
                if (sp.contains(S12.exc)) ++e3_surv12;
            }
        }
        assert(e3_surv12 == 0);
        std::cout << "  [E2 & E3: 1t+4p+1z and 2t+3p on 01234 & 0123v, deg 12] survivors=0\n";
    }

    // Precompute deg-11 m0, m2, m6, cubic grid, and quartic linear/bilinear columns
    std::array<std::array<std::vector<std::vector<uint8_t>>, 5>, 6> m0_11, m2_11, m6_11, m2_12;
    std::array<std::array<std::array<std::array<std::vector<uint8_t>, 5>, 5>, 5>, 6> cub11, cub12;
    std::array<std::array<bool, 5>, 6> m2_12_ok{}, cub12_ok{};
    std::array<std::array<std::array<std::vector<uint8_t>, 3>, 5>, 6> q_lin;
    std::array<std::array<std::array<std::array<std::vector<uint8_t>, 2>, 3>, 5>, 6> q_bil;
    const int QIDX[3] = {3, 4, 6};
    int c8 = E11.cut_len(8), c9 = E11.cut_len(9), c10 = E11.cut_len(10);
    auto cut = [](const std::vector<uint8_t>& v, int len) {
        return std::vector<uint8_t>(v.begin(), v.begin() + len);
    };

    for (int k = 0; k < 6; ++k) {
        for (int a = 0; a < 5; ++a) {
            auto ga = S11.at_g(k, a);
            m0_11[k][a] = S11.to_basis(S11.make_cols(ga, 1, 1, 0));
            m2_11[k][a] = S11.to_basis(S11.make_cols(ga, 1, 1, 2));
            m6_11[k][a] = S11.to_basis(S11.make_cols(ga, 1, 1, 6));

            Span chk6(E11.M);
            chk6.include(m6_11[k][a]);
            auto base0 = E11.project(E11.log5(ga));
            auto d4 = p_add(E11.project(E11.log5(E11.mul(ga, S11.letters[4].first))), base0, -1);
            auto d5 = p_add(E11.project(E11.log5(E11.mul(ga, S11.letters[5].first))), base0, -1);
            assert(chk6.contains(p_add(d5, d4, -1))); // [D, y, x] == [D, x, y] mod quintics!

            auto w1 = ga;
            for (int b1 = 0; b1 < 5; ++b1) {
                auto w2 = w1;
                for (int b2 = 0; b2 < 5; ++b2) {
                    cub11[k][a][b1][b2] = E11.project(E11.log5(w2));
                    w2 = E11.mul(w2, S11.letters[2].first);
                }
                w1 = E11.mul(w1, S11.letters[1].first);
            }
            for (int ri = 0; ri < 3; ++ri) {
                const auto& Lq = S11.letters[QIDX[ri]].first;
                q_lin[k][a][ri] = p_add(E11.project(E11.log5(E11.mul(ga, Lq))), base0, -1);
                for (int bi = 0; bi < 2; ++bi) {
                    auto gc = E11.mul(ga, S11.letters[1 + bi].first);
                    auto dgc = p_add(E11.project(E11.log5(E11.mul(gc, Lq))),
                                     E11.project(E11.log5(gc)), -1);
                    q_bil[k][a][ri][bi] = p_add(dgc, q_lin[k][a][ri], -1);
                }
            }

            // Certify exact degree-10 rank-1 (cubic x quartic) bilinear formula mod m6_11 across
            // ALL 25 cubic pairs (b1, b2) in F_5^2, all 3 quartic basis slots QIDX[0..2], and a
            // combined multi-quartic vector (2, 3, 4)!
            Span chk10(c10);
            for (const auto& v6 : m6_11[k][a]) chk10.insert(cut(v6, c10));
            const std::array<std::array<int, 3>, 4> q_tests = {{
                {1, 0, 0}, {0, 1, 0}, {0, 0, 1}, {2, 3, 4}
            }};
            auto pref1 = ga;
            for (int b1 = 0; b1 < 5; ++b1) {
                auto pref = pref1;
                for (int b2 = 0; b2 < 5; ++b2) {
                    const auto& base_cub = cub11[k][a][b1][b2];
                    for (const auto& qt : q_tests) {
                        auto w_plus = pref;
                        for (int ri = 0; ri < 3; ++ri) {
                            for (int e = 0; e < qt[ri]; ++e) {
                                w_plus = E11.mul(w_plus, S11.letters[QIDX[ri]].first);
                            }
                        }
                        auto actual = cut(p_add(E11.project(E11.log5(w_plus)),
                                                base_cub, -1), c10);
                        std::vector<uint8_t> model(c10, 0);
                        for (int ri = 0; ri < 3; ++ri) {
                            if (!qt[ri]) continue;
                            auto term = cut(q_lin[k][a][ri], c10);
                            term = p_add(term, cut(q_bil[k][a][ri][0], c10), b1);
                            term = p_add(term, cut(q_bil[k][a][ri][1], c10), b2);
                            model = p_add(model, term, qt[ri]);
                        }
                        assert(chk10.contains(p_add(actual, model, -1)));
                    }
                    pref = E11.mul(pref, S11.letters[2].first);
                }
                pref1 = E11.mul(pref1, S11.letters[1].first);
            }
        }
    }

    auto ensure_12_cub = [&](int k, int a) {
        if (!cub12_ok[k][a]) {
            auto w1 = S12.at_g(k, a);
            for (int b1 = 0; b1 < 5; ++b1) {
                auto w2 = w1;
                for (int b2 = 0; b2 < 5; ++b2) {
                    cub12[k][a][b1][b2] = E12.project(E12.log5(w2));
                    w2 = E12.mul(w2, S12.letters[2].first);
                }
                w1 = E12.mul(w1, S12.letters[1].first);
            }
            cub12_ok[k][a] = true;
        }
    };
    (void)m2_12;
    (void)m2_12_ok;

    // E4) 1 quadruple + 4 pairs on 01234 and 0123v:
    //     4A covered by E3; check 4C on both supports + 4B on 01234 + rank-1 bilinear 4B on 0123v!
    {
        for (bool use_v : {false, true}) {
            std::array<int, 5> L5 = {0, 1, 2, 3, use_v ? 5 : 4};
            std::vector<int> qpos = use_v ? std::vector<int>{0, 1, 2, 3, 4} : std::vector<int>{4};
            int surv_4c = 0, surv_4b_01234 = 0;
            for (int qj : qpos) {
                int qk = L5[qj];
                std::vector<int> pjs;
                for (int j = 0; j < 5; ++j) if (j != qj) pjs.push_back(j);
                Span sp0(E11.M);
                sp0.include(S11.extra);
                sp0.include(m0_11[L5[pjs[0]]][0]);
                for (int a1 = 0; a1 < 5; ++a1) {
                    Span sp1 = sp0; sp1.include(m0_11[L5[pjs[1]]][a1]);
                    for (int a2 = 0; a2 < 5; ++a2) {
                        Span sp2 = sp1; sp2.include(m0_11[L5[pjs[2]]][a2]);
                        for (int a3 = 0; a3 < 5; ++a3) {
                            Span sp = sp2; sp.include(m0_11[L5[pjs[3]]][a3]);
                            if (!use_v) {
                                for (int qa = 0; qa < 5; ++qa) {
                                    Span sqa = sp; sqa.include(m0_11[qk][qa]);
                                    for (int qb = qa + 1; qb < 5; ++qb) {
                                        Span sqab = sqa; sqab.include(m0_11[qk][qb]);
                                        if (sqab.contains(S11.exc)) ++surv_4b_01234;
                                    }
                                }
                            }
                            for (int amiss = 0; amiss < 5; ++amiss) {
                                Span sp_4c = sp;
                                std::vector<uint8_t> fq(E11.M, 0);
                                for (int r = 1; r <= 4; ++r) {
                                    int a = (amiss + r) % 5;
                                    sp_4c.include(m0_11[qk][a]);
                                    fq = p_add(fq, cub11[qk][a][0][0], r);
                                }
                                for (int s = 1; s <= 4; ++s) {
                                    if (sp_4c.contains(p_add(S11.exc, fq, -s))) ++surv_4c;
                                }
                            }
                        }
                    }
                }
            }
            assert(surv_4c == 0 && surv_4b_01234 == 0);
        }

        // E4B on 0123v: hoisted Span across the 4 paired lines + deg-9/10 rank-1 bilinear solve!
        std::array<int, 5> L5v = {0, 1, 2, 3, 5};
        int db0_hits11 = 0, deg9_q_feas = 0, deg10_bil_feas = 0;
        int db_nz_hits11 = 0, stage2_db_nz_surv = 0;
        using BasisGrid = std::vector<std::vector<uint8_t>>;
        std::array<std::array<std::array<std::array<BasisGrid, 5>, 5>, 5>, 6>
            fc_cache;
        auto get_fc = [&](int lk, int la, int b1, int b2) -> const auto& {
            auto& sl = fc_cache[lk][la][b1][b2];
            if (sl.empty()) {
                auto w = S11.at_g(lk, la);
                for (int i = 0; i < b1; ++i) w = E11.mul(w, S11.letters[1].first);
                for (int i = 0; i < b2; ++i) w = E11.mul(w, S11.letters[2].first);
                sl = S11.to_basis(S11.make_cols(w, 1, 3, 0));
            }
            return sl;
        };

        Span base_m0(E11.M), base_m2(E11.M), base_q8(c8);
        base_m0.include(S11.extra);
        base_m2.include(S11.extra);
        for (const auto& ex : S11.extra) base_q8.insert(cut(ex, c8));

        for (int qj = 0; qj < 5; ++qj) {
            int qk = L5v[qj];
            std::vector<int> pjs;
            for (int j = 0; j < 5; ++j) if (j != qj) pjs.push_back(j);
            int l0 = L5v[pjs[0]], l1 = L5v[pjs[1]], l2 = L5v[pjs[2]], l3 = L5v[pjs[3]];

            Span m0_0 = base_m0, m2_0 = base_m2, q8_0 = base_q8;
            m0_0.include(m0_11[l0][0]);
            m2_0.include(m2_11[l0][0]);
            for (const auto& vq : m2_11[l0][0]) q8_0.insert(cut(vq, c8));

            for (int a1 = 0; a1 < 5; ++a1) {
                Span m0_1 = m0_0, m2_1 = m2_0, q8_1 = q8_0;
                m0_1.include(m0_11[l1][a1]);
                m2_1.include(m2_11[l1][a1]);
                for (const auto& vq : m2_11[l1][a1]) q8_1.insert(cut(vq, c8));

                for (int a2 = 0; a2 < 5; ++a2) {
                    Span m0_2 = m0_1, m2_2 = m2_1, q8_2 = q8_1;
                    m0_2.include(m0_11[l2][a2]);
                    m2_2.include(m2_11[l2][a2]);
                    for (const auto& vq : m2_11[l2][a2]) q8_2.insert(cut(vq, c8));

                    for (int a3 = 0; a3 < 5; ++a3) {
                        Span m0_3 = m0_2, m2_3 = m2_2, q8_3 = q8_2;
                        m0_3.include(m0_11[l3][a3]);
                        m2_3.include(m2_11[l3][a3]);
                        for (const auto& vq : m2_11[l3][a3]) q8_3.insert(cut(vq, c8));

                        for (int qa = 0; qa < 5; ++qa) {
                            Span m0_4 = m0_3; m0_4.include(m0_11[qk][qa]);
                            for (int qb = qa + 1; qb < 5; ++qb) {
                                Span sp_m0 = m0_4; sp_m0.include(m0_11[qk][qb]);
                                if (!sp_m0.contains(S11.exc)) continue;

                                std::array<std::pair<int, int>, 6> sp = {{
                                    {l0, 0}, {l1, a1}, {l2, a2}, {l3, a3}, {qk, qa}, {qk, qb}
                                }};
                                Span Q11 = m2_3;
                                Q11.include(m2_11[qk][qa]);
                                Q11.include(m2_11[qk][qb]);

                                Span Q8 = q8_3;
                                for (const auto& vq : m2_11[qk][qa]) Q8.insert(cut(vq, c8));
                                for (const auto& vq : m2_11[qk][qb]) Q8.insert(cut(vq, c8));

                                std::array<std::vector<uint8_t>, 12> cub8;
                                for (int pi = 0; pi < 6; ++pi) {
                                    auto [lk, la] = sp[pi];
                                    auto d10 = p_add(cub11[lk][la][1][0], cub11[lk][la][0][0], -1);
                                    auto d01 = p_add(cub11[lk][la][0][1], cub11[lk][la][0][0], -1);
                                    cub8[2 * pi]     = Q8.reduce(cut(d10, c8));
                                    cub8[2 * pi + 1] = Q8.reduce(cut(d01, c8));
                                }
                                auto rhs8 = Q8.reduce(cut(S11.exc, c8));

                                std::vector<std::array<uint8_t, 13>> mat;
                                for (int i = 0; i < c8; ++i) {
                                    std::array<uint8_t, 13> row{};
                                    bool nzr = (rhs8[i] != 0);
                                    for (int j = 0; j < 12; ++j) {
                                        row[j] = cub8[j][i];
                                        if (row[j]) nzr = true;
                                    }
                                    row[12] = rhs8[i];
                                    if (nzr) mat.push_back(row);
                                }
                                int rt8 = 0;
                                std::vector<int> pcols;
                                std::array<bool, 12> isp{};
                                for (int col = 0; col < 12; ++col) {
                                    int pr = -1;
                                    for (int rr = rt8; rr < static_cast<int>(mat.size()); ++rr) {
                                        if (mat[rr][col]) { pr = rr; break; }
                                    }
                                    if (pr < 0) continue;
                                    std::swap(mat[rt8], mat[pr]);
                                    int ip = RECIP[mat[rt8][col]];
                                    for (int j = col; j <= 12; ++j) {
                                        mat[rt8][j] = static_cast<uint8_t>((mat[rt8][j] * ip) % 5);
                                    }
                                    for (int rr = 0; rr < static_cast<int>(mat.size()); ++rr) {
                                        if (rr != rt8 && mat[rr][col]) {
                                            int f = 5 - mat[rr][col];
                                            for (int j = col; j <= 12; ++j) {
                                                mat[rr][j] = static_cast<uint8_t>(
                                                    (mat[rr][j] + f * mat[rt8][j]) % 5);
                                            }
                                        }
                                    }
                                    pcols.push_back(col);
                                    isp[col] = true;
                                    ++rt8;
                                }
                                bool bad8 = false;
                                for (int rr = rt8; rr < static_cast<int>(mat.size()); ++rr) {
                                    if (mat[rr][12]) bad8 = true;
                                }
                                if (bad8) continue;

                                std::vector<int> fcols;
                                for (int col = 0; col < 12; ++col) {
                                    if (!isp[col]) fcols.push_back(col);
                                }
                                int nsol = 1;
                                for (size_t d = 0; d < fcols.size(); ++d) nsol *= 5;

                                auto check_quartic_bilinear = [&](const std::vector<int>& inact,
                                                                  const Span& s9,
                                                                  const Span& s10,
                                                                  const std::vector<uint8_t>& tr,
                                                                  int* cnt9) -> bool {
                                    int nin = static_cast<int>(inact.size()), nq = 3 * nin;
                                    std::vector<std::vector<uint8_t>> q9c(nq);
                                    for (int ii = 0; ii < nin; ++ii) {
                                        auto [lk, la] = sp[inact[ii]];
                                        for (int ri = 0; ri < 3; ++ri) {
                                            auto ql = cut(q_lin[lk][la][ri], c9);
                                            q9c[3 * ii + ri] = s9.reduce(std::move(ql));
                                        }
                                    }
                                    auto r9 = s9.reduce(cut(tr, c9));
                                    std::vector<std::vector<uint8_t>> m9;
                                    for (int i = 0; i < c9; ++i) {
                                        std::vector<uint8_t> row(nq + 1, 0);
                                        bool nz = (r9[i] != 0);
                                        for (int j = 0; j < nq; ++j) {
                                            row[j] = q9c[j][i];
                                            if (row[j]) nz = true;
                                        }
                                        row[nq] = r9[i];
                                        if (nz) m9.push_back(std::move(row));
                                    }
                                    int rt9 = 0;
                                    std::vector<int> pc9;
                                    std::vector<bool> ip9(nq, false);
                                    for (int col = 0; col < nq; ++col) {
                                        int pr = -1;
                                        for (int rr = rt9; rr < static_cast<int>(m9.size()); ++rr) {
                                            if (m9[rr][col]) { pr = rr; break; }
                                        }
                                        if (pr < 0) continue;
                                        std::swap(m9[rt9], m9[pr]);
                                        int ip = RECIP[m9[rt9][col]];
                                        for (int j = col; j <= nq; ++j) {
                                            m9[rt9][j] = static_cast<uint8_t>(
                                                (m9[rt9][j] * ip) % 5);
                                        }
                                        for (int rr = 0; rr < static_cast<int>(m9.size()); ++rr) {
                                            if (rr != rt9 && m9[rr][col]) {
                                                int f = 5 - m9[rr][col];
                                                for (int j = col; j <= nq; ++j) {
                                                    m9[rr][j] = static_cast<uint8_t>(
                                                        (m9[rr][j] + f * m9[rt9][j]) % 5);
                                                }
                                            }
                                        }
                                        pc9.push_back(col);
                                        ip9[col] = true;
                                        ++rt9;
                                    }
                                    for (int rr = rt9; rr < static_cast<int>(m9.size()); ++rr) {
                                        if (m9[rr][nq]) return false;
                                    }
                                    if (cnt9) ++(*cnt9);
                                    std::vector<int> fc9;
                                    for (int col = 0; col < nq; ++col) {
                                        if (!ip9[col]) fc9.push_back(col);
                                    }
                                    int ns9 = 1;
                                    for (size_t d = 0; d < fc9.size(); ++d) ns9 *= 5;
                                    for (int s9i = 0; s9i < ns9; ++s9i) {
                                        std::vector<int> dg(nq, 0);
                                        int t9 = s9i;
                                        for (int fc : fc9) { dg[fc] = t9 % 5; t9 /= 5; }
                                        for (int rr = 0; rr < rt9; ++rr) {
                                            int pc = pc9[rr], val = m9[rr][nq];
                                            for (int fc : fc9) {
                                                val = (val + 5 - (m9[rr][fc] * dg[fc]) % 5) % 5;
                                            }
                                            dg[pc] = val;
                                        }
                                        auto r10 = cut(tr, c10);
                                        int nb10 = 2 * nin;
                                        std::vector<std::vector<uint8_t>> b10c(
                                            nb10, std::vector<uint8_t>(c10, 0));
                                        for (int ii = 0; ii < nin; ++ii) {
                                            auto [lk, la] = sp[inact[ii]];
                                            for (int ri = 0; ri < 3; ++ri) {
                                                int gv = dg[3 * ii + ri];
                                                if (!gv) continue;
                                                r10 = p_add(r10, cut(q_lin[lk][la][ri], c10), -gv);
                                                b10c[2 * ii] = p_add(
                                                    b10c[2 * ii],
                                                    cut(q_bil[lk][la][ri][0], c10), gv);
                                                b10c[2 * ii + 1] = p_add(
                                                    b10c[2 * ii + 1],
                                                    cut(q_bil[lk][la][ri][1], c10), gv);
                                            }
                                            b10c[2 * ii] = s10.reduce(b10c[2 * ii]);
                                            b10c[2 * ii + 1] = s10.reduce(b10c[2 * ii + 1]);
                                        }
                                        r10 = s10.reduce(r10);
                                        std::vector<int> sol10;
                                        if (solve_f5_linear(b10c, r10, sol10)) return true;
                                    }
                                    return false;
                                };

                                for (int sm = 0; sm < nsol; ++sm) {
                                    std::array<int, 12> db{};
                                    int t = sm;
                                    for (int fc : fcols) { db[fc] = t % 5; t /= 5; }
                                    for (int rr = 0; rr < rt8; ++rr) {
                                        int pc = pcols[rr], val = mat[rr][12];
                                        for (int fc : fcols) {
                                            val = (val + 5 - (mat[rr][fc] * db[fc]) % 5) % 5;
                                        }
                                        db[pc] = val;
                                    }
                                    bool all_z = true;
                                    for (int x_db : db) if (x_db) all_z = false;

                                    if (all_z) {
                                        if (!Q11.contains(S11.exc)) continue;
                                        ++db0_hits11;
                                        Span Q9(c9), Q10(c10);
                                        for (const auto& ex : S11.extra) {
                                            Q9.insert(cut(ex, c9));
                                            Q10.insert(cut(ex, c10));
                                        }
                                        for (auto [lk, la] : sp) {
                                            for (const auto& vq : m6_11[lk][la]) {
                                                Q9.insert(cut(vq, c9));
                                                Q10.insert(cut(vq, c10));
                                            }
                                        }
                                        if (check_quartic_bilinear(
                                                {0, 1, 2, 3, 4, 5}, Q9, Q10, S11.exc,
                                                &deg9_q_feas)) {
                                            ++deg10_bil_feas;
                                        }
                                    } else {
                                        std::vector<int> fcoords;
                                        for (int i = 0; i < E11.M; ++i) {
                                            if (Q11.rows[i].empty()) fcoords.push_back(i);
                                        }
                                        int K = static_cast<int>(fcoords.size());
                                        auto comp = [&](const std::vector<uint8_t>& vr) {
                                            std::vector<uint8_t> c(K);
                                            for (int i = 0; i < K; ++i) c[i] = vr[fcoords[i]];
                                            return c;
                                        };
                                        struct Ch {
                                            int s, b1, b2, b1p, b2p;
                                            std::vector<uint8_t> v;
                                        };
                                        std::vector<std::map<std::vector<uint8_t>, std::vector<Ch>>>
                                            gmap;
                                        std::vector<int> aidx, inact;
                                        for (int pi = 0; pi < 6; ++pi) {
                                            int d1 = db[2 * pi], d2 = db[2 * pi + 1];
                                            if (!d1 && !d2) { inact.push_back(pi); continue; }
                                            auto [lk, la] = sp[pi];
                                            std::map<std::vector<uint8_t>, std::vector<Ch>> grps;
                                            for (int s : {1, 2}) {
                                                int is = RECIP[s];
                                                int st1 = (is * d1) % 5, st2 = (is * d2) % 5;
                                                for (int b1 = 0; b1 < 5; ++b1) {
                                                    int b1p = (b1 + 5 - st1) % 5;
                                                    for (int b2 = 0; b2 < 5; ++b2) {
                                                        int b2p = (b2 + 5 - st2) % 5;
                                                        auto df = p_add(
                                                            cub11[lk][la][b1][b2],
                                                            cub11[lk][la][b1p][b2p], -1);
                                                        auto rd = comp(Q11.reduce(p_add(
                                                            std::vector<uint8_t>(E11.M, 0),
                                                            df, s)));
                                                        grps[rd].push_back(
                                                            {s, b1, b2, b1p, b2p, rd});
                                                    }
                                                }
                                            }
                                            gmap.push_back(std::move(grps));
                                            aidx.push_back(pi);
                                        }
                                        int na = static_cast<int>(gmap.size()), mid = na / 2;
                                        std::map<std::vector<uint8_t>,
                                                 std::vector<std::vector<std::vector<uint8_t>>>>
                                            lmap;
                                        std::vector<std::vector<uint8_t>> clv;
                                        auto dl = [&](auto& self, int i,
                                                      const std::vector<uint8_t>& sum) -> void {
                                            if (i == mid) { lmap[sum].push_back(clv); return; }
                                            for (const auto& [v, _] : gmap[i]) {
                                                clv.push_back(v);
                                                self(self, i + 1, p_add(sum, v, 1));
                                                clv.pop_back();
                                            }
                                        };
                                        dl(dl, 0, std::vector<uint8_t>(K, 0));

                                        std::vector<std::vector<std::vector<uint8_t>>> matches;
                                        std::vector<std::vector<uint8_t>> crv;
                                        auto dr = [&](auto& self, int i,
                                                      const std::vector<uint8_t>& rem) -> void {
                                            if (i == na) {
                                                auto it = lmap.find(rem);
                                                if (it != lmap.end()) {
                                                    for (const auto& lv : it->second) {
                                                        auto full = lv;
                                                        full.insert(full.end(),
                                                                    crv.begin(), crv.end());
                                                        matches.push_back(std::move(full));
                                                    }
                                                }
                                                return;
                                            }
                                            for (const auto& [v, _] : gmap[i]) {
                                                crv.push_back(v);
                                                self(self, i + 1, p_add(rem, v, -1));
                                                crv.pop_back();
                                            }
                                        };
                                        dr(dr, mid, comp(Q11.reduce(S11.exc)));

                                        if (!matches.empty()) {
                                            db_nz_hits11 += static_cast<int>(matches.size());
                                            Span bm11(E11.M);
                                            bm11.include(S11.extra);
                                            for (int pi : inact) {
                                                bm11.include(m2_11[sp[pi].first][sp[pi].second]);
                                            }
                                            std::vector<Ch> chosen(na);
                                            for (const auto& vt : matches) {
                                                auto dfs_ex = [&](auto& self, int i, Span s11,
                                                                  std::vector<uint8_t> tr) -> void {
                                                    if (i == na) {
                                                        if (!s11.contains(tr)) return;
                                                        Span s9(c9), s10(c10);
                                                        for (const auto& ex : S11.extra) {
                                                            s9.insert(cut(ex, c9));
                                                            s10.insert(cut(ex, c10));
                                                        }
                                                        for (int pi : inact) {
                                                            auto [ik, ia] = sp[pi];
                                                            for (const auto& vq : m6_11[ik][ia]) {
                                                                s9.insert(cut(vq, c9));
                                                                s10.insert(cut(vq, c10));
                                                            }
                                                        }
                                                        for (int t = 0; t < na; ++t) {
                                                            auto [ak, aa] = sp[aidx[t]];
                                                            const auto& c = chosen[t];
                                                            for (const auto& vc :
                                                                 get_fc(ak, aa, c.b1, c.b2)) {
                                                                s9.insert(cut(vc, c9));
                                                                s10.insert(cut(vc, c10));
                                                            }
                                                            for (const auto& vc :
                                                                 get_fc(ak, aa, c.b1p, c.b2p)) {
                                                                s9.insert(cut(vc, c9));
                                                                s10.insert(cut(vc, c10));
                                                            }
                                                        }
                                                        if (check_quartic_bilinear(
                                                                inact, s9, s10, tr, nullptr)) {
                                                            ++stage2_db_nz_surv;
                                                        }
                                                        return;
                                                    }
                                                    auto [lk, la] = sp[aidx[i]];
                                                    for (const auto& ch : gmap[i][vt[i]]) {
                                                        chosen[i] = ch;
                                                        Span n11 = s11;
                                                        n11.include(get_fc(lk, la, ch.b1, ch.b2));
                                                        n11.include(get_fc(lk, la, ch.b1p, ch.b2p));
                                                        auto df = p_add(
                                                            cub11[lk][la][ch.b1][ch.b2],
                                                            cub11[lk][la][ch.b1p][ch.b2p], -1);
                                                        self(self, i + 1, std::move(n11),
                                                             p_add(tr, df, -ch.s));
                                                    }
                                                };
                                                dfs_ex(dfs_ex, 0, bm11, S11.exc);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        assert(db0_hits11 == 378 && deg9_q_feas == 378 && deg10_bil_feas == 0);
        assert(db_nz_hits11 == 1736 && stage2_db_nz_surv == 0);
        std::cout << "  [E4: 1 quad + 4 pairs (4A, 4B db=0 378->378->0, db!=0 1736->0, 4C)] "
                  << "survivors=0\n";
    }

    // E5) 6 pairs across all 6 lines (0, 1, 2, 3, 4, v): E5A (lam != 0) & E5B (lam == 0 -> deg 12)
    {
        Span free_s(E11.M);
        free_s.include(S11.extra);
        for (int k = 0; k < 6; ++k) free_s.include(S11.make_cols(S11.g_line[k], 1, 0, 0));
        assert(free_s.contains(S11.exc));

        struct Opt { int i, j, m; std::vector<uint8_t> d; };
        std::array<std::vector<Opt>, 6> opts;
        for (int k = 0; k < 6; ++k) {
            std::array<std::vector<uint8_t>, 5> b;
            for (int a = 0; a < 5; ++a) b[a] = free_s.reduce(cub11[k][a][0][0]);
            for (int i = 0; i < 5; ++i) {
                for (int j = 0; j < i; ++j) {
                    int m = RECIP[(i - j + 5) % 5];
                    opts[k].push_back({i, j, m, p_add(b[i], b[j], -1)});
                }
            }
        }
        // Conjugate by y^c so j = 0 on line 0 (4 orbit representatives -> 4 * 10^5 configs)
        std::vector<Opt> opts0;
        for (const auto& o : opts[0]) if (o.j == 0) opts0.push_back(o);
        opts[0] = std::move(opts0);

        int hits_5a = 0;
        auto dfs_5a = [&](auto& self, int k, const std::vector<uint8_t>& r) -> void {
            if (k == 6) { if (!p_nz(r)) ++hits_5a; return; }
            for (const auto& o : opts[k]) self(self, k + 1, p_add(r, o.d, -o.m));
        };
        dfs_5a(dfs_5a, 0, std::vector<uint8_t>(E11.M, 0));
        assert(hits_5a == 0); // already 0 hits at Stage 1 modulo free_s!

        // E5B: lam == 0 across all 3,125 matched-alpha tuples (alpha_0 = 0)
        int e5b_chk = 0, e5b_h11 = 0, e5b_h12 = 0;
        Span bm0(E11.M), bm2(E11.M), bq8(c8);
        bm0.include(S11.extra);
        bm2.include(S11.extra);
        for (const auto& ex : S11.extra) bq8.insert(cut(ex, c8));
        bm0.include(m0_11[0][0]);
        bm2.include(m2_11[0][0]);
        for (const auto& vq : m2_11[0][0]) bq8.insert(cut(vq, c8));

        for (int a1 = 0; a1 < 5; ++a1) {
            Span m0_1 = bm0, m2_1 = bm2, q8_1 = bq8;
            m0_1.include(m0_11[1][a1]); m2_1.include(m2_11[1][a1]);
            for (const auto& vq : m2_11[1][a1]) q8_1.insert(cut(vq, c8));
            for (int a2 = 0; a2 < 5; ++a2) {
                Span m0_2 = m0_1, m2_2 = m2_1, q8_2 = q8_1;
                m0_2.include(m0_11[2][a2]); m2_2.include(m2_11[2][a2]);
                for (const auto& vq : m2_11[2][a2]) q8_2.insert(cut(vq, c8));
                for (int a3 = 0; a3 < 5; ++a3) {
                    Span m0_3 = m0_2, m2_3 = m2_2, q8_3 = q8_2;
                    m0_3.include(m0_11[3][a3]); m2_3.include(m2_11[3][a3]);
                    for (const auto& vq : m2_11[3][a3]) q8_3.insert(cut(vq, c8));
                    for (int a4 = 0; a4 < 5; ++a4) {
                        Span m0_4 = m0_3, m2_4 = m2_3, q8_4 = q8_3;
                        m0_4.include(m0_11[4][a4]); m2_4.include(m2_11[4][a4]);
                        for (const auto& vq : m2_11[4][a4]) q8_4.insert(cut(vq, c8));
                        for (int a5 = 0; a5 < 5; ++a5) {
                            Span sp_m0 = m0_4; sp_m0.include(m0_11[5][a5]);
                            if (!sp_m0.contains(S11.exc)) continue;

                            std::array<std::pair<int, int>, 6> sp = {{
                                {0, 0}, {1, a1}, {2, a2}, {3, a3}, {4, a4}, {5, a5}
                            }};
                            Span Q11 = m2_4; Q11.include(m2_11[5][a5]);
                            Span Q8 = q8_4;
                            for (const auto& vq : m2_11[5][a5]) Q8.insert(cut(vq, c8));

                            std::array<std::vector<uint8_t>, 12> cub8;
                            for (int p = 0; p < 6; ++p) {
                                auto [lk, la] = sp[p];
                                auto d10 = p_add(cub11[lk][la][1][0], cub11[lk][la][0][0], -1);
                                auto d01 = p_add(cub11[lk][la][0][1], cub11[lk][la][0][0], -1);
                                cub8[2 * p]     = Q8.reduce(cut(d10, c8));
                                cub8[2 * p + 1] = Q8.reduce(cut(d01, c8));
                            }
                            auto rhs8 = Q8.reduce(cut(S11.exc, c8));

                            std::vector<std::array<uint8_t, 13>> mat;
                            for (int i = 0; i < c8; ++i) {
                                std::array<uint8_t, 13> row{};
                                bool nzr = (rhs8[i] != 0);
                                for (int j = 0; j < 12; ++j) {
                                    row[j] = cub8[j][i];
                                    if (row[j]) nzr = true;
                                }
                                row[12] = rhs8[i];
                                if (nzr) mat.push_back(row);
                            }
                            int rt = 0;
                            std::vector<int> pcols;
                            std::array<bool, 12> isp{};
                            for (int col = 0; col < 12; ++col) {
                                int pr = -1;
                                for (int r = rt; r < static_cast<int>(mat.size()); ++r) {
                                    if (mat[r][col]) { pr = r; break; }
                                }
                                if (pr < 0) continue;
                                std::swap(mat[rt], mat[pr]);
                                int ip = RECIP[mat[rt][col]];
                                for (int j = col; j <= 12; ++j) {
                                    mat[rt][j] = static_cast<uint8_t>((mat[rt][j] * ip) % 5);
                                }
                                for (int r = 0; r < static_cast<int>(mat.size()); ++r) {
                                    if (r != rt && mat[r][col]) {
                                        int f = 5 - mat[r][col];
                                        for (int j = col; j <= 12; ++j) {
                                            mat[r][j] = static_cast<uint8_t>(
                                                (mat[r][j] + f * mat[rt][j]) % 5);
                                        }
                                    }
                                }
                                pcols.push_back(col);
                                isp[col] = true;
                                ++rt;
                            }
                            bool bad = false;
                            for (int r = rt; r < static_cast<int>(mat.size()); ++r) {
                                if (mat[r][12]) bad = true;
                            }
                            if (bad) continue;

                            std::vector<int> fcols;
                            for (int col = 0; col < 12; ++col) if (!isp[col]) fcols.push_back(col);
                            int nsol = 1;
                            for (size_t d = 0; d < fcols.size(); ++d) nsol *= 5;

                            for (int sm = 0; sm < nsol; ++sm) {
                                std::array<int, 12> db{};
                                int t = sm;
                                for (int fc : fcols) { db[fc] = t % 5; t /= 5; }
                                for (int r = 0; r < rt; ++r) {
                                    int pc = pcols[r], val = mat[r][12];
                                    for (int fc : fcols) {
                                        val = (val + 5 - (mat[r][fc] * db[fc]) % 5) % 5;
                                    }
                                    db[pc] = val;
                                }
                                ++e5b_chk;
                                std::vector<std::tuple<int, int, int, int>> plist;
                                for (int p = 0; p < 6; ++p) {
                                    plist.emplace_back(
                                        sp[p].first, sp[p].second, db[2 * p], db[2 * p + 1]);
                                }
                                auto h11 = mitm_cubic_pairs(E11.M, S11.exc, Q11, cub11, plist);
                                if (!h11.empty()) {
                                    e5b_h11 += static_cast<int>(h11.size());
                                    Span Q12(E12.M);
                                    Q12.include(S12.extra);
                                    for (auto [lk, la] : sp) {
                                        ensure_12_cub(lk, la);
                                        Q12.include(get_c12(lk, la, 2));
                                    }
                                    auto h12 = mitm_cubic_pairs(E12.M, S12.exc, Q12, cub12, plist);
                                    e5b_h12 += static_cast<int>(h12.size());
                                }
                            }
                        }
                    }
                }
            }
        }
        assert(e5b_chk == 320 && e5b_h11 == 8 && e5b_h12 == 0);
        std::cout << "  [E5: 6 pairs on 01234v (E5A stage1=0, E5B 320->8->0 at deg 12)] "
                  << "survivors=0\n";
    }
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    verify_phase_transition_and_integral_widths();
    ProjSetup S11(11), S12(12);
    verify_nonexceptional_twelve(S11);
    verify_exceptional_twelve(S11, S12);
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "\nALL PairWidthTwelve CHECKS PASSED (" << secs << "s) — m >= 13 CERTIFIED!\n";
    return 0;
}
