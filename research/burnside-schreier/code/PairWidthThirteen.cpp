// PairWidthThirteen.cpp
//
// Exact truncated Magnus verifier over F_5 certifying:
//   1. Degree-10 (Z = 1, mod gamma_11(F)) projective-line support jumps and factor lower
//      bounds for W_1^{-2} W_2 (requiring >= 4 lines containing v, 0 solutions at m <= 9
//      and on 4-line 2-triple + 2-pair m = 10) and for W_1, W_2 (requiring >= 5 lines,
//      0 solutions at m <= 11 on 01234 and on 6-line 6-pair m = 12).
//   2. Unconditional 14-factor lower bound (m >= 14) at degree 11 (mod gamma_12(F)) across
//      the full free group F_2 for ALL 20 nonexceptional pairs W_1^a W_2^b Z
//      (a + 2b != 0 mod 5, arbitrary Z in H = gamma_5(P)):
//        - Degree-5 line independence forces m_k != 1 on all 6 projective lines.
//        - Exhaustive degree-6 check over all 5^6 moment tuples forces
//          mu = (1 + lam, ..., 1 + lam, lam) mod 5.
//        - Slope-translation sigma_1 : (x, y) -> (y x, y) and y-conjugation symmetries of
//          W_1, W_2, and H = gamma_5(P) are verified directly in MagnusMod5(11).
//        - Every 13-factor partition (01234+z, 01234v+z, <=3 horiz+v+z, 0123v without z,
//          and all 5 subcases of 0123v+z including exact degree-8/9/10/11 elimination of
//          (2, 2, 2, 2, 0, 4, 1)) has 0 solutions.
//
// Compile & run (keep assertions enabled; do not pass -DNDEBUG):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror code/PairWidthThirteen.cpp -o /tmp/pair_width_13
//   /tmp/pair_width_13

#ifdef NDEBUG
#error "Do not compile with -DNDEBUG: assertions are active checks."
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>

namespace {

constexpr int RECIP[5] = {0, 1, 3, 2, 4};

bool solve_f5_linear(const std::vector<std::vector<uint8_t>>& cols,
                     const std::vector<uint8_t>& rhs,
                     std::vector<int>& sol) {
    int nv = static_cast<int>(cols.size()), ne = static_cast<int>(rhs.size());
    std::vector<std::vector<uint8_t>> mat;
    for (int i = 0; i < ne; ++i) {
        bool nz = (rhs[i] != 0);
        for (int j = 0; j < nv && !nz; ++j) {
            if (cols[j][i]) nz = true;
        }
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
        for (int j = c; j <= nv; ++j) {
            mat[rt][j] = static_cast<uint8_t>((mat[rt][j] * ip) % 5);
        }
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
    for (int r = rt; r < static_cast<int>(mat.size()); ++r) {
        if (mat[r][nv]) return false;
    }
    sol.assign(nv, 0);
    for (int r = 0; r < rt; ++r) sol[pcol[r]] = mat[r][nv];
    return true;
}

bool solve_f5_all(const std::vector<std::vector<uint8_t>>& cols,
                  const std::vector<uint8_t>& rhs,
                  std::vector<std::vector<int>>& all_sols) {
    int nv = static_cast<int>(cols.size()), ne = static_cast<int>(rhs.size());
    std::vector<std::vector<uint8_t>> mat;
    for (int i = 0; i < ne; ++i) {
        bool nz = (rhs[i] != 0);
        for (int j = 0; j < nv && !nz; ++j) {
            if (cols[j][i]) nz = true;
        }
        if (!nz) continue;
        std::vector<uint8_t> row(nv + 1);
        for (int j = 0; j < nv; ++j) row[j] = cols[j][i];
        row[nv] = rhs[i];
        mat.push_back(std::move(row));
    }
    int rt = 0;
    std::vector<int> pcol;
    std::vector<bool> isp(nv, false);
    for (int c = 0; c < nv && rt < static_cast<int>(mat.size()); ++c) {
        int pr = -1;
        for (int r = rt; r < static_cast<int>(mat.size()); ++r) {
            if (mat[r][c]) { pr = r; break; }
        }
        if (pr < 0) continue;
        std::swap(mat[rt], mat[pr]);
        int ip = RECIP[mat[rt][c]];
        for (int j = c; j <= nv; ++j) {
            mat[rt][j] = static_cast<uint8_t>((mat[rt][j] * ip) % 5);
        }
        for (int r = 0; r < static_cast<int>(mat.size()); ++r) {
            if (r != rt && mat[r][c]) {
                int f = 5 - mat[r][c];
                for (int j = c; j <= nv; ++j) {
                    mat[r][j] = static_cast<uint8_t>((mat[r][j] + f * mat[rt][j]) % 5);
                }
            }
        }
        pcol.push_back(c);
        isp[c] = true;
        ++rt;
    }
    for (int r = rt; r < static_cast<int>(mat.size()); ++r) {
        if (mat[r][nv]) return false;
    }
    std::vector<int> fcol;
    for (int c = 0; c < nv; ++c) {
        if (!isp[c]) fcol.push_back(c);
    }
    int ns = 1;
    for (size_t i = 0; i < fcol.size(); ++i) ns *= 5;
    for (int si = 0; si < ns; ++si) {
        std::vector<int> s(nv, 0);
        int tmp = si;
        for (int fc : fcol) {
            s[fc] = tmp % 5;
            tmp /= 5;
        }
        for (int r = 0; r < rt; ++r) {
            int pc = pcol[r], v = mat[r][nv];
            for (int fc : fcol) v = (v + 5 - (mat[r][fc] * s[fc]) % 5) % 5;
            s[pc] = v;
        }
        all_sols.push_back(std::move(s));
    }
    return true;
}

struct MagnusMod5 {
    int degree, N, M;
    std::vector<int> indices;

    explicit MagnusMod5(int deg) : degree(deg), N(1 << (deg + 1)) {
        for (int i = 32; i < N; ++i) {
            int len = 31 - __builtin_clz(i);
            std::string w(len, '0');
            for (int b = 0; b < len; ++b) {
                if ((i >> (len - 1 - b)) & 1) w[b] = '1';
            }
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
        for (int j = 1; j < N; ++j) {
            if (b[j]) B.emplace_back(j, b[j]);
        }
        for (int i = 1; i < N; ++i) {
            if (!a[i]) continue;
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

    std::vector<uint8_t> cm(const std::vector<uint8_t>& a,
                            const std::vector<uint8_t>& b) const {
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

std::vector<uint8_t> p_add(const std::vector<uint8_t>& a,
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

bool p_nz(const std::vector<uint8_t>& a) {
    for (uint8_t x : a) {
        if (x) return true;
    }
    return false;
}

std::vector<uint8_t> cut_vec(const std::vector<uint8_t>& v, int len) {
    return std::vector<uint8_t>(v.begin(), v.begin() + len);
}

struct Span {
    int M;
    std::vector<std::vector<uint8_t>> rows;
    int rk = 0;

    explicit Span(int m) : M(m), rows(m) {}

    bool insert(std::vector<uint8_t> w) {
        int lim = std::min(M, static_cast<int>(w.size()));
        for (int i = 0; i < lim; ++i) {
            if (!w[i]) continue;
            if (rows[i].empty()) {
                uint8_t c = static_cast<uint8_t>(RECIP[w[i]]);
                for (int j = i; j < lim; ++j) {
                    w[j] = static_cast<uint8_t>((w[j] * c) % 5);
                }
                rows[i] = std::move(w);
                ++rk;
                return true;
            }
            uint8_t c = static_cast<uint8_t>(5 - w[i]);
            for (int j = i; j < lim; ++j) {
                if (rows[i][j]) w[j] = static_cast<uint8_t>((w[j] + c * rows[i][j]) % 5);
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
                for (int j = i; j < lim; ++j) {
                    if (rows[i][j]) {
                        w[j] = static_cast<uint8_t>((w[j] + c * rows[i][j]) % 5);
                    }
                }
            }
        }
        return w;
    }

    bool contains(const std::vector<uint8_t>& v) const {
        return !p_nz(reduce(v));
    }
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
        auto q = y;
        auto r = E.mul(E.mul(E.inv(x), y), x);
        auto p = E.mul(E.mul(E.inv(r), q), r);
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
        auto visit = [&](auto& self,
                         const std::vector<uint8_t>& w,
                         int j,
                         int room,
                         const std::vector<uint8_t>* bp) -> void {
            auto vp = E.project(E.log5(w));
            const std::vector<uint8_t>* nbp = bp;
            std::vector<uint8_t> lb;
            if (match >= 0 && j <= match) {
                lb = std::move(vp);
                nbp = &lb;
            } else {
                vs.push_back(nbp ? p_add(vp, *nbp, -1) : std::move(vp));
            }
            for (int i = std::max(start, j); i < static_cast<int>(letters.size()); ++i) {
                const auto& [c, d] = letters[i];
                if (d > m && d - m <= room) self(self, E.mul(w, c), i, room - (d - m), nbp);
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
        for (auto& rw : s.rows) {
            if (!rw.empty()) out.push_back(std::move(rw));
        }
        return out;
    }
};

struct MultiRoot {
    std::vector<int> alphas;
    std::vector<uint8_t> bv;
};

std::vector<MultiRoot> make_tuples(
    int cnt,
    int mu,
    int k,
    const std::array<std::array<std::vector<uint8_t>, 5>, 6>& col_ka,
    int M) {
    std::vector<MultiRoot> out;
    std::map<std::pair<std::vector<int>, std::vector<uint8_t>>, bool> seen;
    if (cnt == 3) {
        for (int a0 = 0; a0 < 5; ++a0)
        for (int a1 = a0; a1 < 5; ++a1)
        for (int a2 = a1; a2 < 5; ++a2)
        for (int e0 = 1; e0 <= 4; ++e0)
        for (int e1 = 1; e1 <= 4; ++e1) {
            int e2 = (10 - e0 - e1) % 5;
            if (!e2 || (e0 * a0 + e1 * a1 + e2 * a2) % 5 != mu) continue;
            std::vector<int> al = {a0};
            if (a1 != al.back()) al.push_back(a1);
            if (a2 != al.back()) al.push_back(a2);
            auto bv = p_add(p_add(p_add(std::vector<uint8_t>(M, 0), col_ka[k][a0], e0),
                                  col_ka[k][a1], e1),
                            col_ka[k][a2], e2);
            if (seen.emplace(std::make_pair(al, bv), true).second) {
                out.push_back({std::move(al), std::move(bv)});
            }
        }
    } else if (cnt == 4) {
        for (int a0 = 0; a0 < 5; ++a0)
        for (int a1 = a0; a1 < 5; ++a1)
        for (int a2 = a1; a2 < 5; ++a2)
        for (int a3 = a2; a3 < 5; ++a3)
        for (int e0 = 1; e0 <= 4; ++e0)
        for (int e1 = 1; e1 <= 4; ++e1)
        for (int e2 = 1; e2 <= 4; ++e2) {
            int e3 = (15 - e0 - e1 - e2) % 5;
            if (!e3 || (e0 * a0 + e1 * a1 + e2 * a2 + e3 * a3) % 5 != mu) continue;
            std::vector<int> al = {a0};
            if (a1 != al.back()) al.push_back(a1);
            if (a2 != al.back()) al.push_back(a2);
            if (a3 != al.back()) al.push_back(a3);
            auto bv = p_add(p_add(p_add(p_add(std::vector<uint8_t>(M, 0), col_ka[k][a0], e0),
                                        col_ka[k][a1], e1),
                                  col_ka[k][a2], e2),
                            col_ka[k][a3], e3);
            if (seen.emplace(std::make_pair(al, bv), true).second) {
                out.push_back({std::move(al), std::move(bv)});
            }
        }
    }
    return out;
}

void verify_degree10_z1() {
    ProjSetup S10(10);
    const auto& E10 = S10.E;
    assert(E10.M == 246);
    int c5 = E10.cut_len(5), c6 = E10.cut_len(6), c8 = E10.cut_len(8), c9 = E10.cut_len(9);

    assert(p_nz(cut_vec(S10.u, c6)));
    assert(p_nz(cut_vec(S10.v, c6)));
    assert(!p_nz(cut_vec(S10.exc, c8)));
    assert(p_nz(cut_vec(S10.exc, c9)));
    Span H10(E10.M);
    H10.include(S10.extra);
    assert(!H10.contains(S10.exc));

    std::array<std::vector<std::vector<uint8_t>>, 6> line_cols;
    std::array<std::array<std::vector<uint8_t>, 5>, 6> col10;
    std::array<std::array<std::vector<std::vector<uint8_t>>, 5>, 6> m0_10;
    Span sp5(c5);
    for (int k = 0; k < 6; ++k) {
        line_cols[k] = S10.to_basis(S10.make_cols(S10.g_line[k]));
        sp5.insert(cut_vec(E10.project(E10.log5(S10.g_line[k])), c5));
        for (int a = 0; a < 5; ++a) {
            col10[k][a] = E10.project(E10.log5(S10.at_g(k, a)));
            m0_10[k][a] = S10.to_basis(S10.make_cols(S10.at_g(k, a), 1, 1, 0));
        }
    }
    assert(sp5.rk == 6);
    auto z10 = S10.make_cols(S10.D, 2);

    // 1. Exact projective-line support jump for Z = 1 across all 63 nonempty subsets
    for (int with_z : {0, 1}) {
        for (int sz = 1; sz <= 6; ++sz) {
            int c_u = 0, c_v = 0, c_e = 0;
            for (int mask = 1; mask < 64; ++mask) {
                if (__builtin_popcount(mask) != sz) continue;
                Span sp(E10.M);
                if (with_z) sp.include(z10);
                for (int k = 0; k < 6; ++k) {
                    if ((mask >> k) & 1) sp.include(line_cols[k]);
                }
                bool hu = sp.contains(S10.u);
                bool hv = sp.contains(S10.v);
                bool he = sp.contains(S10.exc);
                if (sz == 4 && he) assert((mask & 32) != 0);
                if (sz == 5 && !with_z && (hu || hv)) assert(mask == 31);
                c_u += hu ? 1 : 0;
                c_v += hv ? 1 : 0;
                c_e += he ? 1 : 0;
            }
            if (sz <= 3) {
                assert(c_u == 0 && c_v == 0 && c_e == 0);
            } else if (sz == 4) {
                assert(c_u == 0 && c_v == 0 && c_e == 10);
            } else if (sz == 5) {
                int exp_uv = with_z ? 6 : 1;
                assert(c_u == exp_uv && c_v == exp_uv && c_e == 6);
            } else {
                assert(c_u == 1 && c_v == 1 && c_e == 1);
            }
        }
    }

    // 2. W_1^{-2} W_2 (Z = 1) at degree 10: 4 matched pairs (+ optional D^5) across all 10
    //    vertical-containing 4-line sets, plus 1t+3p (m=9) and 2t+2p (m=10) on {0,1,2,v}.
    int exc_4p = 0, exc_4p_z = 0, exc_9_1t3p = 0, exc_10_2t2p = 0;
    for (int mask = 1; mask < 64; ++mask) {
        if (__builtin_popcount(mask) != 4 || !(mask & 32)) continue;
        std::vector<int> L;
        for (int k = 0; k < 6; ++k) {
            if ((mask >> k) & 1) L.push_back(k);
        }
        for (int a0 = 0; a0 < 5; ++a0) {
            Span s0(E10.M);
            s0.include(m0_10[L[0]][a0]);
            for (int a1 = 0; a1 < 5; ++a1) {
                Span s1 = s0;
                s1.include(m0_10[L[1]][a1]);
                for (int a2 = 0; a2 < 5; ++a2) {
                    Span s2 = s1;
                    s2.include(m0_10[L[2]][a2]);
                    for (int a3 = 0; a3 < 5; ++a3) {
                        Span s3 = s2;
                        s3.include(m0_10[L[3]][a3]);
                        if (s3.contains(S10.exc)) ++exc_4p;
                        s3.include(z10);
                        if (s3.contains(S10.exc)) ++exc_4p_z;
                    }
                }
            }
        }
    }
    assert(exc_4p == 0 && exc_4p_z == 0);

    std::array<std::vector<MultiRoot>, 6> trips0;
    std::array<std::vector<std::vector<uint8_t>>, 6> diff10;
    for (int k = 0; k < 6; ++k) {
        trips0[k] = make_tuples(3, 0, k, col10, E10.M);
        diff10[k] = S10.to_basis(S10.make_cols(S10.g_line[k], 1, 0, 0));
    }
    // Check 1t+3p (m=9) and 2t+2p (m=10) across ALL 10 vertical-containing 4-line sets {i,j,k,v}
    for (int mask = 1; mask < 64; ++mask) {
        if (__builtin_popcount(mask) != 4 || !(mask & 32)) continue;
        std::vector<int> L0;
        for (int k = 0; k < 6; ++k) {
            if ((mask >> k) & 1) L0.push_back(k);
        }
        for (int tpos = 0; tpos < 4; ++tpos) {
            int tk = L0[tpos];
            std::vector<int> P;
            for (int j = 0; j < 4; ++j) {
                if (j != tpos) P.push_back(L0[j]);
            }
            for (int a0 = 0; a0 < 5; ++a0)
            for (int a1 = 0; a1 < 5; ++a1)
            for (int a2 = 0; a2 < 5; ++a2) {
                Span sp(E10.M);
                sp.include(m0_10[P[0]][a0]);
                sp.include(m0_10[P[1]][a1]);
                sp.include(m0_10[P[2]][a2]);
                Span sp_f = sp;
                sp_f.include(line_cols[tk]);
                if (!sp_f.contains(S10.exc)) continue;
                for (const auto& tr : trips0[tk]) {
                    Span sp2 = sp;
                    for (int al : tr.alphas) sp2.include(m0_10[tk][al]);
                    if (sp2.contains(p_add(S10.exc, tr.bv, -1))) ++exc_9_1t3p;
                }
            }
        }
        for (int t0 = 0; t0 < 4; ++t0)
        for (int t1 = t0 + 1; t1 < 4; ++t1) {
            std::vector<int> P;
            for (int j = 0; j < 4; ++j) {
                if (j != t0 && j != t1) P.push_back(L0[j]);
            }
            for (int a0 = 0; a0 < 5; ++a0)
            for (int a1 = 0; a1 < 5; ++a1) {
                Span sp(E10.M);
                sp.include(m0_10[P[0]][a0]);
                sp.include(m0_10[P[1]][a1]);
                Span sp_f = sp;
                sp_f.include(line_cols[L0[t0]]);
                sp_f.include(line_cols[L0[t1]]);
                if (!sp_f.contains(S10.exc)) continue;
                Span sp_td = sp;
                sp_td.include(diff10[L0[t0]]);
                sp_td.include(diff10[L0[t1]]);
                std::vector<std::vector<uint8_t>> tr1_r;
                tr1_r.reserve(trips0[L0[t1]].size());
                for (const auto& tr1 : trips0[L0[t1]]) tr1_r.push_back(sp_td.reduce(tr1.bv));
                for (const auto& tr0 : trips0[L0[t0]]) {
                    auto r0 = p_add(S10.exc, tr0.bv, -1), r0_r = sp_td.reduce(r0);
                    for (size_t i1 = 0; i1 < trips0[L0[t1]].size(); ++i1) {
                        if (p_nz(p_add(r0_r, tr1_r[i1], -1))) continue;
                        const auto& tr1 = trips0[L0[t1]][i1];
                        Span sp2 = sp;
                        for (int al : tr0.alphas) sp2.include(m0_10[L0[t0]][al]);
                        for (int al : tr1.alphas) sp2.include(m0_10[L0[t1]][al]);
                        if (sp2.contains(p_add(r0, tr1.bv, -1))) ++exc_10_2t2p;
                    }
                }
            }
        }
    }
    assert(exc_9_1t3p == 0 && exc_10_2t2p == 0);

    // 3. W_1 and W_2 (Z = 1) at degree 10: V has degree-6 moment 2, so normalize v_norm = 3*V!
    auto v_norm10 = p_add(std::vector<uint8_t>(E10.M, 0), S10.v, 3);
    assert(cut_vec(v_norm10, c6) == cut_vec(S10.u, c6));
    int w1_10_5p = 0, w2_10_5p = 0, w1_11_1t4p = 0, w2_11_1t4p = 0, w1_12_6p = 0, w2_12_6p = 0;
    {
        Span s_rel(E10.M);
        for (int k = 0; k < 5; ++k) s_rel.include(diff10[k]);
        struct Opt { int i, j, m; std::vector<uint8_t> d; };
        std::array<std::vector<Opt>, 5> opts;
        for (int k = 0; k < 5; ++k) {
            for (int i = 0; i < 5; ++i)
            for (int j = 0; j < i; ++j) {
                int m = RECIP[(i - j + 5) % 5];
                auto df = p_add(s_rel.reduce(col10[k][i]), s_rel.reduce(col10[k][j]), -1);
                opts[k].push_back({i, j, m, p_add(std::vector<uint8_t>(E10.M, 0), df, m)});
            }
        }
        std::array<Opt, 5> cur;
        auto dfs = [&](auto& self, int k, const std::vector<uint8_t>& rem, bool w2) -> void {
            if (k == 5) {
                if (p_nz(rem)) return;
                Span sp(E10.M);
                auto wr = w2 ? v_norm10 : S10.u;
                for (int r = 0; r < 5; ++r) {
                    sp.include(m0_10[r][cur[r].i]);
                    sp.include(m0_10[r][cur[r].j]);
                    wr = p_add(wr, p_add(col10[r][cur[r].i], col10[r][cur[r].j], -1), -cur[r].m);
                }
                if (sp.contains(wr)) {
                    if (w2) ++w2_10_5p;
                    else ++w1_10_5p;
                }
                return;
            }
            for (const auto& o : opts[k]) {
                cur[k] = o;
                self(self, k + 1, p_add(rem, o.d, -1), w2);
            }
        };
        dfs(dfs, 0, s_rel.reduce(S10.u), false);
        dfs(dfs, 0, s_rel.reduce(v_norm10), true);
    }
    for (int tk = 0; tk < 5; ++tk) {
        auto trips1 = make_tuples(3, 1, tk, col10, E10.M);
        std::vector<int> P;
        for (int k = 0; k < 5; ++k) {
            if (k != tk) P.push_back(k);
        }
        Span s_rel(E10.M);
        s_rel.include(line_cols[tk]);
        for (int pk : P) s_rel.include(diff10[pk]);
        struct Opt { int i, j, m; std::vector<uint8_t> d; };
        std::array<std::vector<Opt>, 4> opts;
        for (int r = 0; r < 4; ++r) {
            int pk = P[r];
            for (int i = 0; i < 5; ++i)
            for (int j = 0; j < i; ++j) {
                int m = RECIP[(i - j + 5) % 5];
                auto df = p_add(s_rel.reduce(col10[pk][i]), s_rel.reduce(col10[pk][j]), -1);
                opts[r].push_back({i, j, m, p_add(std::vector<uint8_t>(E10.M, 0), df, m)});
            }
        }
        for (bool w2 : {false, true}) {
            const auto& targ = w2 ? v_norm10 : S10.u;
            auto targ_r = s_rel.reduce(targ);
            for (const auto& o0 : opts[0])
            for (const auto& o1 : opts[1])
            for (const auto& o2 : opts[2])
            for (const auto& o3 : opts[3]) {
                auto rem = p_add(p_add(p_add(p_add(targ_r, o0.d, -1), o1.d, -1), o2.d, -1),
                                 o3.d, -1);
                if (p_nz(rem)) continue;
                Span sp(E10.M);
                auto wr = targ;
                const Opt* arr[4] = {&o0, &o1, &o2, &o3};
                for (int r = 0; r < 4; ++r) {
                    int pk = P[r];
                    sp.include(m0_10[pk][arr[r]->i]);
                    sp.include(m0_10[pk][arr[r]->j]);
                    wr = p_add(wr, p_add(col10[pk][arr[r]->i], col10[pk][arr[r]->j], -1),
                               -arr[r]->m);
                }
                for (const auto& tr : trips1) {
                    Span sp2 = sp;
                    for (int al : tr.alphas) sp2.include(m0_10[tk][al]);
                    if (sp2.contains(p_add(wr, tr.bv, -1))) {
                        if (w2) ++w2_11_1t4p;
                        else ++w1_11_1t4p;
                    }
                }
            }
        }
    }
    {
        Span s_rel(E10.M);
        for (int k = 0; k < 6; ++k) s_rel.include(diff10[k]);
        for (int lam = 0; lam < 5; ++lam) {
            std::array<int, 6> mu = {
                (1 + lam) % 5, (1 + lam) % 5, (1 + lam) % 5, (1 + lam) % 5, (1 + lam) % 5, lam
            };
            struct Opt { int i, j, m; std::vector<uint8_t> d; };
            std::array<std::vector<Opt>, 6> opts;
            for (int k = 0; k < 6; ++k) {
                if (mu[k] == 0) {
                    opts[k].push_back({-1, -1, 0, std::vector<uint8_t>(E10.M, 0)});
                } else {
                    for (int i = 0; i < 5; ++i)
                    for (int j = 0; j < i; ++j) {
                        int m = (mu[k] * RECIP[(i - j + 5) % 5]) % 5;
                        auto df = p_add(s_rel.reduce(col10[k][i]),
                                        s_rel.reduce(col10[k][j]), -1);
                        opts[k].push_back({i, j, m,
                                           p_add(std::vector<uint8_t>(E10.M, 0), df, m)});
                    }
                }
            }
            for (bool w2 : {false, true}) {
                const auto& targ = w2 ? v_norm10 : S10.u;
                std::array<Opt, 6> cur;
                auto dfs = [&](auto& self, int k, const std::vector<uint8_t>& rem) -> void {
                    if (k == 6) {
                        if (p_nz(rem)) return;
                        auto rec = [&](auto& s2, int r, Span sp, std::vector<uint8_t> wr) -> void {
                            if (r == 6) {
                                if (sp.contains(wr)) {
                                    if (w2) ++w2_12_6p;
                                    else ++w1_12_6p;
                                }
                                return;
                            }
                            if (cur[r].i >= 0) {
                                sp.include(m0_10[r][cur[r].i]);
                                sp.include(m0_10[r][cur[r].j]);
                                auto df = p_add(col10[r][cur[r].i], col10[r][cur[r].j], -1);
                                s2(s2, r + 1, std::move(sp), p_add(wr, df, -cur[r].m));
                            } else {
                                for (int a = 0; a < 5; ++a) {
                                    Span sp2 = sp;
                                    sp2.include(m0_10[r][a]);
                                    s2(s2, r + 1, std::move(sp2), wr);
                                }
                            }
                        };
                        rec(rec, 0, Span(E10.M), targ);
                        return;
                    }
                    for (const auto& o : opts[k]) {
                        cur[k] = o;
                        self(self, k + 1, p_add(rem, o.d, -1));
                    }
                };
                dfs(dfs, 0, s_rel.reduce(targ));
            }
        }
    }
    assert(w1_10_5p == 0 && w2_10_5p == 0);
    assert(w1_11_1t4p == 0 && w2_11_1t4p == 0);
    assert(w1_12_6p == 0 && w2_12_6p == 0);
    std::cout << "[Part 1: Deg-10 Z=1] Support jumps (1->4 on {i,j,k,v} for W1^-2*W2; "
              << "1->5 for W1,W2) and lower bounds (exc m<=9 & 2t+2p=0; "
              << "W1/W2 5p & 1t+4p on 01234 & 6p on 01234v = 0) CERTIFIED.\n";
}

void verify_degree11_nonexceptional_13() {
    ProjSetup S11(11);
    const auto& E11 = S11.E;
    assert(E11.M == 434);
    int c5 = E11.cut_len(5), c6 = E11.cut_len(6), c7 = E11.cut_len(7), c8 = E11.cut_len(8);
    int c9 = E11.cut_len(9), c10 = E11.cut_len(10), c11 = E11.M;

    Span H_span(c11);
    H_span.include(S11.extra);
    auto z_cols = S11.make_cols(S11.D, 2);

    // 0a. Exact BCH half-bracket root-conjugation absorption, power scaling, and kappa_2(F) z-span
    {
        auto pow_m = [&](std::vector<uint8_t> a, int e) {
            auto r = S11.one;
            for (int i = 0; i < e; ++i) r = E11.mul(r, a);
            return r;
        };
        auto w1 = E11.mul(S11.at_g(1, 2), S11.letters[1].first);
        auto w2 = E11.mul(S11.at_g(5, 3), S11.letters[2].first);
        const std::vector<uint8_t> zeroN(E11.N, 0);
        for (int r = 1; r <= 4; ++r) {
            assert(E11.log5(pow_m(w1, r)) == E11.add(zeroN, E11.log5(w1), r));
        }
        auto w2_5 = pow_m(w2, 5), w2_10 = E11.mul(w2_5, w2_5);
        // Conjugate w1 by w2^{-10}: invhat = w2^{10} w1 w2^{-10}, adding -2 = +3 mod 5 times
        // [delta_1, delta_2] so log1(w1^5 * w2^5 - 1) == log5(invhat) + log5(w2) mod I^12!
        auto invhat = E11.mul(E11.mul(w2_10, w1), E11.inv(w2_10));
        auto diff_hat = E11.add(E11.mul(invhat, E11.inv(w1)), S11.one, -1);
        for (int idx = 1; idx < (1 << 6); ++idx) assert(diff_hat[idx] == 0);
        auto orig5 = E11.mul(pow_m(w1, 5), w2_5);
        assert(E11.log1(E11.add(orig5, S11.one, -1)) == E11.add(E11.log5(invhat), E11.log5(w2)));

        // Also check RHS additivity log1(W1^a W2^b - 1) == a*log1(W1-1) + b*log1(W2-1) mod I^12
        auto lW1 = E11.log1(E11.add(S11.W1, S11.one, -1));
        auto lW2 = E11.log1(E11.add(S11.W2, S11.one, -1));
        for (int a = 0; a < 5; ++a)
        for (int b = 0; b < 5; ++b) {
            auto rhs_ab = E11.mul(pow_m(S11.W1, a), pow_m(S11.W2, b));
            auto log_ab = E11.log1(E11.add(rhs_ab, S11.one, -1));
            assert(log_ab == E11.add(E11.add(zeroN, lW1, a), lW2, b));
        }

        // Check kappa_2(F) = F' * F^5 roots D^a c1^b1 c2^b2 x^{5cx} y^{5cy} lie in Span(z_cols)
        Span sp_z(c11);
        sp_z.include(z_cols);
        for (int a = 0; a < 5; ++a)
        for (int b1 = 0; b1 < 5; ++b1)
        for (int b2 = 0; b2 < 5; ++b2)
        for (int cx = 0; cx < 2; ++cx)
        for (int cy = 0; cy < 2; ++cy) {
            auto z = pow_m(S11.D, a);
            z = E11.mul(z, pow_m(S11.letters[1].first, b1));
            z = E11.mul(z, pow_m(S11.letters[2].first, b2));
            if (cx) z = E11.mul(z, S11.xp[5]);
            if (cy) z = E11.mul(z, S11.yp[5]);
            assert(sp_z.contains(E11.project(E11.log5(z))));
        }
    }

    // 0. Bijection between all 20 nonexceptional (a, b) with a + 2b != 0 mod 5 and (c, t)
    int nonexc_cnt = 0;
    for (int a = 0; a < 5; ++a)
    for (int b = 0; b < 5; ++b) {
        int c = (a + 2 * b) % 5;
        if (c == 0) continue;
        ++nonexc_cnt;
        int t = (RECIP[c] * b) % 5;
        auto lhs = p_add(p_add(std::vector<uint8_t>(c11, 0), S11.u, a), S11.v, b);
        auto rhs = p_add(std::vector<uint8_t>(c11, 0), p_add(S11.u, S11.exc, t), c);
        assert(lhs == rhs);
    }
    assert(nonexc_cnt == 20);

    // 1. Degree-5 independence (rk = 6) and exhaustive degree-6 moment uniqueness mod H
    for (const auto& ex : S11.extra) assert(!p_nz(cut_vec(ex, c6)));
    for (const auto& zc : z_cols) assert(!p_nz(cut_vec(zc, c6)));
    Span sp5(c5);
    std::array<std::vector<uint8_t>, 6> d6_line;
    for (int k = 0; k < 6; ++k) {
        auto b0 = E11.project(E11.log5(S11.at_g(k, 0)));
        auto b1 = E11.project(E11.log5(S11.at_g(k, 1)));
        sp5.insert(cut_vec(b0, c5));
        d6_line[k] = cut_vec(p_add(b1, b0, -1), c6);
        for (int a = 0; a < 5; ++a) {
            auto diff_a = cut_vec(p_add(E11.project(E11.log5(S11.at_g(k, a))), b0, -1), c6);
            assert(diff_a == p_add(std::vector<uint8_t>(c6, 0), d6_line[k], a));
        }
    }
    assert(sp5.rk == 6);
    for (int t = 0; t < 5; ++t) {
        auto targ6 = cut_vec(p_add(S11.u, S11.exc, t), c6);
        int matches = 0;
        for (int code = 0; code < 15625; ++code) {
            int tmp = code;
            std::array<int, 6> mu;
            std::vector<uint8_t> sum6(c6, 0);
            for (int k = 0; k < 6; ++k) {
                mu[k] = tmp % 5;
                tmp /= 5;
                sum6 = p_add(sum6, d6_line[k], mu[k]);
            }
            if (sum6 == targ6) {
                ++matches;
                int lam = mu[5];
                for (int k = 0; k < 5; ++k) assert(mu[k] == (1 + lam) % 5);
            }
        }
        assert(matches == 5);
    }

    // 2. Certify slope-translation sigma_1 : (x, y) -> (y x, y) and y-conjugation symmetries
    {
        auto x1 = E11.mul(S11.y, S11.x), y1 = S11.y;
        auto r1 = E11.mul(E11.mul(E11.inv(x1), y1), x1);
        auto p1 = E11.mul(E11.mul(E11.inv(r1), y1), r1);
        auto W1_s = E11.cm(E11.cm(E11.cm(p1, E11.inv(y1)), y1), p1);
        auto W2_s = E11.cm(E11.mul(E11.mul(p1, y1), p1),
                           E11.mul(E11.mul(E11.inv(y1), p1), E11.inv(y1)));
        assert(W1_s == S11.W1 && W2_s == S11.W2);

        auto W1_y = E11.mul(E11.mul(E11.inv(S11.y), S11.W1), S11.y);
        auto W2_y = E11.mul(E11.mul(E11.inv(S11.y), S11.W2), S11.y);
        assert(H_span.contains(
            p_add(E11.project(E11.log1(E11.add(W1_y, S11.one, -1))), S11.u, -1)));
        assert(H_span.contains(
            p_add(E11.project(E11.log1(E11.add(W2_y, S11.one, -1))), S11.v, -1)));

        auto c_gen = E11.mul(E11.inv(S11.y), p1);
        auto check_y_norm = [&](auto& self, const std::vector<uint8_t>& w, int j, int k) -> void {
            if (j >= 5) {
                auto wy = E11.mul(E11.mul(E11.inv(S11.y), w), S11.y);
                assert(H_span.contains(E11.project(E11.add(wy, S11.one, -1))));
            }
            if (k + 1 <= 11) self(self, E11.cm(w, S11.y), j + 1, k + 1);
            if (k + 3 <= 11) self(self, E11.cm(w, c_gen), j + 1, k + 3);
        };
        check_y_norm(check_y_norm, E11.cm(c_gen, S11.y), 2, 4);
    }

    std::array<std::vector<std::vector<uint8_t>>, 6> full_line, all_diff_line;
    std::array<std::array<std::vector<uint8_t>, 5>, 6> col_ka;
    std::array<std::array<std::vector<std::vector<uint8_t>>, 5>, 6> m0_b;
    for (int k = 0; k < 6; ++k) {
        full_line[k] = S11.to_basis(S11.make_cols(S11.g_line[k]));
        all_diff_line[k] = S11.to_basis(S11.make_cols(S11.g_line[k], 1, 0, 0));
        for (int a = 0; a < 5; ++a) {
            col_ka[k][a] = E11.project(E11.log5(S11.at_g(k, a)));
            m0_b[k][a] = S11.to_basis(S11.make_cols(S11.at_g(k, a), 1, 1, 0));
        }
    }

    std::array<std::array<std::vector<MultiRoot>, 5>, 6> trips, quads;
    for (int k = 0; k < 6; ++k)
    for (int mu = 0; mu < 5; ++mu) {
        trips[k][mu] = make_tuples(3, mu, k, col_ka, c11);
        quads[k][mu] = make_tuples(4, mu, k, col_ka, c11);
    }

    // 3. Case I (all 6 lines active, all lam = 0..4): (2,2,2,2,2,2, <=1z) & (1 triple + 5 pairs)
    int hits_6p_z = 0, hits_6lines_1t5p = 0;
    {
        Span s_rel = H_span;
        s_rel.include(z_cols);
        for (int k = 0; k < 6; ++k) s_rel.include(all_diff_line[k]);
        assert(s_rel.contains(S11.exc));
        for (int lam = 0; lam < 5; ++lam) {
            std::array<int, 6> mu = {
                (1 + lam) % 5, (1 + lam) % 5, (1 + lam) % 5, (1 + lam) % 5, (1 + lam) % 5, lam
            };
            struct Opt { int i, j, m; std::vector<uint8_t> d; };
            std::array<std::vector<Opt>, 6> opts;
            for (int k = 0; k < 6; ++k) {
                if (mu[k] == 0) {
                    opts[k].push_back({-1, -1, 0, std::vector<uint8_t>(c11, 0)});
                } else {
                    for (int i = 0; i < 5; ++i)
                    for (int j = 0; j < i; ++j) {
                        if (k == 0 && j != 0) continue;
                        int m = (mu[k] * RECIP[(i - j + 5) % 5]) % 5;
                        auto df = p_add(s_rel.reduce(col_ka[k][i]),
                                        s_rel.reduce(col_ka[k][j]), -1);
                        opts[k].push_back({i, j, m, p_add(std::vector<uint8_t>(c11, 0), df, m)});
                    }
                }
            }
            std::array<Opt, 6> cur;
            auto dfs = [&](auto& self, int k, const std::vector<uint8_t>& rem) -> void {
                if (k == 6) {
                    if (p_nz(rem)) return;
                    Span hz = H_span;
                    hz.include(z_cols);
                    auto rec = [&](auto& s2, int r, Span sp, std::vector<uint8_t> wr) -> void {
                        if (r == 6) {
                            for (int t = 0; t < 5; ++t) {
                                if (sp.contains(p_add(wr, S11.exc, t))) ++hits_6p_z;
                            }
                            return;
                        }
                        if (cur[r].i >= 0) {
                            sp.include(m0_b[r][cur[r].i]);
                            sp.include(m0_b[r][cur[r].j]);
                            auto df = p_add(col_ka[r][cur[r].i], col_ka[r][cur[r].j], -1);
                            s2(s2, r + 1, std::move(sp), p_add(wr, df, -cur[r].m));
                        } else {
                            int hi_a = (r == 0 ? 1 : 5);
                            for (int a = 0; a < hi_a; ++a) {
                                Span sp2 = sp;
                                sp2.include(m0_b[r][a]);
                                s2(s2, r + 1, std::move(sp2), wr);
                            }
                        }
                    };
                    rec(rec, 0, std::move(hz), S11.u);
                    return;
                }
                for (const auto& o : opts[k]) {
                    cur[k] = o;
                    self(self, k + 1, p_add(rem, o.d, -1));
                }
            };
            dfs(dfs, 0, s_rel.reduce(S11.u));
        }
    }
    for (int tk = 0; tk < 6; ++tk) {
        std::vector<int> P;
        for (int k = 0; k < 6; ++k) {
            if (k != tk) P.push_back(k);
        }
        Span s_rel = H_span;
        s_rel.include(full_line[tk]);
        for (int pk : P) s_rel.include(all_diff_line[pk]);
        assert(s_rel.contains(S11.exc));
        for (int lam = 0; lam < 5; ++lam) {
            std::array<int, 6> mu = {
                (1 + lam) % 5, (1 + lam) % 5, (1 + lam) % 5, (1 + lam) % 5, (1 + lam) % 5, lam
            };
            struct Opt { int i, j, m; std::vector<uint8_t> d; };
            std::array<std::vector<Opt>, 5> opts;
            for (int ri = 0; ri < 5; ++ri) {
                int pk = P[ri];
                if (mu[pk] == 0) {
                    opts[ri].push_back({-1, -1, 0, std::vector<uint8_t>(c11, 0)});
                } else {
                    for (int i = 0; i < 5; ++i)
                    for (int j = 0; j < i; ++j) {
                        int m = (mu[pk] * RECIP[(i - j + 5) % 5]) % 5;
                        auto df = p_add(s_rel.reduce(col_ka[pk][i]),
                                        s_rel.reduce(col_ka[pk][j]), -1);
                        opts[ri].push_back({i, j, m, p_add(std::vector<uint8_t>(c11, 0), df, m)});
                    }
                }
            }
            std::array<Opt, 5> cur;
            std::vector<std::array<Opt, 5>> phits;
            auto dfs = [&](auto& self, int r, const std::vector<uint8_t>& rem) -> void {
                if (r == 5) {
                    if (!p_nz(rem)) phits.push_back(cur);
                    return;
                }
                for (const auto& o : opts[r]) {
                    cur[r] = o;
                    self(self, r + 1, p_add(rem, o.d, -1));
                }
            };
            dfs(dfs, 0, s_rel.reduce(S11.u));
            for (const auto& cfg : phits) {
                auto rec_p = [&](auto& self2, int r, Span sp, std::vector<uint8_t> wr) -> void {
                    if (r == 5) {
                        Span sp_td = sp;
                        sp_td.include(all_diff_line[tk]);
                        auto wr_r = sp_td.reduce(wr), exc_r = sp_td.reduce(S11.exc);
                        for (const auto& tr : trips[tk][mu[tk]]) {
                            auto r_tr = p_add(wr_r, sp_td.reduce(tr.bv), -1);
                            for (int t = 0; t < 5; ++t) {
                                if (!p_nz(p_add(r_tr, exc_r, t))) {
                                    Span sp_ex = sp;
                                    for (int a : tr.alphas) sp_ex.include(m0_b[tk][a]);
                                    if (sp_ex.contains(p_add(p_add(wr, tr.bv, -1), S11.exc, t))) {
                                        ++hits_6lines_1t5p;
                                    }
                                }
                            }
                        }
                        return;
                    }
                    int pk = P[r];
                    if (cfg[r].i >= 0) {
                        sp.include(m0_b[pk][cfg[r].i]);
                        sp.include(m0_b[pk][cfg[r].j]);
                        auto df = p_add(col_ka[pk][cfg[r].i], col_ka[pk][cfg[r].j], -1);
                        self2(self2, r + 1, std::move(sp), p_add(wr, df, -cfg[r].m));
                    } else {
                        int hi_a = (r == 0 && pk < 5 ? 1 : 5);
                        for (int a = 0; a < hi_a; ++a) {
                            Span sp2 = sp;
                            sp2.include(m0_b[pk][a]);
                            self2(self2, r + 1, std::move(sp2), wr);
                        }
                    }
                };
                rec_p(rec_p, 0, H_span, S11.u);
            }
        }
    }
    assert(hits_6p_z == 0 && hits_6lines_1t5p == 0);
    std::cout << "[Part 2A: 01234v+z] 6p+z=" << hits_6p_z
              << " 1t+5p=" << hits_6lines_1t5p << " CERTIFIED.\n";

    // 4. Case II (01234 + z, lam = 0): 4p+1free+z, (3,3,2,2,2)+z, (4,3,2,2,2), (3,3,3,2,2)
    int hits_4p_1free_01234 = 0, hits_33222_z = 0, hits_43222 = 0, hits_33322 = 0;
    for (int fk = 0; fk < 5; ++fk) {
        std::vector<int> P;
        for (int k = 0; k < 5; ++k) {
            if (k != fk) P.push_back(k);
        }
        Span free_fz = H_span;
        free_fz.include(full_line[fk]);
        free_fz.include(z_cols);
        Span s_rel = free_fz;
        for (int pk : P) s_rel.include(all_diff_line[pk]);
        assert(s_rel.contains(S11.exc));
        struct Opt { int i, j, m; std::vector<uint8_t> d; };
        std::array<std::vector<Opt>, 4> opts;
        for (int r = 0; r < 4; ++r) {
            int pk = P[r];
            for (int i = 0; i < 5; ++i)
            for (int j = 0; j < i; ++j) {
                int m = RECIP[(i - j + 5) % 5];
                auto df = p_add(s_rel.reduce(col_ka[pk][i]), s_rel.reduce(col_ka[pk][j]), -1);
                opts[r].push_back({i, j, m, p_add(std::vector<uint8_t>(c11, 0), df, m)});
            }
        }
        for (const auto& o0 : opts[0])
        for (const auto& o1 : opts[1])
        for (const auto& o2 : opts[2])
        for (const auto& o3 : opts[3]) {
            auto rem = p_add(p_add(p_add(p_add(s_rel.reduce(S11.u), o0.d, -1), o1.d, -1),
                                   o2.d, -1),
                             o3.d, -1);
            if (p_nz(rem)) continue;
            Span sp = free_fz;
            auto wr = S11.u;
            const Opt* arr[4] = {&o0, &o1, &o2, &o3};
            for (int r = 0; r < 4; ++r) {
                int pk = P[r];
                sp.include(m0_b[pk][arr[r]->i]);
                sp.include(m0_b[pk][arr[r]->j]);
                wr = p_add(wr, p_add(col_ka[pk][arr[r]->i], col_ka[pk][arr[r]->j], -1),
                           -arr[r]->m);
            }
            for (int t = 0; t < 5; ++t) {
                if (sp.contains(p_add(wr, S11.exc, t))) ++hits_4p_1free_01234;
            }
        }
    }
    for (int t0 = 0; t0 < 5; ++t0)
    for (int t1 = 0; t1 < 5; ++t1) {
        if (t1 == t0) continue;
        std::vector<int> P;
        for (int k = 0; k < 5; ++k) {
            if (k != t0 && k != t1) P.push_back(k);
        }
        Span free_tz = H_span;
        free_tz.include(full_line[t0]);
        free_tz.include(full_line[t1]);
        free_tz.include(z_cols);
        Span s_rel = free_tz;
        for (int pk : P) s_rel.include(all_diff_line[pk]);
        assert(s_rel.contains(S11.exc));
        struct Opt { int i, j, m; std::vector<uint8_t> d; };
        std::array<std::vector<Opt>, 3> opts;
        for (int ri = 0; ri < 3; ++ri) {
            int pk = P[ri];
            for (int i = 0; i < 5; ++i)
            for (int j = 0; j < i; ++j) {
                int m = RECIP[(i - j + 5) % 5];
                auto df = p_add(s_rel.reduce(col_ka[pk][i]), s_rel.reduce(col_ka[pk][j]), -1);
                opts[ri].push_back({i, j, m, p_add(std::vector<uint8_t>(c11, 0), df, m)});
            }
        }
        for (const auto& o0 : opts[0])
        for (const auto& o1 : opts[1])
        for (const auto& o2 : opts[2]) {
            auto rem = p_add(p_add(p_add(s_rel.reduce(S11.u), o0.d, -1), o1.d, -1), o2.d, -1);
            if (p_nz(rem)) continue;
            Span sp_p = free_tz;
            auto wr = S11.u;
            const Opt* arr[3] = {&o0, &o1, &o2};
            for (int ri = 0; ri < 3; ++ri) {
                int pk = P[ri];
                sp_p.include(m0_b[pk][arr[ri]->i]);
                sp_p.include(m0_b[pk][arr[ri]->j]);
                wr = p_add(wr, p_add(col_ka[pk][arr[ri]->i], col_ka[pk][arr[ri]->j], -1),
                           -arr[ri]->m);
            }
            bool ok_any = false;
            for (int t = 0; t < 5; ++t) {
                if (sp_p.contains(p_add(wr, S11.exc, t))) ok_any = true;
            }
            if (!ok_any) continue;
            Span sp_base = H_span;
            for (int ri = 0; ri < 3; ++ri) {
                int pk = P[ri];
                sp_base.include(m0_b[pk][arr[ri]->i]);
                sp_base.include(m0_b[pk][arr[ri]->j]);
            }
            if (t0 < t1) {
                Span sp_tdz = sp_base;
                sp_tdz.include(z_cols);
                sp_tdz.include(all_diff_line[t0]);
                sp_tdz.include(all_diff_line[t1]);
                auto exc_r = sp_tdz.reduce(S11.exc);
                std::vector<std::vector<uint8_t>> tr1_rz;
                tr1_rz.reserve(trips[t1][1].size());
                for (const auto& tr1 : trips[t1][1]) tr1_rz.push_back(sp_tdz.reduce(tr1.bv));
                for (const auto& tr0 : trips[t0][1]) {
                    auto r0 = p_add(wr, tr0.bv, -1), r0_r = sp_tdz.reduce(r0);
                    for (size_t i1 = 0; i1 < trips[t1][1].size(); ++i1) {
                        const auto& tr1 = trips[t1][1][i1];
                        auto r01_r = p_add(r0_r, tr1_rz[i1], -1);
                        for (int t = 0; t < 5; ++t) {
                            if (!p_nz(p_add(r01_r, exc_r, t))) {
                                Span sp_ex = sp_base;
                                sp_ex.include(z_cols);
                                for (int a : tr0.alphas) sp_ex.include(m0_b[t0][a]);
                                for (int a : tr1.alphas) sp_ex.include(m0_b[t1][a]);
                                if (sp_ex.contains(
                                        p_add(p_add(r0, tr1.bv, -1), S11.exc, t))) {
                                    ++hits_33222_z;
                                }
                            }
                        }
                    }
                }
            }
            Span sp_qd = sp_base;
            sp_qd.include(all_diff_line[t0]);
            sp_qd.include(all_diff_line[t1]);
            auto exc_r = sp_qd.reduce(S11.exc);
            std::vector<std::vector<uint8_t>> tr1_rq;
            tr1_rq.reserve(trips[t1][1].size());
            for (const auto& tr1 : trips[t1][1]) tr1_rq.push_back(sp_qd.reduce(tr1.bv));
            for (const auto& q0 : quads[t0][1]) {
                auto r0 = p_add(wr, q0.bv, -1), r0_r = sp_qd.reduce(r0);
                for (size_t i1 = 0; i1 < trips[t1][1].size(); ++i1) {
                    const auto& tr1 = trips[t1][1][i1];
                    auto r01_r = p_add(r0_r, tr1_rq[i1], -1);
                    for (int t = 0; t < 5; ++t) {
                        if (!p_nz(p_add(r01_r, exc_r, t))) {
                            Span sp_ex = sp_base;
                            for (int a : q0.alphas) sp_ex.include(m0_b[t0][a]);
                            for (int a : tr1.alphas) sp_ex.include(m0_b[t1][a]);
                            if (sp_ex.contains(p_add(p_add(r0, tr1.bv, -1), S11.exc, t))) {
                                ++hits_43222;
                            }
                        }
                    }
                }
            }
        }
    }
    for (int p0 = 0; p0 < 5; ++p0)
    for (int p1 = p0 + 1; p1 < 5; ++p1) {
        std::vector<int> T;
        for (int k = 0; k < 5; ++k) {
            if (k != p0 && k != p1) T.push_back(k);
        }
        Span s_rel = H_span;
        for (int tk : T) s_rel.include(full_line[tk]);
        s_rel.include(all_diff_line[p0]);
        s_rel.include(all_diff_line[p1]);
        assert(s_rel.contains(S11.exc));
        struct Opt { int i, j, m; std::vector<uint8_t> d; };
        std::array<std::vector<Opt>, 2> opts;
        int P[2] = {p0, p1};
        for (int ri = 0; ri < 2; ++ri) {
            int pk = P[ri];
            for (int i = 0; i < 5; ++i)
            for (int j = 0; j < i; ++j) {
                int m = RECIP[(i - j + 5) % 5];
                auto df = p_add(s_rel.reduce(col_ka[pk][i]), s_rel.reduce(col_ka[pk][j]), -1);
                opts[ri].push_back({i, j, m, p_add(std::vector<uint8_t>(c11, 0), df, m)});
            }
        }
        for (const auto& o0 : opts[0])
        for (const auto& o1 : opts[1]) {
            auto rem2 = p_add(p_add(s_rel.reduce(S11.u), o0.d, -1), o1.d, -1);
            if (p_nz(rem2)) continue;
            Span sp_base = H_span;
            sp_base.include(m0_b[p0][o0.i]);
            sp_base.include(m0_b[p0][o0.j]);
            sp_base.include(m0_b[p1][o1.i]);
            sp_base.include(m0_b[p1][o1.j]);
            auto wr = p_add(
                p_add(S11.u, p_add(col_ka[p0][o0.i], col_ka[p0][o0.j], -1), -o0.m),
                p_add(col_ka[p1][o1.i], col_ka[p1][o1.j], -1), -o1.m);
            Span sp_td = sp_base;
            for (int tk : T) sp_td.include(all_diff_line[tk]);
            std::vector<int> fcoords;
            for (int i = 0; i < c11; ++i) {
                if (sp_td.rows[i].empty()) fcoords.push_back(i);
            }
            auto comp = [&](const std::vector<uint8_t>& vr) {
                std::vector<uint8_t> c(fcoords.size());
                for (size_t i = 0; i < fcoords.size(); ++i) c[i] = vr[fcoords[i]];
                return c;
            };
            std::map<std::vector<uint8_t>, std::vector<std::pair<int, int>>> lmap;
            std::vector<std::vector<uint8_t>> t0_r(trips[T[0]][1].size());
            std::vector<std::vector<uint8_t>> t1_r(trips[T[1]][1].size());
            std::vector<std::vector<uint8_t>> t2_r(trips[T[2]][1].size());
            for (size_t i = 0; i < t0_r.size(); ++i) {
                t0_r[i] = comp(sp_td.reduce(trips[T[0]][1][i].bv));
            }
            for (size_t i = 0; i < t1_r.size(); ++i) {
                t1_r[i] = comp(sp_td.reduce(trips[T[1]][1][i].bv));
            }
            for (size_t i = 0; i < t2_r.size(); ++i) {
                t2_r[i] = comp(sp_td.reduce(trips[T[2]][1][i].bv));
            }
            for (size_t i0 = 0; i0 < t0_r.size(); ++i0)
            for (size_t i1 = 0; i1 < t1_r.size(); ++i1) {
                lmap[p_add(t0_r[i0], t1_r[i1], 1)].emplace_back(
                    static_cast<int>(i0), static_cast<int>(i1));
            }
            auto wr_c = comp(sp_td.reduce(wr)), exc_c = comp(sp_td.reduce(S11.exc));
            for (size_t i2 = 0; i2 < t2_r.size(); ++i2) {
                auto base_c = p_add(wr_c, t2_r[i2], -1);
                for (int t = 0; t < 5; ++t) {
                    auto it = lmap.find(p_add(base_c, exc_c, t));
                    if (it == lmap.end()) continue;
                    for (auto [i0, i1] : it->second) {
                        Span sp_ex = sp_base;
                        for (int a : trips[T[0]][1][i0].alphas) sp_ex.include(m0_b[T[0]][a]);
                        for (int a : trips[T[1]][1][i1].alphas) sp_ex.include(m0_b[T[1]][a]);
                        for (int a : trips[T[2]][1][i2].alphas) sp_ex.include(m0_b[T[2]][a]);
                        auto rem_ex = p_add(p_add(p_add(wr, trips[T[0]][1][i0].bv, -1),
                                                  trips[T[1]][1][i1].bv, -1),
                                            trips[T[2]][1][i2].bv, -1);
                        if (sp_ex.contains(p_add(rem_ex, S11.exc, t))) ++hits_33322;
                    }
                }
            }
        }
    }
    assert(hits_4p_1free_01234 == 0 && hits_33222_z == 0);
    assert(hits_43222 == 0 && hits_33322 == 0);
    std::cout << "[Part 2B: 01234+z] 4p+1free+z=" << hits_4p_1free_01234
              << " 33222+z=" << hits_33222_z << " 43222=" << hits_43222
              << " 33322=" << hits_33322 << " CERTIFIED.\n";

    // 5. Case III (lam = 4): <=3 horiz+v+z, 0123v without z, and subcases 1..4 of 0123v+z
    int h_3hvz = 0, h_0123v_noz = 0, h_1freeh_0123v = 0, h_2t_h = 0, h_1tv_4ph_z = 0, h_t_hv = 0;
    for (int mask = 0; mask < 32; ++mask) {
        if (__builtin_popcount(mask) != 3) continue;
        Span sp = H_span;
        sp.include(z_cols);
        sp.include(full_line[5]);
        for (int k = 0; k < 5; ++k) {
            if ((mask >> k) & 1) sp.include(full_line[k]);
        }
        for (int t = 0; t < 5; ++t) {
            if (sp.contains(p_add(S11.u, S11.exc, t))) ++h_3hvz;
        }
    }
    {
        Span sp = H_span;
        for (int k : {0, 1, 2, 3, 5}) sp.include(full_line[k]);
        for (int t = 0; t < 5; ++t) {
            if (sp.contains(p_add(S11.u, S11.exc, t))) ++h_0123v_noz;
        }
    }
    for (int fk = 0; fk < 4; ++fk) {
        std::vector<int> P;
        for (int k = 0; k < 4; ++k) {
            if (k != fk) P.push_back(k);
        }
        Span sp_fk = H_span;
        sp_fk.include(z_cols);
        sp_fk.include(full_line[fk]);
        for (int iv = 0; iv < 5; ++iv)
        for (int jv = 0; jv < iv; ++jv) {
            int mv = (4 * RECIP[(iv - jv + 5) % 5]) % 5;
            auto wr_v = p_add(S11.u, p_add(col_ka[5][iv], col_ka[5][jv], -1), -mv);
            Span sp_v = sp_fk;
            sp_v.include(m0_b[5][iv]);
            sp_v.include(m0_b[5][jv]);
            for (int a0 = 0; a0 < 5; ++a0) {
                Span sp0 = sp_v;
                sp0.include(m0_b[P[0]][a0]);
                for (int a1 = 0; a1 < 5; ++a1) {
                    Span sp1 = sp0;
                    sp1.include(m0_b[P[1]][a1]);
                    for (int a2 = 0; a2 < 5; ++a2) {
                        Span sp2 = sp1;
                        sp2.include(m0_b[P[2]][a2]);
                        for (int t = 0; t < 5; ++t) {
                            if (sp2.contains(p_add(wr_v, S11.exc, t))) ++h_1freeh_0123v;
                        }
                    }
                }
            }
        }
    }
    for (int t0 = 0; t0 < 4; ++t0)
    for (int t1 = t0 + 1; t1 < 4; ++t1) {
        std::vector<int> P;
        for (int k = 0; k < 4; ++k) {
            if (k != t0 && k != t1) P.push_back(k);
        }
        Span sp_fbase = H_span;
        sp_fbase.include(z_cols);
        sp_fbase.include(full_line[t0]);
        sp_fbase.include(full_line[t1]);
        for (int iv = 0; iv < 5; ++iv)
        for (int jv = 0; jv < iv; ++jv) {
            int mv = (4 * RECIP[(iv - jv + 5) % 5]) % 5;
            auto wr_v = p_add(S11.u, p_add(col_ka[5][iv], col_ka[5][jv], -1), -mv);
            Span sp_fv = sp_fbase;
            sp_fv.include(m0_b[5][iv]);
            sp_fv.include(m0_b[5][jv]);
            for (int ap0 = 0; ap0 < 5; ++ap0) {
                Span sp_fp0 = sp_fv;
                sp_fp0.include(m0_b[P[0]][ap0]);
                for (int ap1 = 0; ap1 < 5; ++ap1) {
                    Span sp_f = sp_fp0;
                    sp_f.include(m0_b[P[1]][ap1]);
                    bool any = false;
                    for (int t = 0; t < 5; ++t) {
                        if (sp_f.contains(p_add(wr_v, S11.exc, t))) any = true;
                    }
                    if (!any) continue;
                    Span sp_b = H_span;
                    sp_b.include(z_cols);
                    sp_b.include(m0_b[5][iv]);
                    sp_b.include(m0_b[5][jv]);
                    sp_b.include(m0_b[P[0]][ap0]);
                    sp_b.include(m0_b[P[1]][ap1]);
                    Span sp_td = sp_b;
                    sp_td.include(all_diff_line[t0]);
                    sp_td.include(all_diff_line[t1]);
                    auto exc_r = sp_td.reduce(S11.exc);
                    for (const auto& tr0 : trips[t0][0]) {
                        auto r0 = p_add(wr_v, tr0.bv, -1), r0_r = sp_td.reduce(r0);
                        for (const auto& tr1 : trips[t1][0]) {
                            auto r01_r = p_add(r0_r, sp_td.reduce(tr1.bv), -1);
                            for (int t = 0; t < 5; ++t) {
                                if (!p_nz(p_add(r01_r, exc_r, t))) {
                                    Span sp_ex = sp_b;
                                    for (int a : tr0.alphas) sp_ex.include(m0_b[t0][a]);
                                    for (int a : tr1.alphas) sp_ex.include(m0_b[t1][a]);
                                    if (sp_ex.contains(
                                            p_add(p_add(r0, tr1.bv, -1), S11.exc, t))) {
                                        ++h_2t_h;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for (int a0 = 0; a0 < 1; ++a0)
    for (int a1 = 0; a1 < 5; ++a1)
    for (int a2 = 0; a2 < 5; ++a2)
    for (int a3 = 0; a3 < 5; ++a3) {
        Span sp_b = H_span;
        sp_b.include(z_cols);
        sp_b.include(m0_b[0][a0]);
        sp_b.include(m0_b[1][a1]);
        sp_b.include(m0_b[2][a2]);
        sp_b.include(m0_b[3][a3]);
        for (const auto& trv : trips[5][4]) {
            Span sp = sp_b;
            for (int al : trv.alphas) sp.include(m0_b[5][al]);
            auto rem = p_add(S11.u, trv.bv, -1);
            for (int t = 0; t < 5; ++t) {
                if (sp.contains(p_add(rem, S11.exc, t))) ++h_1tv_4ph_z;
            }
        }
    }
    for (int th = 0; th < 4; ++th) {
        std::vector<int> P;
        for (int k = 0; k < 4; ++k) {
            if (k != th) P.push_back(k);
        }
        Span sp_fbase = H_span;
        sp_fbase.include(z_cols);
        sp_fbase.include(full_line[th]);
        sp_fbase.include(full_line[5]);
        for (int a0 = 0; a0 < 5; ++a0) {
            Span s0 = sp_fbase;
            s0.include(m0_b[P[0]][a0]);
            for (int a1 = 0; a1 < 5; ++a1) {
                Span s1 = s0;
                s1.include(m0_b[P[1]][a1]);
                for (int a2 = 0; a2 < 5; ++a2) {
                    Span sp_f = s1;
                    sp_f.include(m0_b[P[2]][a2]);
                    bool any = false;
                    for (int t = 0; t < 5; ++t) {
                        if (sp_f.contains(p_add(S11.u, S11.exc, t))) any = true;
                    }
                    if (!any) continue;
                    Span sp_b = H_span;
                    sp_b.include(z_cols);
                    sp_b.include(m0_b[P[0]][a0]);
                    sp_b.include(m0_b[P[1]][a1]);
                    sp_b.include(m0_b[P[2]][a2]);
                    Span sp_td = sp_b;
                    sp_td.include(all_diff_line[th]);
                    sp_td.include(all_diff_line[5]);
                    auto exc_r = sp_td.reduce(S11.exc);
                    for (const auto& trh : trips[th][0]) {
                        auto r0 = p_add(S11.u, trh.bv, -1), r0_r = sp_td.reduce(r0);
                        for (const auto& trv : trips[5][4]) {
                            auto r01_r = p_add(r0_r, sp_td.reduce(trv.bv), -1);
                            for (int t = 0; t < 5; ++t) {
                                if (!p_nz(p_add(r01_r, exc_r, t))) {
                                    Span sp_ex = sp_b;
                                    for (int a : trh.alphas) sp_ex.include(m0_b[th][a]);
                                    for (int a : trv.alphas) sp_ex.include(m0_b[5][a]);
                                    if (sp_ex.contains(
                                            p_add(p_add(r0, trv.bv, -1), S11.exc, t))) {
                                        ++h_t_hv;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert(h_3hvz == 0 && h_0123v_noz == 0 && h_1freeh_0123v == 0);
    assert(h_2t_h == 0 && h_1tv_4ph_z == 0 && h_t_hv == 0);
    std::cout << "[Part 2C: 0123v+z linear/triple] <=3h+v+z=" << h_3hvz
              << " no_z=" << h_0123v_noz << " 1free_h+3ph+1pv+z=" << h_1freeh_0123v
              << " 332202z=" << h_2t_h << " 222203z=" << h_1tv_4ph_z
              << " 322203z=" << h_t_hv << " CERTIFIED.\n";

    // 6. Case III subcase 5: exact degree-8/9/10/11 elimination of (2, 2, 2, 2, 0, 4, 1)
    using BasisVec = std::vector<std::vector<uint8_t>>;
    std::array<std::array<BasisVec, 5>, 6> m2_11, m6_11;
    std::array<std::array<std::array<std::array<std::vector<uint8_t>, 5>, 5>, 5>, 6> cub11;
    std::array<std::array<std::array<std::vector<uint8_t>, 3>, 5>, 6> q_lin;
    std::array<std::array<std::array<std::array<std::vector<uint8_t>, 2>, 3>, 5>, 6> q_bil;
    const int QIDX[3] = {3, 4, 6};

    for (int k : {0, 1, 2, 3, 5})
    for (int a = 0; a < 5; ++a) {
        auto ga = S11.at_g(k, a);
        m2_11[k][a] = S11.to_basis(S11.make_cols(ga, 1, 1, 2));
        m6_11[k][a] = S11.to_basis(S11.make_cols(ga, 1, 1, 6));
        auto base0 = col_ka[k][a];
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
    }

    // Certify degree-7 horizontal cubic matching on 0123v+z and letters[5] == letters[4] mod d>=5:
    // At degree 7, U, V, z_cols, and full_line[5] lie in sp7_v, while the 8 horizontal cubic
    // directions on lines 0..3 are 8-dimensionally linearly independent modulo sp7_v!
    {
        Span sp7_v(c7);
        for (const auto& ex : S11.extra) sp7_v.insert(cut_vec(ex, c7));
        for (const auto& zc : z_cols) sp7_v.insert(cut_vec(zc, c7));
        for (const auto& vc : full_line[5]) sp7_v.insert(cut_vec(vc, c7));
        assert(sp7_v.contains(cut_vec(S11.u, c7)) && sp7_v.contains(cut_vec(S11.v, c7)));
        Span sp7_all = sp7_v;
        for (int k = 0; k < 4; ++k) {
            auto d1_0 = cut_vec(p_add(cub11[k][0][1][0], cub11[k][0][0][0], -1), c7);
            auto d2_0 = cut_vec(p_add(cub11[k][0][0][1], cub11[k][0][0][0], -1), c7);
            for (int a = 1; a < 5; ++a) {
                assert(cut_vec(p_add(cub11[k][a][1][0], cub11[k][a][0][0], -1), c7) == d1_0);
                assert(cut_vec(p_add(cub11[k][a][0][1], cub11[k][a][0][0], -1), c7) == d2_0);
            }
            assert(sp7_all.insert(d1_0));
            assert(sp7_all.insert(d2_0));
        }
        assert(sp7_all.rk == sp7_v.rk + 8);

        // Also verify letters[5] = [[D, y], x] differs from letters[4] = [[D, x], y] only by d>=5
        auto diff54 = E11.add(E11.mul(S11.letters[5].first, E11.inv(S11.letters[4].first)),
                              S11.one, -1);
        for (int idx = 1; idx < (1 << 5); ++idx) assert(diff54[idx] == 0);
    }

    std::vector<int> high_idx;
    for (int i = 0; i < static_cast<int>(S11.letters.size()); ++i) {
        if (S11.letters[i].second >= 5) high_idx.push_back(i);
    }
    std::array<std::array<std::array<BasisVec, 5>, 5>, 5> fc_v;
    auto get_fc_v = [&](int a, int b1, int b2) -> const BasisVec& {
        auto& sl = fc_v[a][b1][b2];
        if (sl.empty()) {
            auto w = S11.at_g(5, a);
            for (int i = 0; i < b1; ++i) w = E11.mul(w, S11.letters[1].first);
            for (int i = 0; i < b2; ++i) w = E11.mul(w, S11.letters[2].first);
            sl = S11.to_basis(S11.make_cols(w, 1, 3, 0));
        }
        return sl;
    };

    struct QV { std::array<int, 4> b, e; };
    std::vector<QV> qvs;
    for (int b0 = 0; b0 < 5; ++b0)
    for (int b1 = b0; b1 < 5; ++b1)
    for (int b2 = b1; b2 < 5; ++b2)
    for (int b3 = b2; b3 < 5; ++b3)
    for (int e0 = 1; e0 <= 4; ++e0)
    for (int e1 = 1; e1 <= 4; ++e1)
    for (int e2 = 1; e2 <= 4; ++e2) {
        int e3 = (15 - e0 - e1 - e2) % 5;
        if (!e3 || (e0 * b0 + e1 * b1 + e2 * b2 + e3 * b3) % 5 != 4) continue;
        qvs.push_back({{b0, b1, b2, b3}, {e0, e1, e2, e3}});
    }

    Span base_vz = H_span;
    base_vz.include(full_line[5]);
    base_vz.include(z_cols);

    int c8_feas = 0, c9_feas = 0, c10_bil_feas = 0, deg11_any_z = 0;
    for (int a1 = 0; a1 < 5; ++a1)
    for (int a2 = 0; a2 < 5; ++a2)
    for (int a3 = 0; a3 < 5; ++a3) {
        int as[4] = {0, a1, a2, a3};
        Span chk = base_vz;
        for (int k = 0; k < 4; ++k) chk.include(m2_11[k][as[k]]);
        bool any_t = false;
        for (int t = 0; t < 5; ++t) {
            if (chk.contains(p_add(S11.u, S11.exc, t))) any_t = true;
        }
        if (!any_t) continue;

        Span Q8_base(c8), sp_m0_base(c11), s9_base(c9), s10_base(c10);
        for (const auto& ex : S11.extra) {
            Q8_base.insert(cut_vec(ex, c8));
            sp_m0_base.insert(ex);
            s9_base.insert(cut_vec(ex, c9));
            s10_base.insert(cut_vec(ex, c10));
        }
        sp_m0_base.include(z_cols);
        s10_base.insert(cut_vec(z_cols[0], c10));
        for (int k = 0; k < 4; ++k) {
            sp_m0_base.include(m2_11[k][as[k]]);
            for (const auto& vq : m2_11[k][as[k]]) Q8_base.insert(cut_vec(vq, c8));
            for (const auto& vq : m6_11[k][as[k]]) {
                s9_base.insert(cut_vec(vq, c9));
                s10_base.insert(cut_vec(vq, c10));
            }
        }

        for (const auto& qv : qvs) {
            Span sp_qv = sp_m0_base;
            std::vector<uint8_t> bv0(c11, 0);
            for (int r = 0; r < 4; ++r) {
                sp_qv.include(m0_b[5][qv.b[r]]);
                bv0 = p_add(bv0, cub11[5][qv.b[r]][0][0], qv.e[r]);
            }
            bool qv_ok = false;
            for (int t = 0; t < 5; ++t) {
                if (sp_qv.contains(p_add(p_add(S11.u, S11.exc, t), bv0, -1))) qv_ok = true;
            }
            if (!qv_ok) continue;

            Span s9 = s9_base;
            for (int r = 0; r < 4; ++r) {
                for (const auto& vc : get_fc_v(qv.b[r], 0, 0)) s9.insert(cut_vec(vc, c9));
            }
            std::vector<std::vector<uint8_t>> q9c(12);
            for (int k = 0; k < 4; ++k)
            for (int ri = 0; ri < 3; ++ri) {
                q9c[3 * k + ri] = s9.reduce(cut_vec(q_lin[k][as[k]][ri], c9));
            }
            Span s9_plus_q9 = s9;
            s9_plus_q9.include(q9c);

            Span Q8 = Q8_base;
            for (int r = 0; r < 4; ++r) {
                for (const auto& vq : m2_11[5][qv.b[r]]) Q8.insert(cut_vec(vq, c8));
            }
            std::vector<std::vector<uint8_t>> cub8_v(8);
            for (int r = 0; r < 4; ++r) {
                int br = qv.b[r], er = qv.e[r];
                auto d10 = p_add(cub11[5][br][1][0], cub11[5][br][0][0], -1);
                auto d01 = p_add(cub11[5][br][0][1], cub11[5][br][0][0], -1);
                cub8_v[2 * r] =
                    Q8.reduce(cut_vec(p_add(std::vector<uint8_t>(c11, 0), d10, er), c8));
                cub8_v[2 * r + 1] =
                    Q8.reduce(cut_vec(p_add(std::vector<uint8_t>(c11, 0), d01, er), c8));
            }

            for (int t = 0; t < 5; ++t) {
                auto targ = p_add(S11.u, S11.exc, t);
                std::vector<std::vector<int>> sols8;
                if (!solve_f5_all(cub8_v, Q8.reduce(cut_vec(p_add(targ, bv0, -1), c8)), sols8)) {
                    continue;
                }
                ++c8_feas;

                for (const auto& bv_cub : sols8) {
                    auto tr = targ;
                    for (int r = 0; r < 4; ++r) {
                        tr = p_add(tr,
                                   cub11[5][qv.b[r]][bv_cub[2 * r]][bv_cub[2 * r + 1]],
                                   -qv.e[r]);
                    }
                    if (!s9_plus_q9.contains(cut_vec(tr, c9))) continue;
                    std::vector<std::vector<int>> sols9;
                    assert(solve_f5_all(q9c, s9.reduce(cut_vec(tr, c9)), sols9));
                    ++c9_feas;

                    Span s10 = s10_base;
                    for (int r = 0; r < 4; ++r) {
                        for (const auto& vc : get_fc_v(qv.b[r], bv_cub[2 * r], bv_cub[2 * r + 1])) {
                            s10.insert(cut_vec(vc, c10));
                        }
                    }

                    for (const auto& dg : sols9) {
                        auto r10 = cut_vec(tr, c10);
                        std::vector<std::vector<uint8_t>> b10c(8, std::vector<uint8_t>(c10, 0));
                        for (int k = 0; k < 4; ++k) {
                            for (int ri = 0; ri < 3; ++ri) {
                                int gv = dg[3 * k + ri];
                                if (!gv) continue;
                                r10 = p_add(r10, cut_vec(q_lin[k][as[k]][ri], c10), -gv);
                                b10c[2 * k] = p_add(b10c[2 * k],
                                                    cut_vec(q_bil[k][as[k]][ri][0], c10), gv);
                                b10c[2 * k + 1] = p_add(b10c[2 * k + 1],
                                                        cut_vec(q_bil[k][as[k]][ri][1], c10), gv);
                            }
                            b10c[2 * k] = s10.reduce(b10c[2 * k]);
                            b10c[2 * k + 1] = s10.reduce(b10c[2 * k + 1]);
                        }
                        r10 = s10.reduce(r10);
                        std::vector<int> sol10;
                        if (!solve_f5_linear(b10c, r10, sol10)) continue;
                        ++c10_bil_feas;

                        assert(as[0] == 0 && as[1] == 4 && as[2] == 3 && as[3] == 2);
                        assert((qv.b == std::array<int, 4>{1, 2, 3, 4}));
                        assert((qv.e == std::array<int, 4>{1, 3, 2, 4}));
                        assert(t == 3);
                        for (int j = 0; j < 12; ++j) assert(dg[j] == 0);
                        std::array<std::vector<uint8_t>, 4> wv_cub;
                        for (int ri = 0; ri < 4; ++ri) {
                            auto w = S11.at_g(5, qv.b[ri]);
                            for (int i = 0; i < bv_cub[2 * ri]; ++i) {
                                w = E11.mul(w, S11.letters[1].first);
                            }
                            for (int i = 0; i < bv_cub[2 * ri + 1]; ++i) {
                                w = E11.mul(w, S11.letters[2].first);
                            }
                            wv_cub[ri] = w;
                        }
                        Span sp10_high(c10), sp11_anyz(c11);
                        for (const auto& ev : S11.extra) {
                            sp10_high.insert(cut_vec(ev, c10));
                            sp11_anyz.insert(ev);
                        }
                        sp10_high.insert(cut_vec(z_cols[0], c10));
                        sp11_anyz.include(z_cols);
                        for (int k = 0; k < 4; ++k) {
                            for (const auto& vq : m6_11[k][as[k]]) {
                                sp10_high.insert(cut_vec(vq, c10));
                                sp11_anyz.insert(vq);
                            }
                        }
                        for (int ri = 0; ri < 4; ++ri) {
                            auto b0 = E11.project(E11.log5(wv_cub[ri]));
                            for (int hi : high_idx) {
                                auto dlt = p_add(
                                    E11.project(
                                        E11.log5(E11.mul(wv_cub[ri], S11.letters[hi].first))),
                                    b0, -1);
                                auto sc = p_add(std::vector<uint8_t>(c11, 0), dlt, qv.e[ri]);
                                sp10_high.insert(cut_vec(sc, c10));
                                sp11_anyz.insert(sc);
                            }
                        }
                        assert(sp11_anyz.rk == 227);
                        std::vector<std::vector<uint8_t>> qv_cols10(12);
                        for (int ri = 0; ri < 4; ++ri) {
                            auto b0 = E11.project(E11.log5(wv_cub[ri]));
                            for (int qi = 0; qi < 3; ++qi) {
                                auto dlt = p_add(
                                    E11.project(E11.log5(
                                        E11.mul(wv_cub[ri], S11.letters[QIDX[qi]].first))),
                                    b0, -1);
                                auto sc = p_add(std::vector<uint8_t>(c11, 0), dlt, qv.e[ri]);
                                qv_cols10[3 * ri + qi] = sp10_high.reduce(cut_vec(sc, c10));
                            }
                        }
                        std::vector<std::vector<int>> qv4_sols;
                        assert(solve_f5_all(qv_cols10, sp10_high.reduce(cut_vec(tr, c10)),
                                            qv4_sols));
                        assert(qv4_sols.size() == 3125);
                        std::array<std::array<std::vector<uint8_t>, 125>, 4> wv_log5;
                        for (int ri = 0; ri < 4; ++ri)
                        for (int q0 = 0; q0 < 5; ++q0)
                        for (int q1 = 0; q1 < 5; ++q1)
                        for (int q2 = 0; q2 < 5; ++q2) {
                            auto w = wv_cub[ri];
                            for (int c = 0; c < q0; ++c) {
                                w = E11.mul(w, S11.letters[QIDX[0]].first);
                            }
                            for (int c = 0; c < q1; ++c) {
                                w = E11.mul(w, S11.letters[QIDX[1]].first);
                            }
                            for (int c = 0; c < q2; ++c) {
                                w = E11.mul(w, S11.letters[QIDX[2]].first);
                            }
                            wv_log5[ri][25 * q0 + 5 * q1 + q2] = E11.project(E11.log5(w));
                        }
                        for (const auto& qv4 : qv4_sols) {
                            auto rhs11 = targ;
                            for (int ri = 0; ri < 4; ++ri) {
                                int idx = 25 * qv4[3 * ri] + 5 * qv4[3 * ri + 1] + qv4[3 * ri + 2];
                                rhs11 = p_add(rhs11, wv_log5[ri][idx], -qv.e[ri]);
                            }
                            if (sp11_anyz.contains(rhs11)) ++deg11_any_z;
                        }
                    }
                }
            }
        }
    }
    assert(c8_feas == 125 && c10_bil_feas == 5 && deg11_any_z == 0);
    std::cout << "[Part 2D: 0123v+z (2,2,2,2,0,4,1)] c8_feas=" << c8_feas
              << " c9_feas=" << c9_feas << " c10_bil_feas=" << c10_bil_feas
              << " deg11_any_z=" << deg11_any_z << " CERTIFIED.\n";
}

}  // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();
    verify_degree10_z1();
    verify_degree11_nonexceptional_13();
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "ALL PairWidthThirteen CHECKS PASSED (" << secs << "s): "
              << "all 20 nonexceptional pairs W_1^a W_2^b Z require m >= 14 fifth powers "
              << "mod gamma_12(F).\n";
    return 0;
}
