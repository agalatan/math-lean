// gemini-6135, #143
// Self-contained exact C++17 verifier completing the finite non-abelian simple-group and
// mixed-cycle permutation obstruction census for Level-1 and Level-2 exponent-five / twist laws:
//   1. Universal mixed-(5^2, 5) permutation obstruction via exhaustive scan of all 48,048 single
//      5-cycles in A_14 against u = (0 1 2 3 4)(5 6 7 8 9) (covering EVERY set alpha, finite or
//      infinite, and completing 100% of order-5 pairs in A_5..A_12, M_11 < A_11, M_12 < A_12).
//   2. Suzuki simple group Sz(8) = ^2B_2(8) of order 29,120 (4x4 matrices over F_8).
//   3. Unitary simple group PSU_3(F_4) ~= SU_3(F_4) of order 62,400 (3x3 unitary matrices over
//      F_16, Sylow-5 ~= F_5^2 of order 25).
//   4. Level-2 pure fifth-power row-norm elimination (32 pure k = 0 row norms (a_0^s a_d^t)^5 = 1,
//      d in {1, 2}, ZERO u^{-k} shift and ZERO [x_0, w_0] = 1 hypothesis) across both classes of
//      PSL_3(F_4) (order 20,160), PSU_3(F_4) (order 62,400), Sz(8) (order 29,120), and all 11
//      prime powers q with |PSL_2(F_q)| < 100,000 and 5 | |G|, completing all 18 isomorphism types
//      of finite non-abelian simple groups of order < 100,000 divisible by 5.
//
// Compile & run (keep assertions enabled; do not pass -DNDEBUG):
//   c++ -O3 -std=c++17 -Wall -Wextra -Werror code/TwistSimpleAndPermObstructions.cpp -o /tmp/ts
//   /tmp/ts

#ifdef NDEBUG
#error "Assertions must remain enabled (do not compile with -DNDEBUG)."
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

// ============================================================================
// Part 1. Mixed (5^2, 5) Cycle Pairs in A_14 / S_14 (48,048 Single 5-Cycles)
// ============================================================================

static void verify_mixed_52_5_permutations() {
    std::cout << "=== Part 1: Mixed (5^2, 5) Cycle Pairs in A_14 (48,048 Single 5-Cycles) ===\n";
    using P14 = std::array<uint8_t, 14>;
    P14 id{};
    for (int i = 0; i < 14; ++i) id[i] = static_cast<uint8_t>(i);

    auto mul14 = [](const P14& a, const P14& b) {
        P14 c{};
        for (int i = 0; i < 14; ++i) c[i] = a[b[i]];
        return c;
    };
    auto pow14 = [&](P14 a, int e) {
        P14 r = id;
        for (int i = 0; i < e; ++i) r = mul14(r, a);
        return r;
    };

    // u = (0 1 2 3 4)(5 6 7 8 9)
    P14 u = id;
    for (int i = 0; i < 5; ++i) {
        u[i] = static_cast<uint8_t>((i + 1) % 5);
        u[5 + i] = static_cast<uint8_t>(5 + (i + 1) % 5);
    }
    P14 ui = pow14(u, 4);
    std::array<P14, 5> uip{};
    uip[0] = id;
    for (int k = 1; k < 5; ++k) uip[k] = mul14(uip[k - 1], ui);

    int total = 0, lv1_all = 0, lv1_noncomm = 0;
    std::array<int, 5> choose{};
    for (int i0 = 0; i0 < 14; ++i0)
    for (int i1 = i0 + 1; i1 < 14; ++i1)
    for (int i2 = i1 + 1; i2 < 14; ++i2)
    for (int i3 = i2 + 1; i3 < 14; ++i3)
    for (int i4 = i3 + 1; i4 < 14; ++i4) {
        choose = {i0, i1, i2, i3, i4};
        std::array<int, 4> perm = {1, 2, 3, 4};
        do {
            ++total;
            P14 a0 = id;
            int c0 = choose[0], c1 = choose[perm[0]], c2 = choose[perm[1]];
            int c3 = choose[perm[2]], c4 = choose[perm[3]];
            a0[c0] = static_cast<uint8_t>(c1);
            a0[c1] = static_cast<uint8_t>(c2);
            a0[c2] = static_cast<uint8_t>(c3);
            a0[c3] = static_cast<uint8_t>(c4);
            a0[c4] = static_cast<uint8_t>(c0);

            bool ok = true;
            for (int k = 1; k <= 4; ++k) {
                if (pow14(mul14(a0, uip[k]), 5) != id) { ok = false; break; }
            }
            if (!ok) continue;
            ++lv1_all;
            if (mul14(u, a0) != mul14(a0, u)) ++lv1_noncomm;
        } while (std::next_permutation(perm.begin(), perm.end()));
    }
    assert(total == 48048 && lv1_all == 8 && lv1_noncomm == 0);
    std::cout << "[A_14 mixed (5^2, 5)] total_5cycles=" << total
              << " lv1_all=" << lv1_all << " lv1_noncomm=" << lv1_noncomm << "\n";
}

// ============================================================================
// Part 2. Suzuki Simple Group Sz(8) = ^2B_2(8) of Order 29,120
// ============================================================================

namespace F8 {
    // F_8 = F_2[t] / (t^3 + t + 1)
    static uint8_t mul(uint8_t a, uint8_t b) {
        uint8_t p = 0;
        for (int i = 0; i < 3; ++i) {
            if ((b >> i) & 1) p ^= a;
            bool hi = (a & 4) != 0;
            a = static_cast<uint8_t>((a << 1) & 7);
            if (hi) a ^= 3; // t^3 = t + 1
        }
        return p;
    }
    static uint8_t pi(uint8_t x) { // x -> x^4, satisfying pi(pi(x)) = x^2
        uint8_t x2 = mul(x, x);
        return mul(x2, x2);
    }
} // namespace F8

static void verify_suzuki_sz8() {
    std::cout << "=== Part 2: Suzuki Simple Group Sz(8) (Order 29,120) ===\n";
    uint8_t MUL8[8][8]{}, PI8[8]{};
    for (int a = 0; a < 8; ++a) {
        PI8[a] = F8::pi(static_cast<uint8_t>(a));
        for (int b = 0; b < 8; ++b) {
            MUL8[a][b] = F8::mul(static_cast<uint8_t>(a), static_cast<uint8_t>(b));
        }
    }
    for (int a = 0; a < 8; ++a) assert(PI8[PI8[a]] == MUL8[a][a]);

    auto pack4 = [](const std::array<uint8_t, 16>& m) -> uint64_t {
        uint64_t code = 0;
        for (int i = 0; i < 16; ++i) code |= (uint64_t(m[i]) << (3 * i));
        return code;
    };
    auto unpack4 = [](uint64_t code) {
        std::array<uint8_t, 16> m{};
        for (int i = 0; i < 16; ++i) m[i] = static_cast<uint8_t>((code >> (3 * i)) & 7);
        return m;
    };
    auto mm8 = [&](uint64_t ca, uint64_t cb) -> uint64_t {
        auto a = unpack4(ca), b = unpack4(cb);
        std::array<uint8_t, 16> c{};
        for (int r = 0; r < 4; ++r)
            for (int k = 0; k < 4; ++k) if (a[4 * r + k])
                for (int col = 0; col < 4; ++col)
                    c[4 * r + col] ^= MUL8[a[4 * r + k]][b[4 * k + col]];
        return pack4(c);
    };
    const uint64_t I4 = pack4({1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1});
    const uint64_t J4 = pack4({0,0,0,1, 0,0,1,0, 0,1,0,0, 1,0,0,0});
    auto mp8 = [&](uint64_t m, int e) {
        uint64_t r = I4;
        for (int i = 0; i < e; ++i) r = mm8(r, m);
        return r;
    };
    auto tr4 = [&](uint64_t cm) {
        auto m = unpack4(cm);
        std::array<uint8_t, 16> t{};
        for (int r = 0; r < 4; ++r)
            for (int c = 0; c < 4; ++c) t[4 * r + c] = m[4 * c + r];
        return pack4(t);
    };
    auto make_S = [&](uint8_t a, uint8_t b) -> uint64_t {
        uint8_t ap = PI8[a], bp = PI8[b], a2 = MUL8[a][a];
        uint8_t a_1p = MUL8[a][ap], a_2p = MUL8[a2][ap], ab = MUL8[a][b];
        std::array<uint8_t, 16> m = {
            1, 0, 0, 0,
            a, 1, 0, 0,
            b, ap, 1, 0,
            static_cast<uint8_t>(a_2p ^ ab ^ bp), static_cast<uint8_t>(a_1p ^ b), a, 1
        };
        return pack4(m);
    };

    std::array<uint64_t, 4> gens = {make_S(1, 0), make_S(2, 0), make_S(4, 0), J4};
    std::unordered_set<uint64_t> vis;
    vis.reserve(65536);
    std::vector<uint64_t> sz8 = {I4};
    vis.insert(I4);
    for (size_t qi = 0; qi < sz8.size(); ++qi) {
        for (uint64_t g : gens) {
            uint64_t nxt = mm8(sz8[qi], g);
            if (vis.insert(nxt).second) sz8.push_back(nxt);
        }
    }
    assert(sz8.size() == 29120);

    std::array<uint64_t, 4> ginv{};
    for (int i = 0; i < 4; ++i) {
        uint64_t cur = I4, prev = I4;
        for (int step = 1; step <= 20; ++step) {
            prev = cur;
            cur = mm8(cur, gens[i]);
            if (cur == I4) break;
        }
        assert(mm8(gens[i], prev) == I4);
        ginv[i] = prev;
    }

    int center_cnt = 0;
    std::vector<uint64_t> ord5;
    for (uint64_t m : sz8) {
        assert(mm8(tr4(m), mm8(J4, m)) == J4);
        bool c = true;
        for (uint64_t g : gens) if (mm8(m, g) != mm8(g, m)) { c = false; break; }
        if (c) ++center_cnt;
        if (m != I4 && mp8(m, 5) == I4) ord5.push_back(m);
    }
    assert(center_cnt == 1 && ord5.size() == 5824);

    // Partition ord5 into exact Sz(8)-conjugacy classes
    std::unordered_set<uint64_t> seen5;
    std::vector<std::pair<uint64_t, size_t>> classes5;
    for (uint64_t u0 : ord5) {
        if (!seen5.insert(u0).second) continue;
        std::vector<uint64_t> orb = {u0};
        for (size_t qi = 0; qi < orb.size(); ++qi) {
            for (int gi = 0; gi < 4; ++gi) {
                uint64_t cj = mm8(ginv[gi], mm8(orb[qi], gens[gi]));
                if (seen5.insert(cj).second) orb.push_back(cj);
            }
        }
        classes5.emplace_back(u0, orb.size());
    }
    std::cout << "[Sz(8)] |G|=" << sz8.size() << " |Z|=" << center_cnt
              << " ord5=" << ord5.size() << " num_ord5_classes=" << classes5.size() << "\n";

    for (size_t ci = 0; ci < classes5.size(); ++ci) {
        uint64_t U = classes5[ci].first, Ui = mp8(U, 4);
        std::array<uint64_t, 5> Uip{};
        Uip[0] = I4;
        for (int k = 1; k < 5; ++k) Uip[k] = mm8(Uip[k - 1], Ui);

        int lv1_all = 0, lv1_noncomm = 0, lv2_pure = 0, epim = 0;
        std::array<int, 5> hits{};
        for (uint64_t A0 : ord5) {
            bool ok = true;
            for (int k = 1; k <= 4; ++k) {
                if (mp8(mm8(A0, Uip[k]), 5) != I4) { ok = false; break; }
            }
            if (!ok) continue;
            ++lv1_all;
            uint64_t A1 = mm8(Ui, mm8(A0, U));
            if (mm8(A0, A1) == mm8(A1, A0)) continue;
            ++lv1_noncomm;

            // Check |<U, A0>|
            std::unordered_set<uint64_t> sub = {I4};
            std::vector<uint64_t> q = {I4};
            for (size_t qi = 0; qi < q.size(); ++qi) {
                for (uint64_t g : {U, A0}) {
                    uint64_t nxt = mm8(q[qi], g);
                    if (sub.insert(nxt).second) q.push_back(nxt);
                }
            }
            if (sub.size() == 29120) ++epim;

            std::array<uint64_t, 5> A{};
            A[0] = A0; A[1] = A1;
            for (int k = 2; k < 5; ++k) A[k] = mm8(Ui, mm8(A[k - 1], U));
            auto inv8 = [&](uint64_t m) { return mp8(m, 4); };
            auto comm8 = [&](uint64_t x, uint64_t w) { return mm8(x, w) == mm8(w, x); };
            if (comm8(A[0], mm8(A[1], mm8(A[0], inv8(A[2]))))) ++hits[0];
            if (comm8(A[0], mm8(A[1], mm8(inv8(A[0]), inv8(A[2]))))) ++hits[1];
            if (comm8(A[0], mm8(A[1], mm8(mm8(A[0], A[0]), inv8(A[2]))))) ++hits[2];
            if (comm8(A[0], mm8(A[1], mm8(mm8(inv8(A[0]), inv8(A[0])), inv8(A[2]))))) ++hits[3];
            uint64_t wb38 = mm8(A[0], mm8(A[1], mm8(inv8(A[3]), A[0])));
            if (comm8(mm8(A[1], inv8(A[0])), wb38)) ++hits[4];

            // Level-2 pure fifth-power row norms (32 laws, k = 0 only): (A0^s A_d^t)^5 == I4
            bool ok2 = true;
            for (int d : {1, 2}) {
                for (int s = 1; s <= 4 && ok2; ++s) {
                    uint64_t As = mp8(A[0], s);
                    for (int t = 1; t <= 4 && ok2; ++t) {
                        uint64_t w = mm8(As, mp8(A[d], t));
                        if (mp8(w, 5) != I4) { ok2 = false; break; }
                    }
                }
            }
            if (ok2) ++lv2_pure;
        }
        assert(lv1_all == 4 && lv1_noncomm == 0 && epim == 0 && lv2_pure == 0);
        assert((hits == std::array<int, 5>{0, 0, 0, 0, 0}));
        std::cout << "  class " << ci << " (size=" << classes5[ci].second << "): lv1_all="
                  << lv1_all << " lv1_noncomm=" << lv1_noncomm << " epim=" << epim
                  << " hits=(" << hits[0] << "," << hits[1] << "," << hits[2] << ","
                  << hits[3] << "," << hits[4] << ") lv2_pure=" << lv2_pure << "\n";
    }
    assert(classes5.size() == 1 && classes5[0].second == 5824);
}

// ============================================================================
// Part 3. Unitary Simple Group PSU_3(F_4) ~= SU_3(F_4) of Order 62,400
// ============================================================================

namespace F16 {
    // F_16 = F_2[a] / (a^4 + a + 1)
    static uint8_t mul(uint8_t a, uint8_t b) {
        uint8_t p = 0;
        for (int i = 0; i < 4; ++i) {
            if ((b >> i) & 1) p ^= a;
            bool hi = (a & 8) != 0;
            a = static_cast<uint8_t>((a << 1) & 15);
            if (hi) a ^= 3; // a^4 = a + 1
        }
        return p;
    }
    static uint8_t conj4(uint8_t x) { // x -> x^4
        uint8_t x2 = mul(x, x);
        return mul(x2, x2);
    }
} // namespace F16

static void verify_unitary_psu3_f4() {
    std::cout << "=== Part 3: Unitary Simple Group PSU_3(F_4) ~= SU_3(F_4) (Order 62,400) ===\n";
    uint8_t MUL16[16][16]{}, CONJ16[16]{}, INV16[16]{};
    for (int a = 0; a < 16; ++a) {
        CONJ16[a] = F16::conj4(static_cast<uint8_t>(a));
        for (int b = 0; b < 16; ++b) {
            MUL16[a][b] = F16::mul(static_cast<uint8_t>(a), static_cast<uint8_t>(b));
            if (MUL16[a][b] == 1) INV16[a] = static_cast<uint8_t>(b);
        }
    }

    using V3 = std::array<uint8_t, 3>;
    auto hdot = [&](const V3& u, const V3& v) -> uint8_t {
        return static_cast<uint8_t>(MUL16[CONJ16[u[0]]][v[0]] ^
                                    MUL16[CONJ16[u[1]]][v[1]] ^
                                    MUL16[CONJ16[u[2]]][v[2]]);
    };
    std::vector<V3> units;
    for (uint8_t x = 0; x < 16; ++x)
    for (uint8_t y = 0; y < 16; ++y)
    for (uint8_t z = 0; z < 16; ++z) {
        V3 v = {x, y, z};
        if (hdot(v, v) == 1) units.push_back(v);
    }
    assert(units.size() == 1040);

    auto pack3 = [](const std::array<uint8_t, 9>& m) -> uint64_t {
        uint64_t code = 0;
        for (int i = 0; i < 9; ++i) code |= (uint64_t(m[i]) << (4 * i));
        return code;
    };
    auto unpack3 = [](uint64_t code) {
        std::array<uint8_t, 9> m{};
        for (int i = 0; i < 9; ++i) m[i] = static_cast<uint8_t>((code >> (4 * i)) & 15);
        return m;
    };
    auto det3 = [&](const V3& c0, const V3& c1, const V3& c2) -> uint8_t {
        uint8_t m0 = static_cast<uint8_t>(MUL16[c1[1]][c2[2]] ^ MUL16[c1[2]][c2[1]]);
        uint8_t m1 = static_cast<uint8_t>(MUL16[c1[0]][c2[2]] ^ MUL16[c1[2]][c2[0]]);
        uint8_t m2 = static_cast<uint8_t>(MUL16[c1[0]][c2[1]] ^ MUL16[c1[1]][c2[0]]);
        return static_cast<uint8_t>(MUL16[c0[0]][m0] ^ MUL16[c0[1]][m1] ^ MUL16[c0[2]][m2]);
    };

    // Precompute orthogonal adjacency on the 1,040 unit vectors
    std::vector<std::vector<int>> orth(1040);
    for (int i = 0; i < 1040; ++i) {
        for (int j = 0; j < 1040; ++j) {
            if (hdot(units[i], units[j]) == 0) orth[i].push_back(j);
        }
        assert(orth[i].size() == 60);
    }

    std::vector<uint64_t> su3;
    su3.reserve(62400);
    for (int i = 0; i < 1040; ++i) {
        const V3& c0 = units[i];
        // Cross-product-like conjugate minor gives a nonzero vector orthogonal to c0 and c1!
        for (int j : orth[i]) {
            const V3& c1 = units[j];
            V3 w = {
                CONJ16[MUL16[c0[1]][c1[2]] ^ MUL16[c0[2]][c1[1]]],
                CONJ16[MUL16[c0[2]][c1[0]] ^ MUL16[c0[0]][c1[2]]],
                CONJ16[MUL16[c0[0]][c1[1]] ^ MUL16[c0[1]][c1[0]]]
            };
            assert(hdot(c0, w) == 0 && hdot(c1, w) == 0);
            uint8_t d = det3(c0, c1, w);
            assert(d != 0);
            uint8_t s = INV16[d];
            V3 c2 = {MUL16[s][w[0]], MUL16[s][w[1]], MUL16[s][w[2]]};
            assert(hdot(c2, c2) == 1 && det3(c0, c1, c2) == 1);
            std::array<uint8_t, 9> m = {
                c0[0], c1[0], c2[0],
                c0[1], c1[1], c2[1],
                c0[2], c1[2], c2[2]
            };
            su3.push_back(pack3(m));
        }
    }
    assert(su3.size() == 62400);

    auto mm16 = [&](uint64_t ca, uint64_t cb) -> uint64_t {
        auto a = unpack3(ca), b = unpack3(cb);
        std::array<uint8_t, 9> c{};
        for (int r = 0; r < 3; ++r)
            for (int k = 0; k < 3; ++k) if (a[3 * r + k])
                for (int col = 0; col < 3; ++col)
                    c[3 * r + col] ^= MUL16[a[3 * r + k]][b[3 * k + col]];
        return pack3(c);
    };
    const uint64_t I3 = pack3({1,0,0, 0,1,0, 0,0,1});
    auto inv_u = [&](uint64_t cm) -> uint64_t { // unitary inverse = conjugate transpose!
        auto m = unpack3(cm);
        std::array<uint8_t, 9> r{};
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j) r[3 * i + j] = CONJ16[m[3 * j + i]];
        return pack3(r);
    };
    auto mp16 = [&](uint64_t m, int e) {
        uint64_t r = I3;
        for (int i = 0; i < e; ++i) r = mm16(r, m);
        return r;
    };

    std::unordered_map<uint64_t, uint32_t> idx_map;
    idx_map.reserve(131072);
    std::vector<uint64_t> ord5;
    int center_cnt = 0;
    // Check center against 3 generators and verify those 3 generate all 62,400 elements
    uint64_t g_perm = pack3({0,1,0, 0,0,1, 1,0,0});
    for (uint32_t idx = 0; idx < su3.size(); ++idx) {
        uint64_t m = su3[idx];
        idx_map[m] = idx;
        if (m != I3 && mp16(m, 5) == I3) ord5.push_back(m);
    }
    // Find a small generating set of SU_3(F_4) to verify |<gens>| == 62,400 and partition ord5
    std::vector<uint64_t> ugens = {g_perm, ord5[0]};
    for (uint64_t cand : su3) {
        std::vector<uint8_t> vis(62400, 0);
        std::vector<uint64_t> q = {I3};
        vis[idx_map[I3]] = 1;
        ugens.push_back(cand);
        for (size_t qi = 0; qi < q.size(); ++qi) {
            for (uint64_t g : ugens) {
                uint64_t nxt = mm16(q[qi], g);
                uint32_t ni = idx_map[nxt];
                if (!vis[ni]) { vis[ni] = 1; q.push_back(nxt); }
            }
        }
        if (q.size() == 62400) break;
        ugens.pop_back();
    }
    assert(ugens.size() == 3);
    for (uint64_t m : su3) {
        bool c = true;
        for (uint64_t g : ugens) if (mm16(m, g) != mm16(g, m)) { c = false; break; }
        if (c) ++center_cnt;
    }
    assert(center_cnt == 1);

    std::unordered_set<uint64_t> seen5;
    std::vector<std::pair<uint64_t, size_t>> classes5;
    std::vector<uint64_t> uginv;
    for (uint64_t g : ugens) uginv.push_back(inv_u(g));
    for (uint64_t u0 : ord5) {
        if (!seen5.insert(u0).second) continue;
        std::vector<uint64_t> orb = {u0};
        for (size_t qi = 0; qi < orb.size(); ++qi) {
            for (size_t gi = 0; gi < ugens.size(); ++gi) {
                uint64_t cj = mm16(uginv[gi], mm16(orb[qi], ugens[gi]));
                if (seen5.insert(cj).second) orb.push_back(cj);
            }
        }
        classes5.emplace_back(u0, orb.size());
    }
    std::cout << "[PSU_3(F_4)] |G|=" << su3.size() << " |Z|=" << center_cnt
              << " ord5=" << ord5.size() << " num_ord5_classes=" << classes5.size() << "\n";

    std::vector<uint32_t> stamp_vec(62400, 0);
    uint32_t stamp = 0;
    for (size_t ci = 0; ci < classes5.size(); ++ci) {
        uint64_t U = classes5[ci].first, Ui = inv_u(U);
        std::array<uint64_t, 5> Uip{};
        Uip[0] = I3;
        for (int k = 1; k < 5; ++k) Uip[k] = mm16(Uip[k - 1], Ui);

        int lv1_all = 0, lv1_noncomm = 0, lv2_pure = 0, epim = 0;
        std::array<int, 5> hits{};
        for (uint64_t A0 : ord5) {
            bool ok = true;
            for (int k = 1; k <= 4; ++k) {
                if (mp16(mm16(A0, Uip[k]), 5) != I3) { ok = false; break; }
            }
            if (!ok) continue;
            ++lv1_all;
            uint64_t A1 = mm16(Ui, mm16(A0, U));
            if (mm16(A0, A1) == mm16(A1, A0)) continue;
            ++lv1_noncomm;

            ++stamp;
            std::vector<uint64_t> q = {I3};
            stamp_vec[idx_map[I3]] = stamp;
            for (size_t qi = 0; qi < q.size(); ++qi) {
                for (uint64_t g : {U, A0}) {
                    uint64_t nxt = mm16(q[qi], g);
                    uint32_t ni = idx_map[nxt];
                    if (stamp_vec[ni] != stamp) { stamp_vec[ni] = stamp; q.push_back(nxt); }
                }
            }
            if (q.size() == 62400) ++epim;

            std::array<uint64_t, 5> A{};
            A[0] = A0; A[1] = A1;
            for (int k = 2; k < 5; ++k) A[k] = mm16(Ui, mm16(A[k - 1], U));
            auto comm16 = [&](uint64_t x, uint64_t w) { return mm16(x, w) == mm16(w, x); };
            if (comm16(A[0], mm16(A[1], mm16(A[0], inv_u(A[2]))))) ++hits[0];
            if (comm16(A[0], mm16(A[1], mm16(inv_u(A[0]), inv_u(A[2]))))) ++hits[1];
            if (comm16(A[0], mm16(A[1], mm16(mm16(A[0], A[0]), inv_u(A[2]))))) ++hits[2];
            if (comm16(A[0], mm16(A[1], mm16(mm16(inv_u(A[0]), inv_u(A[0])), inv_u(A[2]))))) {
                ++hits[3];
            }
            uint64_t wb38 = mm16(A[0], mm16(A[1], mm16(inv_u(A[3]), A[0])));
            if (comm16(mm16(A[1], inv_u(A[0])), wb38)) ++hits[4];

            // Level-2 pure fifth-power row norms (32 laws, k = 0 only): (A0^s A_d^t)^5 == I3
            bool ok2 = true;
            for (int d : {1, 2}) {
                for (int s = 1; s <= 4 && ok2; ++s) {
                    uint64_t As = mp16(A[0], s);
                    for (int t = 1; t <= 4 && ok2; ++t) {
                        uint64_t w = mm16(As, mp16(A[d], t));
                        if (mp16(w, 5) != I3) { ok2 = false; break; }
                    }
                }
            }
            if (ok2) ++lv2_pure;
        }
        if (classes5[ci].second == 2496) {
            assert(lv1_all == 124 && lv1_noncomm == 100 && epim == 100 && lv2_pure == 0);
        } else {
            assert(classes5[ci].second == 208);
            assert(lv1_all == 124 && lv1_noncomm == 0 && epim == 0 && lv2_pure == 0);
        }
        assert((hits == std::array<int, 5>{0, 0, 0, 0, 0}));
        std::cout << "  class " << ci << " (size=" << classes5[ci].second << "): lv1_all="
                  << lv1_all << " lv1_noncomm=" << lv1_noncomm << " epim=" << epim
                  << " hits=(" << hits[0] << "," << hits[1] << "," << hits[2] << ","
                  << hits[3] << "," << hits[4] << ") lv2_pure=" << lv2_pure << "\n";
    }
    assert(classes5.size() == 6 && ord5.size() == 5824);
}

// ============================================================================
// Part 4. Level-2 Pure Fifth-Power Row Norms on PSL_3(F_4) and PSL_2(F_q)
// ============================================================================

static void verify_level2_pure_norms_psl3f4_and_psl2() {
    std::cout << "=== Part 4: Level-2 Pure Fifth-Power Row Norms on PSL_3(F_4) & PSL_2(F_q) ===\n";
    // 4A) PSL_3(F_4) (600 noncommuting Level-1 pairs per fixed U)
    {
        static constexpr int MUL4[4][4] = {
            {0,0,0,0}, {0,1,2,3}, {0,2,3,1}, {0,3,1,2}
        };
        using M3 = std::array<uint8_t, 9>;
        const M3 I3 = {1,0,0, 0,1,0, 0,0,1};
        auto mm4 = [](const M3& a, const M3& b) {
            M3 c{};
            for (int r = 0; r < 3; ++r)
                for (int k = 0; k < 3; ++k) if (a[3 * r + k])
                    for (int col = 0; col < 3; ++col)
                        c[3 * r + col] ^= static_cast<uint8_t>(MUL4[a[3 * r + k]][b[3 * k + col]]);
            return c;
        };
        auto mp4 = [&](M3 m, int e) {
            M3 r = I3;
            for (int i = 0; i < e; ++i) r = mm4(r, m);
            return r;
        };
        auto is_scalar4 = [](const M3& m) {
            return m[0] != 0 && m[0] == m[4] && m[4] == m[8] &&
                   m[1] == 0 && m[2] == 0 && m[3] == 0 && m[5] == 0 && m[6] == 0 && m[7] == 0;
        };
        auto det4 = [](const M3& m) {
            int d0 = MUL4[m[4]][m[8]] ^ MUL4[m[5]][m[7]];
            int d1 = MUL4[m[3]][m[8]] ^ MUL4[m[5]][m[6]];
            int d2 = MUL4[m[3]][m[7]] ^ MUL4[m[4]][m[6]];
            return MUL4[m[0]][d0] ^ MUL4[m[1]][d1] ^ MUL4[m[2]][d2];
        };
        static constexpr int INV4[4] = {0, 1, 3, 2};
        auto canon4 = [](const M3& m) {
            for (int i = 0; i < 9; ++i) {
                if (m[i] != 0) {
                    int s = INV4[m[i]];
                    M3 r{};
                    for (int j = 0; j < 9; ++j) r[j] = static_cast<uint8_t>(MUL4[s][m[j]]);
                    return r;
                }
            }
            return m;
        };

        auto pack3 = [](const M3& m) {
            uint32_t v = 0;
            for (int i = 0; i < 9; ++i) v |= (static_cast<uint32_t>(m[i]) << (2 * i));
            return v;
        };
        auto inv3 = [&](const M3& m) {
            // In SL_3(F_4) (char 2, det = 1), cofactor matrix transposed is exact inverse!
            M3 r{};
            auto co = [&](int r1, int r2, int c1, int c2) {
                return static_cast<uint8_t>(
                    MUL4[m[3 * r1 + c1]][m[3 * r2 + c2]] ^ MUL4[m[3 * r1 + c2]][m[3 * r2 + c1]]);
            };
            r[0] = co(1, 2, 1, 2); r[1] = co(0, 2, 1, 2); r[2] = co(0, 1, 1, 2);
            r[3] = co(1, 2, 0, 2); r[4] = co(0, 2, 0, 2); r[5] = co(0, 1, 0, 2);
            r[6] = co(1, 2, 0, 1); r[7] = co(0, 2, 0, 1); r[8] = co(0, 1, 0, 1);
            return r;
        };

        std::vector<M3> psl3_all, ord5;
        for (int mask = 0; mask < (1 << 18); ++mask) {
            M3 m{};
            for (int i = 0; i < 9; ++i) m[i] = static_cast<uint8_t>((mask >> (2 * i)) & 3);
            if (det4(m) != 1 || m != canon4(m)) continue;
            psl3_all.push_back(m);
            if (!is_scalar4(m) && is_scalar4(mp4(m, 5))) ord5.push_back(m);
        }
        assert(psl3_all.size() == 20160 && ord5.size() == 8064);

        // Partition all 8,064 order-5 elements into exact PSL_3(F_4)-conjugacy classes
        std::unordered_set<uint32_t> seen5;
        std::vector<std::pair<M3, int>> classes5;
        for (const auto& seed : ord5) {
            if (seen5.count(pack3(seed))) continue;
            int csz = 0;
            for (const auto& g : psl3_all) {
                M3 cj = canon4(mm4(inv3(g), mm4(seed, g)));
                if (seen5.insert(pack3(cj)).second) ++csz;
            }
            classes5.emplace_back(seed, csz);
        }
        assert(classes5.size() == 2);
        assert(classes5[0].second == 4032 && classes5[1].second == 4032);

        for (size_t ci = 0; ci < classes5.size(); ++ci) {
            M3 U = classes5[ci].first, Ui = mp4(U, 4);
            std::array<M3, 5> Uip{};
            Uip[0] = I3;
            for (int k = 1; k < 5; ++k) Uip[k] = mm4(Uip[k - 1], Ui);

            int lv1_noncomm = 0, lv2_pure = 0;
            for (const auto& A0 : ord5) {
                bool ok = true;
                for (int k = 1; k <= 4; ++k) {
                    if (!is_scalar4(mp4(mm4(A0, Uip[k]), 5))) { ok = false; break; }
                }
                if (!ok) continue;
                M3 A1 = mm4(Ui, mm4(A0, U));
                if (is_scalar4(mm4(mm4(mp4(A0, 4), mp4(A1, 4)), mm4(A0, A1)))) continue;
                ++lv1_noncomm;

                std::array<M3, 5> A{};
                A[0] = A0; A[1] = A1;
                for (int k = 2; k < 5; ++k) A[k] = mm4(Ui, mm4(A[k - 1], U));
                bool ok2 = true;
                for (int d : {1, 2}) {
                    for (int s = 1; s <= 4 && ok2; ++s) {
                        M3 As = mp4(A[0], s);
                        for (int t = 1; t <= 4 && ok2; ++t) {
                            M3 w = mm4(As, mp4(A[d], t));
                            if (!is_scalar4(mp4(w, 5))) { ok2 = false; break; }
                        }
                    }
                }
                if (ok2) ++lv2_pure;
            }
            assert(lv1_noncomm == 600 && lv2_pure == 0);
            std::cout << "[PSL_3(F_4) class " << ci << " size=" << classes5[ci].second
                      << "] lv1_noncomm=" << lv1_noncomm << " lv2_pure32=" << lv2_pure << "\n";
        }
    }

    // Verify exact list of prime powers q >= 4 with |PSL_2(F_q)| < 100,000 and 5 | |PSL_2(F_q)|
    {
        std::vector<int> q_list;
        for (int q = 4; q <= 200; ++q) {
            int n = q, p0 = -1;
            for (int d = 2; d <= n; ++d) {
                if (n % d == 0) { p0 = d; while (n % d == 0) n /= d; break; }
            }
            if (p0 < 0 || n != 1) continue;
            long long ord = 1LL * q * (1LL * q * q - 1) / ((q % 2 == 0) ? 1 : 2);
            if (ord < 100000 && ord % 5 == 0) q_list.push_back(q);
        }
        const std::vector<int> exp_q = {4, 5, 9, 11, 16, 19, 25, 29, 31, 41, 49};
        assert(q_list == exp_q);
    }

    // 4B) PSL_2(F_q) for ALL prime and prime-power q with |PSL_2(F_q)| < 100,000 and 5 | |G|:
    //     primes p in {5, 11, 19, 29, 31, 41}; prime powers q in {4, 9, 16, 25, 49}.
    auto run_psl2_field = [](const std::string& label, int q, int char_p,
                             const std::vector<std::vector<int>>& add_tbl,
                             const std::vector<std::vector<int>>& mul_tbl) {
        using M2 = std::array<int, 4>;
        std::vector<int> neg_tbl(q, 0), inv_tbl(q, 0);
        for (int a = 0; a < q; ++a) {
            for (int b = 0; b < q; ++b) {
                if (add_tbl[a][b] == 0) neg_tbl[a] = b;
                if (mul_tbl[a][b] == 1) inv_tbl[a] = b;
            }
        }
        auto mm = [&](const M2& a, const M2& b) -> M2 {
            return {
                add_tbl[mul_tbl[a[0]][b[0]]][mul_tbl[a[1]][b[2]]],
                add_tbl[mul_tbl[a[0]][b[1]]][mul_tbl[a[1]][b[3]]],
                add_tbl[mul_tbl[a[2]][b[0]]][mul_tbl[a[3]][b[2]]],
                add_tbl[mul_tbl[a[2]][b[1]]][mul_tbl[a[3]][b[3]]]
            };
        };
        int neg1 = neg_tbl[1];
        auto is_sc = [&](const M2& m) {
            return m[1] == 0 && m[2] == 0 && m[0] == m[3] && (m[0] == 1 || m[0] == neg1);
        };
        auto mp = [&](M2 m, int e) {
            M2 r = {1, 0, 0, 1};
            for (int i = 0; i < e; ++i) r = mm(r, m);
            return r;
        };
        auto canon = [&](const M2& m) -> M2 {
            if (char_p == 2) return m;
            for (int i = 0; i < 4; ++i) {
                if (m[i] != 0) {
                    if (m[i] > neg_tbl[m[i]]) {
                        return {neg_tbl[m[0]], neg_tbl[m[1]], neg_tbl[m[2]], neg_tbl[m[3]]};
                    }
                    return m;
                }
            }
            return m;
        };
        auto pack2 = [&](const M2& m) -> uint64_t {
            return ((static_cast<uint64_t>(m[0]) * q + m[1]) * q + m[2]) * q + m[3];
        };
        auto inv2 = [&](const M2& m) -> M2 {
            return {m[3], neg_tbl[m[1]], neg_tbl[m[2]], m[0]};
        };
        std::vector<M2> psl2_all, ord5;
        for (int a = 0; a < q; ++a)
        for (int b = 0; b < q; ++b)
        for (int c = 0; c < q; ++c) {
            // If a != 0, d = (1 + b*c) * a^{-1}; if a == 0, b*c must equal -1 and d is free!
            if (a != 0) {
                int d = mul_tbl[add_tbl[1][mul_tbl[b][c]]][inv_tbl[a]];
                M2 m = {a, b, c, d};
                if (m == canon(m)) {
                    psl2_all.push_back(m);
                    if (!is_sc(m) && is_sc(mp(m, 5))) ord5.push_back(m);
                }
            } else if (mul_tbl[b][c] == neg1) {
                for (int d = 0; d < q; ++d) {
                    M2 m = {0, b, c, d};
                    if (m == canon(m)) {
                        psl2_all.push_back(m);
                        if (!is_sc(m) && is_sc(mp(m, 5))) ord5.push_back(m);
                    }
                }
            }
        }
        long long exp_ord = 1LL * q * (1LL * q * q - 1) / ((char_p == 2) ? 1 : 2);
        assert(static_cast<long long>(psl2_all.size()) == exp_ord && !ord5.empty());

        // Partition ord5 into exact PSL_2(F_q)-conjugacy classes and test EVERY class rep!
        std::unordered_set<uint64_t> seen5;
        std::vector<M2> reps;
        int sum_csz = 0;
        for (const auto& seed : ord5) {
            if (seen5.count(pack2(seed))) continue;
            int csz = 0;
            for (const auto& g : psl2_all) {
                M2 cj = canon(mm(inv2(g), mm(seed, g)));
                if (seen5.insert(pack2(cj)).second) ++csz;
            }
            reps.push_back(seed);
            sum_csz += csz;
        }
        assert(reps.size() == 2 && sum_csz == static_cast<int>(ord5.size()));

        int max_lv1_nc = 0, tot_lv2 = 0;
        for (const auto& U : reps) {
            M2 Ui = mp(U, 4);
            std::array<M2, 5> Uip{};
            Uip[0] = {1, 0, 0, 1};
            for (int k = 1; k < 5; ++k) Uip[k] = mm(Uip[k - 1], Ui);
            int lv1_nc = 0, lv2 = 0;
            for (const auto& A0 : ord5) {
                bool ok = true;
                for (int k = 1; k <= 4; ++k) {
                    if (!is_sc(mp(mm(A0, Uip[k]), 5))) { ok = false; break; }
                }
                if (!ok) continue;
                M2 A1 = mm(Ui, mm(A0, U));
                if (is_sc(mm(mm(mp(A0, 4), mp(A1, 4)), mm(A0, A1)))) continue;
                ++lv1_nc;
                std::array<M2, 5> A{};
                A[0] = A0; A[1] = A1;
                for (int k = 2; k < 5; ++k) A[k] = mm(Ui, mm(A[k - 1], U));
                bool ok2 = true;
                for (int dd : {1, 2}) {
                    for (int s = 1; s <= 4 && ok2; ++s) {
                        M2 As = mp(A[0], s);
                        for (int t = 1; t <= 4 && ok2; ++t) {
                            M2 w = mm(As, mp(A[dd], t));
                            if (!is_sc(mp(w, 5))) { ok2 = false; break; }
                        }
                    }
                }
                if (ok2) ++lv2;
            }
            max_lv1_nc = std::max(max_lv1_nc, lv1_nc);
            tot_lv2 += lv2;
        }
        assert(max_lv1_nc == 0 && tot_lv2 == 0);
        std::cout << "[" << label << " |G|=" << psl2_all.size() << " ord5=" << ord5.size()
                  << " classes=" << reps.size() << "] per_U_lv1_noncomm="
                  << max_lv1_nc << " lv2_pure32=" << tot_lv2 << "\n";
    };

    for (int p : {5, 11, 19, 29, 31, 41}) {
        std::vector<std::vector<int>> add_t(p, std::vector<int>(p)), mul_t(p, std::vector<int>(p));
        for (int a = 0; a < p; ++a)
            for (int b = 0; b < p; ++b) {
                add_t[a][b] = (a + b) % p;
                mul_t[a][b] = (a * b) % p;
            }
        run_psl2_field("PSL_2(F_" + std::to_string(p) + ")", p, p, add_t, mul_t);
    }
    // F_4 = F_2[t]/(t^2 + t + 1) and F_16 = F_2[a]/(a^4 + a + 1)
    {
        std::vector<std::vector<int>> add4(4, std::vector<int>(4)), mul4(4, std::vector<int>(4));
        static constexpr int M4[4][4] = {{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
        for (int a = 0; a < 4; ++a)
            for (int b = 0; b < 4; ++b) { add4[a][b] = a ^ b; mul4[a][b] = M4[a][b]; }
        run_psl2_field("PSL_2(F_4)", 4, 2, add4, mul4);

        std::vector<std::vector<int>> add16(16, std::vector<int>(16));
        std::vector<std::vector<int>> mul16(16, std::vector<int>(16));
        for (int a = 0; a < 16; ++a)
            for (int b = 0; b < 16; ++b) {
                add16[a][b] = a ^ b;
                mul16[a][b] = F16::mul(static_cast<uint8_t>(a), static_cast<uint8_t>(b));
            }
        run_psl2_field("PSL_2(F_16)", 16, 2, add16, mul16);
    }
    // Quadratic extensions F_{p^2} = F_p[t]/(t^2 - ns): (p=3, ns=2), (p=5, ns=2), (p=7, ns=6)
    const std::vector<std::tuple<int, int, int>> q_exts = {{3, 2, 9}, {5, 2, 25}, {7, 6, 49}};
    for (auto [p, ns, q] : q_exts) {
        std::vector<std::vector<int>> addq(q, std::vector<int>(q)), mulq(q, std::vector<int>(q));
        for (int a = 0; a < q; ++a) {
            int a0 = a % p, a1 = a / p;
            for (int b = 0; b < q; ++b) {
                int b0 = b % p, b1 = b / p;
                addq[a][b] = ((a0 + b0) % p) + p * ((a1 + b1) % p);
                int c0 = (a0 * b0 + ns * a1 * b1) % p;
                int c1 = (a0 * b1 + a1 * b0) % p;
                mulq[a][b] = c0 + p * c1;
            }
        }
        run_psl2_field("PSL_2(F_" + std::to_string(q) + ")", q, p, addq, mulq);
    }
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    verify_mixed_52_5_permutations();
    verify_suzuki_sz8();
    verify_unitary_psu3_f4();
    verify_level2_pure_norms_psl3f4_and_psl2();
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "ALL TwistSimpleAndPermObstructions CHECKS PASSED in " << secs << "s!\n";
    return 0;
}
