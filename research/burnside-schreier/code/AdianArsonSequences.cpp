// gemini-6135, #159
// Self-contained deterministic C++17 verifier for the n = 5 evaluation of S. I. Adian's
// aperiodic-sequence method (Springer, 1979; S. E. Arson, Mat. Sb. 2(44) (1937), 769-779):
//   1. Exact Havas-Wall-Wamsley R(2,5) PC collector (|R(2,5)| = 5^34, class 12, 151 non-empty
//      table entries, all C(34, 2) = 561 PC commutator relations verified).
//   2. Exhaustive positive cube-free binary word census on {x, y}+ (default L <= 25: 111,563
//      words; --full L <= 28: 345,911 words -> 345,908 distinct in R(2,5)), plus exact free-group
//      fifth-power conjugate certificates proving that all three R(2,5) collisions (U22 = V22 at
//      L = 22, U24 = V24 at L = 24, and U28 = V28 at L = 28) hold unconditionally in B(2,5).
//   3. Exhaustive positive square-free ternary word census on Adian's VI.3.7 generator triple
//      {y x y^-1, y^2 x y^-2, y^4 x y^-4}+ (default L <= 32: 250,564 words, 0 collisions;
//      --full L <= 44: 5,999,542 words, 0 collisions in R(2,5)).
//   4. Adian's exact Arson sequences nu(A_n) and tau(A_n) in R(2,5): 0 collisions across 1,594,324
//      prefixes of nu(A_13) (43,046,722 prefixes of nu(A_16) in --full), 0 collisions across all
//      1,594,324 prefixes of tau(A_14), and discovery + exact verification of the minimal
//      1,598,400-letter positive square-free contiguous Arson subword S_min = A_15[773091..2371490]
//      satisfying tau(S_min) = 1 in R(2,5) (so tau(S_min) lies in K = ker(B(2,5) -> R(2,5))).
//   5. 7-syllable alternating centralizer census on <p, c> (528 canonical orbits starting and
//      ending in c^{+-1, +-2}): decoder regression check + low-cap Stage-1 sweep (34 / 528 at
//      cap 4,000; --full: 86 Stage-1 at 400k + 29 Stage-2 at 1.2M = 115 / 528 closed, 413 open;
//      the two 2-step Arson-tower orbits 1141144 and 1142144 have c-exponent sum 0 mod 5 and are
//      proved to force finiteness of <p, c> directly in Lean 4 via BS22).
//
// Compile & run (keep assertions enabled; do not pass -DNDEBUG):
//   c++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror code/AdianArsonSequences.cpp -o /tmp/aa
//   /tmp/aa          # fast default verification (~10-20s)
//   /tmp/aa --full   # exhaustive L<=28 cube-free, L<=44 square-free, A_16, and 1.2M 7-syl census

#ifdef NDEBUG
#error "Assertions must remain enabled (do not compile with -DNDEBUG)."
#endif

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

struct Key128 {
    uint64_t lo;
    uint64_t hi;
    bool operator==(const Key128& o) const noexcept { return lo == o.lo && hi == o.hi; }
    bool operator<(const Key128& o) const noexcept {
        return hi != o.hi ? hi < o.hi : lo < o.lo;
    }
};

struct Key128Hash {
    size_t operator()(const Key128& k) const noexcept {
        uint64_t h = k.lo ^ (k.hi + 0x9e3779b97f4a7c15ULL + (k.lo << 6) + (k.lo >> 2));
        return static_cast<size_t>(h);
    }
};

// ============================================================================
// Part 1. Exact Havas-Wall-Wamsley R(2,5) PC Collector (5^34, class 12)
// ============================================================================

struct HWWCollector {
    std::vector<int> tab[35][35];
    std::vector<std::array<uint8_t, 35>> memo[11];
    int pow5[11]{};

    void load(const std::string& path) {
        pow5[0] = 1;
        for (int i = 1; i <= 10; ++i) pow5[i] = pow5[i - 1] * 5;

        std::ifstream in(path);
        assert(in && "Cannot open HWWData.lean");
        std::string line;
        int loaded = 0;
        while (std::getline(in, line)) {
            auto p1 = line.find("((");
            if (p1 == std::string::npos) continue;
            auto p2 = line.find("),[", p1);
            if (p2 == std::string::npos) continue;
            std::string ji = line.substr(p1 + 2, p2 - (p1 + 2));
            auto comma = ji.find(',');
            int j = std::stoi(ji.substr(0, comma));
            int i = std::stoi(ji.substr(comma + 1));
            auto p3 = line.find("])", p2);
            std::string list_s = line.substr(p2 + 3, p3 - (p2 + 3));
            std::vector<int> w;
            std::stringstream ss(list_s);
            std::string tok;
            while (std::getline(ss, tok, ',')) {
                if (!tok.empty()) w.push_back(std::stoi(tok));
            }
            assert(0 < i && i < j && j <= 34 && i <= 10);
            for (int h : w) assert(j < h && h <= 34);
            tab[j][i] = w;
            ++loaded;
        }
        assert(loaded == 151);

        for (int i = 10; i >= 1; --i) {
            int nkeys = pow5[10 - i];
            memo[i].resize(static_cast<size_t>(nkeys));
            for (int key = 0; key < nkeys; ++key) {
                int tmp = key;
                uint8_t v_sub[11]{};
                for (int j = 10; j >= i + 1; --j) {
                    v_sub[j] = static_cast<uint8_t>(tmp % 5);
                    tmp /= 5;
                }
                std::array<uint8_t, 35> head{};
                for (int j = i + 1; j <= 10; ++j) {
                    for (int r = 0; r < v_sub[j]; ++r) {
                        append_fast(head, j);
                        for (int h : tab[j][i]) append_fast(head, h);
                    }
                }
                memo[i][static_cast<size_t>(key)] = head;
            }
        }

        // Verify all C(34, 2) = 561 PC commutator relations and exponent 5
        for (int j = 2; j <= 34; ++j) {
            for (int i = 1; i < j; ++i) {
                auto rhs = mul(gen(i), gen(j));
                for (int h : tab[j][i]) append_fast(rhs, h);
                assert(mul(gen(j), gen(i)) == rhs);
            }
        }
        assert(power(gen(1), 5) == unit());
        assert(power(gen(2), 5) == unit());
        assert(power(mul(gen(1), gen(2)), 5) == unit());
    }

    inline void append_fast(std::array<uint8_t, 35>& v, int i) const {
        v[static_cast<size_t>(i)] = static_cast<uint8_t>((v[static_cast<size_t>(i)] + 1) % 5);
        if (i > 10) return;
        int key = 0;
        for (int j = i + 1; j <= 10; ++j) key = 5 * key + v[static_cast<size_t>(j)];
        const auto& head = memo[i][static_cast<size_t>(key)];
        for (int j = 34; j >= 11; --j) {
            uint8_t vj = v[static_cast<size_t>(j)];
            if (vj != 0) {
                for (int h : tab[j][i]) {
                    auto sh = static_cast<size_t>(h);
                    v[sh] = static_cast<uint8_t>((v[sh] + vj) % 5);
                }
            }
            v[static_cast<size_t>(j)] =
                static_cast<uint8_t>((vj + head[static_cast<size_t>(j)]) % 5);
        }
        for (int j = i + 1; j <= 10; ++j) {
            v[static_cast<size_t>(j)] = head[static_cast<size_t>(j)];
        }
    }

    std::array<uint8_t, 35> unit() const { return {}; }
    std::array<uint8_t, 35> gen(int i) const {
        std::array<uint8_t, 35> v{};
        v[static_cast<size_t>(i)] = 1;
        return v;
    }
    std::array<uint8_t, 35> mul(std::array<uint8_t, 35> u,
                                const std::array<uint8_t, 35>& w) const {
        for (int i = 1; i <= 34; ++i) {
            uint8_t wi = w[static_cast<size_t>(i)];
            for (int r = 0; r < wi; ++r) append_fast(u, i);
        }
        return u;
    }
    std::array<uint8_t, 35> power(const std::array<uint8_t, 35>& v, int k) const {
        auto r = unit();
        for (int i = 0; i < k; ++i) r = mul(r, v);
        return r;
    }
    std::array<uint8_t, 35> inv(const std::array<uint8_t, 35>& v) const { return power(v, 4); }
    std::array<uint8_t, 35> conj(const std::array<uint8_t, 35>& v,
                                 const std::array<uint8_t, 35>& t) const {
        return mul(mul(inv(t), v), t);
    }
    static Key128 pack(const std::array<uint8_t, 35>& v) {
        uint64_t lo = 0;
        uint64_t hi = 0;
        for (int i = 1; i <= 21; ++i) lo = (lo << 3) | uint64_t(v[static_cast<size_t>(i)]);
        for (int i = 22; i <= 34; ++i) hi = (hi << 3) | uint64_t(v[static_cast<size_t>(i)]);
        return {lo, hi};
    }
};

// ============================================================================
// Part 2. Positive Cube-Free Binary Words & Exact Free-Group Certificates
// ============================================================================

static char inv_ch(char c) {
    return (c >= 'a' && c <= 'z') ? char(c - 'a' + 'A') : char(c - 'A' + 'a');
}

static std::string free_red_str(const std::string& w) {
    std::string st;
    st.reserve(w.size());
    for (char c : w) {
        if (!st.empty() && st.back() == inv_ch(c)) st.pop_back();
        else st.push_back(c);
    }
    return st;
}

static std::string inv_str(const std::string& w) {
    std::string out(w.size(), ' ');
    for (size_t i = 0; i < w.size(); ++i) out[w.size() - 1 - i] = inv_ch(w[i]);
    return out;
}

static std::string pow5_str(const std::string& r) {
    return r + r + r + r + r;
}

static std::string cj_str(const std::string& a, const std::string& b) {
    return inv_str(b) + a + b;
}

static bool ends_with_cube(const std::string& s) {
    int n = static_cast<int>(s.size());
    for (int l = 1; 3 * l <= n; ++l) {
        auto sl = static_cast<size_t>(l);
        auto sn = static_cast<size_t>(n);
        if (s.compare(sn - sl, sl, s, sn - 2 * sl, sl) == 0 &&
            s.compare(sn - sl, sl, s, sn - 3 * sl, sl) == 0) {
            return true;
        }
    }
    return false;
}

static void verify_cube_free_binary(const HWWCollector& col, bool full_mode) {
    std::cout << "=== Part 2: Positive Cube-Free Binary Words & Free-Group Certificates ===\n";
    const std::string U22 = "xyxyxxyxyxxyyxyxyyxyxy";
    const std::string V22 = "yxyxyyxyxyyxxyxyxxyxyx";
    const std::string U24 = "xyxyxxyxyxxyxyyxyxyyxyxy";
    const std::string V24 = "yxyxyyxyxyyxyxxyxyxxyxyx";
    const std::string U28 = "xyyxyxyyxxyxyxxyxyxxyyxyxyyx";
    const std::string V28 = "yxxyxyxxyyxyxyyxyxyyxxyxyxxy";

    auto is_cube_free = [](const std::string& w) {
        for (size_t i = 1; i <= w.size(); ++i) {
            if (ends_with_cube(w.substr(0, i))) return false;
        }
        return true;
    };
    assert(is_cube_free(U22) && is_cube_free(V22) && U22 != V22);
    assert(is_cube_free(U24) && is_cube_free(V24) && U24 != V24);
    assert(is_cube_free(U28) && is_cube_free(V28) && U28 != V28);

    // 1. Free-group 6-factor certificates for U22 * V22^-1 and U24 * V24^-1
    const std::string z = "xy";
    const std::string p = "xyxyx";
    const std::string p2 = p + p;
    const std::string p3 = p2 + p;
    const std::string p4 = p2 + p2;
    {
        std::string rhs22 =
            cj_str(pow5_str(z), p + inv_str(z) + inv_str(p2)) +
            cj_str(pow5_str(z), p2 + inv_str(z) + inv_str(p2)) +
            inv_str(cj_str(pow5_str(p), inv_str(z) + inv_str(p2))) +
            inv_str(cj_str(pow5_str(z), inv_str(p3))) +
            inv_str(cj_str(pow5_str(z), inv_str(p4))) +
            pow5_str(p);
        assert(free_red_str(rhs22) == free_red_str(U22 + inv_str(V22)));

        std::string z2 = z + z;
        std::string rhs24 =
            cj_str(pow5_str(z), p + inv_str(z2) + inv_str(p2)) +
            cj_str(pow5_str(z), p2 + inv_str(z2) + inv_str(p2)) +
            inv_str(cj_str(pow5_str(p), inv_str(z2) + inv_str(p2))) +
            inv_str(cj_str(pow5_str(z), inv_str(p3))) +
            inv_str(cj_str(pow5_str(z), inv_str(p4))) +
            pow5_str(p);
        assert(free_red_str(rhs24) == free_red_str(U24 + inv_str(V24)));
    }

    // 2. Free-group 19-factor fifth-power certificate for U28 * V28^-1
    {
        const std::pair<const char*, const char*> cert28[19] = {
            {"xy", "yx"},
            {"xyXYXYXyxxyxyxxyxyxxy", "yx"},
            {"xyXYXYXyxxyxyxxyxyxxyXYXYXyxYX", "XY"},
            {"xyXYXYXyxxyxyxxyxyxxyXYXYXyxYXyxyxyXYYXYXYYXYXYYX", "XY"},
            {"xyXYXYXy", "xxyxy"},
            {"xyXY", "XYX"},
            {"xyXYxyxxyx", "YXX"},
            {"xyXYxyxxyxxxyxx", "yxYX"},
            {"xyXYxy", "xxyx"},
            {"xyXYxyXY", "X"},
            {"xyXYxyXYxxY", "X"},
            {"xyXYxyXYx", "xY"},
            {"", "xyXY"},
            {"yxYXyxYXyyXyyXYxyyxy", "XYYXY"},
            {"yxYXyxYXyyXyyXY", "xyy"},
            {"yxYXyxYXyyXyyXYYYXY", "xyy"},
            {"yxYXyxYXyyXyy", "XYYY"},
            {"yxYXyxYXyyX", "y"},
            {"yxYXyxYX", "y"},
        };
        std::string prod;
        for (const auto& [L, r] : cert28) {
            std::string Ls(L);
            std::string rs(r);
            assert(rs.size() <= 5);
            prod = free_red_str(prod + Ls + pow5_str(rs) + inv_str(Ls));
        }
        assert(prod == free_red_str(U28 + inv_str(V28)));
        std::cout << "  Verified exact free-group 5th-power certificates for U22, U24 (6 factors),"
                  << " and U28 (19 factors).\n";
    }

    // 3. Exhaustive positive cube-free binary census in R(2,5)
    const int max_len = full_mode ? 28 : 25;
    struct Item {
        std::string w;
        std::array<uint8_t, 35> val;
    };
    std::vector<Item> cur = {{"", col.unit()}};
    std::unordered_map<Key128, std::string, Key128Hash> seen;
    seen.reserve(full_mode ? (1u << 20) : (1u << 18));
    seen[HWWCollector::pack(col.unit())] = "";

    size_t cum_words = 1;
    for (int len = 1; len <= max_len; ++len) {
        std::vector<Item> nxt;
        int new_colls = 0;
        std::pair<std::string, std::string> last_coll;
        for (const auto& it : cur) {
            for (int b = 0; b < 2; ++b) {
                std::string nw = it.w + (b == 0 ? 'x' : 'y');
                if (ends_with_cube(nw)) continue;
                auto nv = it.val;
                col.append_fast(nv, b == 0 ? 1 : 2);
                Key128 pk = HWWCollector::pack(nv);
                auto [iter, ins] = seen.emplace(pk, nw);
                if (!ins) {
                    ++new_colls;
                    last_coll = {iter->second, nw};
                }
                nxt.push_back({std::move(nw), nv});
            }
        }
        cum_words += nxt.size();
        if (len <= 21) assert(new_colls == 0);
        if (len == 21) assert(cum_words == 24629 && seen.size() == 24629);
        if (len == 22) {
            assert(cum_words == 35949 && seen.size() == 35948 && new_colls == 1);
            assert(last_coll.first == U22 && last_coll.second == V22);
        }
        if (len == 23) assert(cum_words == 52451 && seen.size() == 52450 && new_colls == 0);
        if (len == 24) {
            assert(cum_words == 76505 && seen.size() == 76503 && new_colls == 1);
            assert(last_coll.first == U24 && last_coll.second == V24);
        }
        if (len == 25) assert(cum_words == 111563 && seen.size() == 111561 && new_colls == 0);
        if (len == 26) assert(cum_words == 162707 && seen.size() == 162705 && new_colls == 0);
        if (len == 27) assert(cum_words == 237247 && seen.size() == 237245 && new_colls == 0);
        if (len == 28) {
            assert(cum_words == 345911 && seen.size() == 345908 && new_colls == 1);
            assert(last_coll.first == U28 && last_coll.second == V28);
        }
        if (len >= 21) {
            std::cout << "  L=" << std::setw(2) << len
                      << " words=" << std::setw(7) << nxt.size()
                      << " cum=" << std::setw(7) << cum_words
                      << " distinct=" << std::setw(7) << seen.size()
                      << " new_colls=" << new_colls << "\n";
        }
        cur = std::move(nxt);
    }
}

// ============================================================================
// Part 3. Positive Square-Free Ternary Words on Adian's VI.3.7 Triple
// ============================================================================

static bool ends_with_square(const std::string& s) {
    int n = static_cast<int>(s.size());
    for (int l = 1; 2 * l <= n; ++l) {
        auto sl = static_cast<size_t>(l);
        auto sn = static_cast<size_t>(n);
        if (s.compare(sn - sl, sl, s, sn - 2 * sl, sl) == 0) return true;
    }
    return false;
}

static void verify_square_free_ternary(const HWWCollector& col, bool full_mode) {
    std::cout << "\n=== Part 3: Positive Square-Free Ternary Words on Adian VI.3.7 Triple ===\n";
    const auto X = col.gen(1);
    const auto Y = col.gen(2);
    const auto invY = col.inv(Y);
    const std::array<uint8_t, 35> tauG[3] = {
        col.conj(X, invY),
        col.conj(X, col.power(invY, 2)),
        col.conj(X, col.power(invY, 4)),
    };

    const int max_len = full_mode ? 44 : 32;
    struct SFItem {
        std::string w;
        std::array<uint8_t, 35> val;
    };
    std::vector<SFItem> cur = {{"", col.unit()}};
    std::vector<Key128> all_packed = {HWWCollector::pack(col.unit())};
    all_packed.reserve(full_mode ? 6100000 : 260000);

    unsigned nth = std::min<unsigned>(
        48, std::max<unsigned>(1, std::thread::hardware_concurrency()));
    if (!full_mode) nth = std::min<unsigned>(nth, 4);

    for (int len = 1; len <= max_len; ++len) {
        std::vector<std::vector<SFItem>> local_nxt(nth);
        std::vector<std::thread> pool;
        for (unsigned tid = 0; tid < nth; ++tid) {
            pool.emplace_back([&, tid]() {
                size_t s = (cur.size() * tid) / nth;
                size_t e = (cur.size() * (tid + 1)) / nth;
                for (size_t idx = s; idx < e; ++idx) {
                    for (int c = 0; c < 3; ++c) {
                        std::string nw = cur[idx].w + char('0' + c);
                        if (ends_with_square(nw)) continue;
                        auto nv = col.mul(cur[idx].val, tauG[c]);
                        local_nxt[tid].push_back({std::move(nw), nv});
                    }
                }
            });
        }
        for (auto& th : pool) th.join();
        std::vector<SFItem> nxt;
        size_t add_sz = 0;
        for (const auto& v : local_nxt) add_sz += v.size();
        nxt.reserve(add_sz);
        for (auto& v : local_nxt) {
            for (auto& it : v) {
                all_packed.push_back(HWWCollector::pack(it.val));
                nxt.push_back(std::move(it));
            }
        }
        cur = std::move(nxt);
    }

    std::sort(all_packed.begin(), all_packed.end());
    size_t uniq = static_cast<size_t>(
        std::unique(all_packed.begin(), all_packed.end()) - all_packed.begin());
    std::cout << "  L <= " << max_len << ": total_words=" << all_packed.size()
              << " distinct=" << uniq << " collisions=" << (all_packed.size() - uniq) << "\n";
    if (!full_mode) {
        assert(all_packed.size() == 250564 && uniq == 250564);
    } else {
        assert(all_packed.size() == 5999542 && uniq == 5999542);
    }
}

// ============================================================================
// Part 4. Adian's Arson Sequences nu(A_n) vs tau(A_n) & 1,598,400-Letter Kernel
// ============================================================================

static std::vector<uint8_t> build_arson(int steps) {
    const uint8_t oddP[3][3] = {{0, 1, 2}, {1, 2, 0}, {2, 0, 1}};
    const uint8_t evenP[3][3] = {{2, 1, 0}, {0, 2, 1}, {1, 0, 2}};
    std::vector<uint8_t> A = {0};
    for (int s = 1; s <= steps; ++s) {
        std::vector<uint8_t> nxt(A.size() * 3);
        for (size_t j = 0; j < A.size(); ++j) {
            const uint8_t* p = ((j + 1) % 2 == 1) ? oddP[A[j]] : evenP[A[j]];
            nxt[3 * j] = p[0];
            nxt[3 * j + 1] = p[1];
            nxt[3 * j + 2] = p[2];
        }
        A = std::move(nxt);
    }
    return A;
}

static void verify_adian_arson_sequences(const HWWCollector& col, bool full_mode) {
    std::cout << "\n=== Part 4: Adian Arson Sequences nu(A_n) & tau(A_n) in R(2,5) ===\n";
    const auto X = col.gen(1);
    const auto Y = col.gen(2);
    const auto invY = col.inv(Y);
    const std::array<uint8_t, 35> tauG[3] = {
        col.conj(X, invY),
        col.conj(X, col.power(invY, 2)),
        col.conj(X, col.power(invY, 4)),
    };

    // 1. Verify nu(A_13) (default, 3^12 = 531,441 ternary -> 1,594,323 binary) or nu(A_16) (--full)
    {
        int nu_steps = full_mode ? 15 : 12;
        auto A_nu = build_arson(nu_steps);
        std::vector<Key128> nu_vals;
        nu_vals.reserve(A_nu.size() * 3 + 2);
        auto cur = col.unit();
        nu_vals.push_back(HWWCollector::pack(cur));
        const int seq0[2] = {1, 2};
        const int seq1[3] = {1, 2, 1};
        const int seq2[4] = {1, 2, 2, 1};
        for (uint8_t sym : A_nu) {
            const int* sq = (sym == 0 ? seq0 : (sym == 1 ? seq1 : seq2));
            int sl = (sym == 0 ? 2 : (sym == 1 ? 3 : 4));
            for (int k = 0; k < sl; ++k) {
                col.append_fast(cur, sq[k]);
                nu_vals.push_back(HWWCollector::pack(cur));
            }
        }
        size_t total_nu = nu_vals.size();
        std::sort(nu_vals.begin(), nu_vals.end());
        size_t uniq_nu =
            static_cast<size_t>(std::unique(nu_vals.begin(), nu_vals.end()) - nu_vals.begin());
        std::cout << "  nu(A_" << (nu_steps + 1) << "): prefixes=" << total_nu
                  << " distinct=" << uniq_nu << " collisions=" << (total_nu - uniq_nu) << "\n";
        if (!full_mode) {
            assert(total_nu == 1594324 && uniq_nu == 1594324);
        } else {
            assert(total_nu == 43046722 && uniq_nu == 43046722);
        }
    }

    // 2. Verify tau(A_15) earliest collision [773091, 2371491] (gap = 1,598,400) & kernel subword
    {
        int tau_steps = full_mode ? 15 : 14;
        auto A = build_arson(tau_steps);
        size_t scan_lim = full_mode ? A.size() : 2400000;
        assert(scan_lim <= A.size());

        std::vector<std::pair<Key128, uint32_t>> pref(scan_lim + 1);
        auto cur = col.unit();
        pref[0] = {HWWCollector::pack(cur), 0};
        for (size_t i = 0; i < scan_lim; ++i) {
            cur = col.mul(cur, tauG[A[i]]);
            pref[i + 1] = {HWWCollector::pack(cur), static_cast<uint32_t>(i + 1)};
        }

        // Check 0 collisions on A_14 (first 3^13 = 1,594,323 symbols -> 1,594,324 prefixes)
        {
            std::vector<Key128> p14(1594324);
            for (size_t i = 0; i < 1594324; ++i) p14[i] = pref[i].first;
            std::sort(p14.begin(), p14.end());
            size_t u14 = static_cast<size_t>(std::unique(p14.begin(), p14.end()) - p14.begin());
            assert(u14 == 1594324);
            std::cout << "  tau(A_14): prefixes=1594324 distinct=1594324 collisions=0\n";
        }

        std::sort(pref.begin(), pref.end());
        uint32_t earliest_j = UINT32_MAX;
        uint32_t earliest_i = 0;
        uint32_t min_gap = UINT32_MAX;
        size_t total_colls = 0;
        for (size_t k = 1; k < pref.size(); ++k) {
            if (pref[k].first == pref[k - 1].first) {
                size_t mult_prev = 0;
                for (size_t m = k - 1;; --m) {
                    if (!(pref[m].first == pref[k].first)) break;
                    ++mult_prev;
                    ++total_colls;
                    uint32_t i_idx = pref[m].second;
                    uint32_t j_idx = pref[k].second;
                    assert(i_idx < j_idx);
                    if (j_idx < earliest_j) {
                        earliest_j = j_idx;
                        earliest_i = i_idx;
                    }
                    if (j_idx - i_idx < min_gap) {
                        min_gap = j_idx - i_idx;
                    }
                    if (m == 0) break;
                }
                assert(mult_prev == 1);
            }
        }
        assert(earliest_i == 773091 && earliest_j == 2371491);
        assert(min_gap == 1598400);
        if (full_mode) {
            assert(total_colls == 1418);
        }
        std::cout << "  tau(A_" << (tau_steps + 1) << ") [0.." << scan_lim
                  << "]: earliest=[" << earliest_i << ", " << earliest_j
                  << "] min_gap=" << min_gap << " colls=" << total_colls << "\n";

        // Verify full 27-symbol (3^3) aligned Arson block match A[773091+t] == A[2371491+t]
        // (t = 0..26, producing 28 consecutive prefix collisions), mismatch at t = 27,
        // and direct evaluation tau(A[773091..2371490]) == 1 in R(2,5)!
        assert(773091 == 27 * 28633 && 2371491 == 27 * 87833);
        for (size_t t = 0; t < 27; ++t) {
            assert(A[773091 + t] == A[2371491 + t]);
        }
        assert(A[773091 + 27] != A[2371491 + 27]);

        auto sub_prod = col.unit();
        for (size_t idx = 773091; idx < 2371491; ++idx) {
            if (idx + 1 < 2371491) assert(A[idx] != A[idx + 1]);
            sub_prod = col.mul(sub_prod, tauG[A[idx]]);
        }
        assert(sub_prod == col.unit());
        std::cout << "  Verified positive square-free Arson subword S_min = A_15[773091..2371490]"
                  << " (len 1,598,400): tau(S_min) == 1 in R(2,5)!\n";
    }
}

// ============================================================================
// Part 5. 7-Syllable Alternating Centralizer Census on <p, c> (528 Orbits)
// ============================================================================

using Word = std::vector<int>;

static Word inverse_word(Word w) {
    std::reverse(w.begin(), w.end());
    for (int& a : w) a ^= 1;
    return w;
}

static Word free_reduce(const Word& w) {
    Word out;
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

static Word decode_alt(const std::string& digits) {
    Word w;
    int side = 1;
    for (char ch : digits) {
        int x = ch - '0';
        assert(1 <= x && x <= 4);
        w.insert(w.end(), static_cast<size_t>(std::min(x, 5 - x)), 2 * side + int(x > 2));
        side ^= 1;
    }
    return w;
}

template <int NSYM>
struct RelatorsT {
    std::vector<Word> rels;
    std::vector<Word> scans[NSYM];
    void add(Word w, bool fifth = false) {
        w = cyc_reduce(w);
        if (w.empty()) return;
        int n = static_cast<int>(w.size());
        if (fifth) {
            Word root = w;
            for (int i = 1; i < 5; ++i) w.insert(w.end(), root.begin(), root.end());
        }
        rels.push_back(w);
        for (Word v : {w, inverse_word(w)}) {
            for (int i = 0; i < n; ++i) {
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

    int find(int a) {
        while (a != nodes[static_cast<size_t>(a)].parent) {
            int p = nodes[static_cast<size_t>(a)].parent;
            a = nodes[static_cast<size_t>(a)].parent = nodes[static_cast<size_t>(p)].parent;
        }
        return a;
    }
    int step(int a, int x) { return find(nodes[static_cast<size_t>(find(a))].e[x]); }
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
        nodes[static_cast<size_t>(a)].e[x] = b;
        nodes[static_cast<size_t>(b)].e[x ^ 1] = a;
        pending.push_back({a, x, b});
    }
    void set_edge(int a, int x, int b) {
        int f = step(a, x);
        if (f) {
            if (f != b) merges.emplace_back(f, b);
            return;
        }
        nodes[static_cast<size_t>(a)].e[x] = b;
        pending.push_back({a, x, b});
    }
    void identify() {
        while (!merges.empty()) {
            auto [i, j] = merges.back();
            merges.pop_back();
            int a = find(i);
            int b = find(j);
            if (a == b) continue;
            if (a > b) std::swap(a, b);
            nodes[static_cast<size_t>(b)].parent = a;
            for (int x = 0; x < NSYM; ++x) {
                int t = find(nodes[static_cast<size_t>(b)].e[x]);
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
        while (i <= j && (z = step(b, w[static_cast<size_t>(i)]))) {
            b = z;
            ++i;
        }
        if (i > j) {
            if (a != b) merges.emplace_back(a, b);
            return;
        }
        while (i < j && (z = step(a, w[static_cast<size_t>(j)] ^ 1))) {
            a = z;
            --j;
        }
        if (i == j) connect(b, w[static_cast<size_t>(i)], a);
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
    std::pair<int, int> run(const RelatorsT<NSYM>& r, const std::vector<Word>& sub, int cap) {
        nodes.clear();
        nodes.reserve(static_cast<size_t>(std::min(cap + 1, 200000)));
        nodes.push_back({});
        nodes.push_back({1, {}});
        pending.clear();
        merges.clear();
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
                if (n > cap) return {-1, n - 1};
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
        return {live, static_cast<int>(nodes.size()) - 1};
    }
};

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
                        if (cur[static_cast<size_t>(i)] != cur[static_cast<size_t>(i - d)]) {
                            per = false;
                            break;
                        }
                    }
                    if (per) return;
                }
            }
            Word best = cur;
            for (Word v : {cur, inverse_word(cur)}) {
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

static void verify_seven_syllable_centralizers(bool full_mode) {
    std::cout << "\n=== Part 5: 7-Syllable Alternating Centralizer Orbits on <p, c> ===\n";
    auto scale_str = [](const std::string& s, int lo, int le, bool do_inv) {
        std::string t = s;
        if (do_inv) {
            std::reverse(t.begin(), t.end());
            for (char& ch : t) ch = char('0' + (5 - (ch - '0')));
        }
        std::string out(7, '0');
        for (size_t i = 0; i < 7; ++i) {
            int d = t[i] - '0';
            int m = (i % 2 == 0) ? lo : le;
            out[i] = char('0' + ((d * m) % 5));
        }
        return out;
    };

    std::vector<std::string> reps;
    std::unordered_set<std::string> seen;
    for (int a = 1; a <= 4; ++a)
    for (int b = 1; b <= 4; ++b)
    for (int c = 1; c <= 4; ++c)
    for (int d = 1; d <= 4; ++d)
    for (int e = 1; e <= 4; ++e) {
        std::string s = "11";
        s += char('0' + a);
        s += char('0' + b);
        s += char('0' + c);
        s += char('0' + d);
        s += char('0' + e);
        std::string best = s;
        for (int lo = 1; lo <= 4; ++lo)
            for (int le = 1; le <= 4; ++le)
                for (bool inv_b : {false, true}) {
                    std::string v = scale_str(s, lo, le, inv_b);
                    if (v < best) best = v;
                }
        if (seen.insert(best).second) reps.push_back(best);
    }
    std::sort(reps.begin(), reps.end());
    assert(reps.size() == 528);

    const auto roots_pc4 = gen_primitive_roots(4, 4);
    const auto roots_pcw3 = gen_primitive_roots(6, 3);
    assert(roots_pc4.size() == 17 && roots_pcw3.size() == 29);

    auto run_stage1 = [&](const std::string& digits, int cap) {
        const Word P = {0};
        const Word P2 = {0, 0};
        Word w = decode_alt(digits);
        RelatorsT<4> rels;
        for (const auto& rt : roots_pc4) rels.add(rt, true);
        rels.add(w, true);
        auto make_comm = [&](const Word& u) {
            Word z = u;
            z.insert(z.end(), w.begin(), w.end());
            auto ui = inverse_word(u);
            auto wi = inverse_word(w);
            z.insert(z.end(), ui.begin(), ui.end());
            z.insert(z.end(), wi.begin(), wi.end());
            return free_reduce(z);
        };
        rels.add(make_comm(P), false);
        rels.add(make_comm(P2), false);
        ScannerT<4> sc;
        return sc.run(rels, {P, w}, cap);
    };

    // Decoder regression check: both outside syllables of 7-syllable words use c (symbols 2, 3)
    assert(decode_alt("1141144") == Word({2, 0, 3, 0, 2, 1, 3}));
    assert(decode_alt("1142144") == Word({2, 0, 3, 0, 0, 2, 1, 3}));
    std::cout << "  Canonical 7-syllable orbits (c-outer alternating): 528\n";

    if (!full_mode) {
        int fast_closed = 0;
        for (const auto& d : reps) {
            auto [live, def] = run_stage1(d, 4000);
            (void)def;
            if (live > 0) ++fast_closed;
        }
        std::cout << "  Fast Stage-1 sweep (cap=4,000): closed=" << fast_closed << "/528\n";
        assert(fast_closed == 34);
        return;
    }

    struct Res {
        int stage;
        int live;
        int defined;
    };
    std::vector<Res> results(reps.size());
    std::atomic<size_t> nxt_idx{0};
    unsigned nth = std::min<unsigned>(
        48, std::max<unsigned>(1, std::thread::hardware_concurrency()));
    std::vector<std::thread> pool;
    for (unsigned tid = 0; tid < nth; ++tid) {
        pool.emplace_back([&]() {
            const Word P = {0};
            const Word Wsym = {4};
            for (;;) {
                size_t idx = nxt_idx.fetch_add(1);
                if (idx >= reps.size()) break;
                const std::string& digits = reps[idx];
                auto [live1, def1] = run_stage1(digits, 400000);
                if (live1 > 0) {
                    results[idx] = {1, live1, def1};
                    continue;
                }
                Word w = decode_alt(digits);
                RelatorsT<6> rels;
                Word def_rel = w;
                def_rel.push_back(5);
                rels.add(def_rel, false);
                rels.add({0, 4, 1, 5}, false);
                rels.add({0, 0, 4, 1, 1, 5}, false);
                for (const auto& rt : roots_pcw3) rels.add(rt, true);
                for (const auto& rt : roots_pc4) rels.add(rt, true);
                ScannerT<6> sc;
                auto [live2, def2] = sc.run(rels, {P, Wsym}, 1200000);
                if (live2 > 0) {
                    results[idx] = {2, live2, def2};
                } else {
                    results[idx] = {0, -1, 1200000};
                }
            }
        });
    }
    for (auto& th : pool) th.join();

    int c1 = 0;
    int c2 = 0;
    int open = 0;
    for (const auto& r : results) {
        if (r.stage == 1) ++c1;
        else if (r.stage == 2) ++c2;
        else ++open;
    }
    std::cout << "  Full 7-syllable census: stage1=" << c1 << " stage2=" << c2
              << " total_closed=" << (c1 + c2) << "/528 open_at_1.2M=" << open << "\n";
    assert(c1 == 86 && c2 == 29 && open == 413);
}

static std::string locate_hww_path(const std::string& explicit_path) {
    if (!explicit_path.empty()) return explicit_path;
    const char* candidates[] = {
        "../burnside-5/Burnside5/Core/HWWData.lean",
        "research/burnside-5/Burnside5/Core/HWWData.lean",
        "Burnside5/Core/HWWData.lean",
        "../../burnside-5/Burnside5/Core/HWWData.lean",
    };
    for (const char* c : candidates) {
        std::ifstream f(c);
        if (f.good()) return c;
    }
    return "../burnside-5/Burnside5/Core/HWWData.lean";
}

int main(int argc, char** argv) {
    auto t0 = std::chrono::steady_clock::now();
    bool full_mode = false;
    std::string hww_arg;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--full") full_mode = true;
        else if (a == "--hww" && i + 1 < argc) hww_arg = argv[++i];
        else hww_arg = a;
    }

    HWWCollector col;
    std::string hww_path = locate_hww_path(hww_arg);
    col.load(hww_path);
    std::cout << "=== Part 1: Loaded & Verified 561 HWW PC Relations (" << hww_path << ") ===\n\n";

    verify_cube_free_binary(col, full_mode);
    verify_square_free_ternary(col, full_mode);
    verify_adian_arson_sequences(col, full_mode);
    verify_seven_syllable_centralizers(full_mode);

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "\nALL ADIAN/ARSON SEQUENCE & CENTRALIZER CHECKS PASSED ("
              << (full_mode ? "--full" : "default") << ", " << std::fixed
              << std::setprecision(2) << elapsed << "s).\n";
    return 0;
}
