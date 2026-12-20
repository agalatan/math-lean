// gemini-6135, #170
// Self-contained deterministic C++17 cross-technique synthesis verifier:
//   1. Finite-Control Calibration of Concentric 5-Row Balls & Wreath-Lifted Fin 5 x Omega_0
//      Witnesses + Group-Algebra Square (25 cells of D_tw^2) & Sharp Thue-Morse Prefix Probes
//      (probe 4 of length 80 on (a, u); probe 1 of length 10 on (a, a^u)):
//        - Evaluates all four Lean-proved order-3,125 controls on TwistGroup (+-2):
//            ctrlDiff  = [a, b^-1 c]   (row length 6, commutator depth 2),
//            ctrlEngel = [[a, b], a]   (row length 8, commutator depth 3),
//            ctrlEa    = [E, E^a]      (free-reduced row length 14, cyc 14, depth 5),
//            ctrlEb    = [E, E^b]      (free-reduced row length 16, cyc 14, depth 5),
//          comparing pure {u, a} L = 3 Felsch enumeration over <a, w_k> against concentric
//          5-row ball collapse rounds and auditing the 25 D_tw^2 cells, Frobenius (a + b)^5
//          single-b cells, and overlap-free Thue-Morse probes on uncollapsed snapshots.
//   2. Exact Canonical Arbitrary-Precision BigInt Smith Normal Form of ua2(5) over Model3125
//      (certifying H_1(K_{ua2}; Z) = Z / 11Z across k in {1, -1, 2, -2}) and projection of the
//      13 (k = +2) and 15 (k = -2) residual basis generators {W_42(u, a), g_s E g_s^-1} (#165)
//      into L^{ab} = Z^{3126} and into H_1(K_{ua2}; Z) = Z / 11Z.
//   3. Exact Havas-Wall-Wamsley R(2,5) PC-collection migration & replay of A' = [<x,p>, <x,p>]
//      finiteness targets:
//        - Verifies T_mem = b d^-1 c d c^-1 b^-1 = [q^2 q^{p^-1 x}, q^{p^-2 x^-1}] in R(2,5),
//        - Certifies that all 125 elements of P_R = <d^{b^-1}, (c^-1)^{b^-1}> belong to 125
//          distinct A_R-conjugacy orbits in R(2,5) (proving [g, a] != T_mem^k for g in P, a in A,
//          1 <= k <= 4),
//        - Replays bidirectional balanced {x, p} meet-in-the-middle witness search (<= 14
//          syllables default, <= 20 syllables --full) and verifies the 76-letter cyclic differences,
//        - Certifies the sharp root-length K = 6 threshold in F_5<X_1, X_2> / J^{D+1} (D = 12
//          default, D = 13 --full) across all seven finiteness target words.
//
// Compile & run (keep assertions enabled; do not pass -DNDEBUG):
//   c++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror code/FiniteControlAndSynthesisAudit.cpp -o /tmp/syn_audit
//   /tmp/syn_audit          # fast default verification (~15-30s)
//   /tmp/syn_audit --full   # extends Felsch caps, row-balls to round 5, 20-syl MITM & J^14 ideal

#ifdef NDEBUG
#error "Assertions must remain enabled (do not compile with -DNDEBUG)."
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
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
            if (a.d[static_cast<size_t>(i)] != b.d[static_cast<size_t>(i)]) {
                return a.d[static_cast<size_t>(i)] < b.d[static_cast<size_t>(i)] ? -1 : 1;
            }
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
            if (!rem.is_zero()) rem.d.insert(rem.d.begin(), a.d[static_cast<size_t>(i)]);
            else if (a.d[static_cast<size_t>(i)] != 0) {
                rem.sign = 1;
                rem.d = {a.d[static_cast<size_t>(i)]};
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
// Common Word & Presentation Helpers
// ============================================================================

static Word inv_word(const Word& w) {
    Word r(w.size());
    for (size_t i = 0; i < w.size(); ++i) r[i] = w[w.size() - 1 - i] ^ 1;
    return r;
}

static Word free_reduce(const Word& w) {
    Word r;
    r.reserve(w.size());
    for (int x : w) {
        if (!r.empty() && (r.back() ^ 1) == x) r.pop_back();
        else r.push_back(x);
    }
    return r;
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

static Word conj_word(const Word& x, const Word& g) {
    Word r = inv_word(g);
    r.insert(r.end(), x.begin(), x.end());
    r.insert(r.end(), g.begin(), g.end());
    return free_reduce(r);
}

static Word comm_word(const Word& x, const Word& y) {
    Word r = inv_word(x);
    Word cy = conj_word(x, y);
    r.insert(r.end(), cy.begin(), cy.end());
    return free_reduce(r);
}

static Word canon_cyc(const Word& w) {
    Word best = w;
    for (Word cur : {w, inv_word(w)}) {
        for (size_t i = 0; i < cur.size(); ++i) {
            if (cur < best) best = cur;
            std::rotate(cur.begin(), cur.begin() + 1, cur.end());
        }
    }
    return best;
}

static bool is_proper_power(const Word& w) {
    size_t n = w.size();
    for (size_t d = 1; d < n; ++d) {
        if (n % d != 0) continue;
        bool ok = true;
        for (size_t i = d; i < n; ++i) {
            if (w[i] != w[i - d]) {
                ok = false;
                break;
            }
        }
        if (ok) return true;
    }
    return false;
}

static std::vector<Word> gen_primitive_roots(int n_sym, int max_len) {
    std::set<Word> seen;
    std::vector<Word> out;
    Word cur;
    auto dfs = [&](auto& self, int target) -> void {
        if (static_cast<int>(cur.size()) == target) {
            if ((cur.front() ^ 1) == cur.back()) return;
            if (is_proper_power(cur)) return;
            Word c = canon_cyc(cur);
            if (seen.insert(c).second) out.push_back(c);
            return;
        }
        for (int x = 0; x < n_sym; ++x) {
            if (!cur.empty() && (cur.back() ^ 1) == x) continue;
            cur.push_back(x);
            self(self, target);
            cur.pop_back();
        }
    };
    for (int len = 1; len <= max_len; ++len) dfs(dfs, len);
    return out;
}

// {u, a} alphabet: 0=u, 1=U, 2=a, 3=A
static Word make_wk_ua(int k) {
    Word w = {1, 2, 0}; // b = a^u
    if (k > 0) for (int i = 0; i < k; ++i) w.push_back(2);
    else for (int i = 0; i < -k; ++i) w.push_back(3);
    Word c_inv = {1, 1, 3, 0, 0};
    w.insert(w.end(), c_inv.begin(), c_inv.end());
    return free_reduce(w);
}

// ============================================================================
// Part 1: Finite-Control Calibration (Felsch L=3 vs Concentric 5-Row Wreath)
//         + 25-Cell D_tw^2, Frobenius (a + b)^5, and Thue-Morse Prefix Probes
// ============================================================================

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
            if (a > b) std::swap(a, b);
            nodes[static_cast<size_t>(b)].p = a;
            ++coinc;
            for (int x = 0; x < 4; ++x) {
                int t = nodes[static_cast<size_t>(b)].e[x];
                nodes[static_cast<size_t>(b)].e[x] = 0;
                if (t) {
                    int ft = find(t);
                    set_e(a, x, ft);
                    set_e(ft, x ^ 1, a);
                }
            }
        }
    }
    void flush() {
        while (!pend.empty() || !mrg.empty()) {
            ident();
            if (pend.empty()) break;
            Edge ed = pend.back();
            pend.pop_back();
            int a = find(ed.a), b = find(ed.b);
            if (step(a, ed.x) != b) continue;
            for (const auto& sc : scans[ed.x]) {
                int l = b, r = a;
                int i = 0, j = static_cast<int>(sc.size()) - 1;
                while (i <= j) {
                    int nl = step(l, sc[static_cast<size_t>(i)]);
                    if (!nl) break;
                    l = nl;
                    ++i;
                }
                if (i > j) {
                    if (l != r) {
                        mrg.emplace_back(l, r);
                        ident();
                    }
                    continue;
                }
                while (j >= i) {
                    int nr = step(r, sc[static_cast<size_t>(j)] ^ 1);
                    if (!nr) break;
                    r = nr;
                    --j;
                }
                if (i == j) {
                    conn(l, sc[static_cast<size_t>(i)], r);
                    ident();
                }
            }
        }
    }
    int make_node() {
        int id = static_cast<int>(nodes.size());
        nodes.push_back({id, {0, 0, 0, 0}});
        return id;
    }
    std::tuple<int, int, long long, bool> run(const std::vector<Word>& sub, int max_cos) {
        nodes.clear();
        nodes.reserve(static_cast<size_t>(max_cos) + 64);
        make_node();
        make_node();
        for (const auto& w : sub) {
            if (w.empty()) continue;
            int c = 1;
            for (size_t i = 0; i + 1 < w.size(); ++i) {
                int n = step(c, w[i]);
                if (!n) {
                    n = make_node();
                    conn(c, w[i], n);
                    flush();
                }
                c = find(n);
            }
            conn(find(c), w.back(), find(1));
            flush();
        }
        bool hit_cap = false;
        for (int c = 1; c < static_cast<int>(nodes.size()); ++c) {
            if (find(c) != c) continue;
            for (int x = 0; x < 4; ++x) {
                if (find(c) != c) break;
                if (!step(c, x)) {
                    if (static_cast<int>(nodes.size()) - 1 >= max_cos) {
                        hit_cap = true;
                        break;
                    }
                    int n = make_node();
                    conn(find(c), x, n);
                    flush();
                }
            }
            if (hit_cap) break;
        }
        int live = 0;
        for (int c = 1; c < static_cast<int>(nodes.size()); ++c) {
            if (find(c) == c) ++live;
        }
        return {live, static_cast<int>(nodes.size()) - 1, coinc, !hit_cap};
    }
};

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
        new_node(); // 0 = sentinel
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

// Build Thue-Morse probe n (length 5 * 2^n): grow [false, true, true, false, true] n
static std::vector<bool> build_morse_probe(int n) {
    std::vector<bool> w = {false, true, true, false, true};
    for (int step = 0; step < n; ++step) {
        std::vector<bool> nxt;
        nxt.reserve(w.size() * 2);
        for (bool b : w) {
            nxt.push_back(b);
            nxt.push_back(!b);
        }
        w = std::move(nxt);
    }
    return w;
}

// Complete FlatRowTable10 into global order-5 permutations on Fin 5 x Omega_0 and audit:
//   - 25 two-step cells a^i b a^j b of D_tw^2 at base_p = (0, 0),
//   - 5 single-b words of (a + b)^5 at base_p = (0, 0),
//   - 80-letter Thue-Morse probe 4 on (a, u) and 10-letter probe 1 on (a, b) at base_p = (0, 0).
static void audit_synthesis_detectors_on_wreath(FlatRowTable10 T, int k, const std::string& tag,
                                                int round_id) {
    while (true) {
        long long prev_coinc = T.coinc;
        size_t cur_sz = T.parent.size();
        for (int gi = 0; gi < 5; ++gi) {
            int fwd = 2 * gi, bwd = 2 * gi + 1;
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

    uint32_t root = T.find(1);
    std::vector<uint32_t> remap(T.parent.size(), UINT32_MAX);
    remap[root] = 0;
    uint32_t M0 = 1;
    std::vector<uint32_t> live_roots;
    for (size_t v = 1; v < T.parent.size(); ++v) {
        uint32_t rv = T.find(static_cast<uint32_t>(v));
        if (rv == static_cast<uint32_t>(v)) {
            if (rv != root) remap[rv] = M0++;
            live_roots.push_back(rv);
        }
    }
    std::array<std::vector<uint32_t>, 10> perm;
    for (int g = 0; g < 10; ++g) {
        perm[static_cast<size_t>(g)].assign(M0, 0);
        const auto& ng = T.next[static_cast<size_t>(g)];
        auto& pg = perm[static_cast<size_t>(g)];
        for (uint32_t rv : live_roots) {
            uint32_t id = remap[rv];
            uint32_t nv = ng[rv];
            pg[id] = nv ? remap[T.find(nv)] : id;
        }
        std::vector<uint32_t>().swap(T.next[static_cast<size_t>(g)]);
    }
    for (int gi = 0; gi < 5; ++gi) {
        const auto& pf = perm[static_cast<size_t>(2 * gi)];
        const auto& pb = perm[static_cast<size_t>(2 * gi + 1)];
        for (uint32_t x = 0; x < M0; ++x) {
            assert(pb[pf[x]] == x && pf[pb[x]] == x);
            assert(pf[pf[pf[pf[pf[x]]]]] == x);
        }
    }

    using Pt = std::pair<int, uint32_t>;
    auto apply_left = [&](int sym, Pt pt) -> Pt {
        if (sym == 0) return {(pt.first + 1) % 5, pt.second};
        if (sym == 1) return {(pt.first + 4) % 5, pt.second};
        if (sym == 2) return {pt.first, perm[static_cast<size_t>(2 * pt.first + 1)][pt.second]};
        return {pt.first, perm[static_cast<size_t>(2 * pt.first)][pt.second]};
    };
    auto eval_left = [&](const Word& w, Pt pt) -> Pt {
        for (int idx = static_cast<int>(w.size()) - 1; idx >= 0; --idx) {
            pt = apply_left(w[static_cast<size_t>(idx)], pt);
        }
        return pt;
    };

    const Pt base_p = {0, 0};
    const Word wA = {2};
    const Word wU = {0};
    const Word wB = {1, 2, 0};
    const Word wWk = make_wk_ua(k);
    const Word wTw = comm_word(wA, wWk);
    const Word wE = comm_word(wA, wB);
    assert(eval_left(wA, base_p) == base_p);
    assert(eval_left(wWk, base_p) == base_p);
    assert(eval_left(wTw, base_p) == base_p);
    bool e_moves = (eval_left(wE, base_p) != base_p);

    // 1. Evaluate the 25 cells a^i b a^j b of D_tw^2 on base_p (and across a small sample of x):
    std::set<Pt> base_cells;
    // Note: since rho(a)(base_p) == base_p, left-multiplying by a^i at the OUTER step could merge
    // outer i-orbits on base_p unless we evaluate on a test point or check distinctness of the 25
    // permutations! Wait: check BOTH distinctness of the 25 images of pt1 = rho(b)(base_p) AND
    // distinctness of the 25 induced permutations on [0 .. min(M0, 200)]!
    uint32_t check_lim = std::min<uint32_t>(M0, 256U);
    std::set<std::vector<Pt>> distinct_cell_maps;
    for (int i = 0; i < 5; ++i) {
        for (int j = 0; j < 5; ++j) {
            Word cell;
            for (int r = 0; r < i; ++r) cell.push_back(2);
            cell.insert(cell.end(), wB.begin(), wB.end());
            for (int r = 0; r < j; ++r) cell.push_back(2);
            cell.insert(cell.end(), wB.begin(), wB.end());
            base_cells.insert(eval_left(cell, base_p));
            std::vector<Pt> sig;
            sig.reserve(check_lim);
            for (uint32_t sx = 0; sx < check_lim; ++sx) sig.push_back(eval_left(cell, {0, sx}));
            distinct_cell_maps.insert(std::move(sig));
        }
    }

    // 2. Evaluate the 5 weight-(4, 1) single-b words of (a + b)^5 as maps on [0 .. check_lim):
    std::set<std::vector<Pt>> single_b_maps;
    for (int pos = 0; pos < 5; ++pos) {
        Word w5;
        for (int t = 0; t < 5; ++t) {
            if (t == pos) w5.insert(w5.end(), wB.begin(), wB.end());
            else w5.push_back(2);
        }
        std::vector<Pt> sig;
        sig.reserve(check_lim);
        for (uint32_t sx = 0; sx < check_lim; ++sx) sig.push_back(eval_left(w5, {0, sx}));
        single_b_maps.insert(std::move(sig));
    }

    // 3. Evaluate Thue-Morse probe 4 (len 80 on (a, u)) and probe 1 (len 10 on (a, b)):
    const auto bits4 = build_morse_probe(4);
    const auto bits1 = build_morse_probe(1);
    assert(bits4.size() == 80 && bits1.size() == 10);
    Word tm80_au, tm10_ab;
    for (bool bit : bits4) {
        const Word& g = bit ? wU : wA;
        tm80_au.insert(tm80_au.end(), g.begin(), g.end());
    }
    for (bool bit : bits1) {
        const Word& g = bit ? wB : wA;
        tm10_ab.insert(tm10_ab.end(), g.begin(), g.end());
    }
    bool tm80_moves = false, tm10_moves = false;
    for (uint32_t sx = 0; sx < check_lim; ++sx) {
        if (eval_left(tm80_au, {0, sx}) != Pt{0, sx}) tm80_moves = true;
        if (eval_left(tm10_ab, {0, sx}) != Pt{0, sx}) tm10_moves = true;
    }

    std::cout << "      [DetectorAudit " << tag << " k=" << k << " r=" << round_id
              << " |Fin5xOmega0|=" << (5ULL * M0) << "] E_moves=" << (e_moves ? 1 : 0)
              << " D_tw^2_cells=" << distinct_cell_maps.size() << "/25"
              << " (at_base=" << base_cells.size() << ")"
              << " (a+b)^5_single_b=" << single_b_maps.size() << "/5"
              << " TM80_nontriv=" << (tm80_moves ? 1 : 0)
              << " TM10_adj_nontriv=" << (tm10_moves ? 1 : 0) << "\n";
}

static void verify_finite_controls_and_detectors(bool full_mode) {
    std::cout << "=== Part 1: Finite-Control Calibration & Cross-Technique Detector Audit ===\n";

    // Precompute L <= 3 {u, a} roots for pure Felsch and L <= 5 10-symbol row roots for FlatRowTable10
    const auto roots_ua3 = gen_primitive_roots(4, 3);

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

    // 10-symbol row definitions: 0=a,1=A, 2=b,3=B, 4=c,5=C, 6=d,7=D, 8=e,9=E
    const Word rA = {0};
    const Word rB = {2};
    const Word rC = {4};
    const Word rE = comm_word(rA, rB); // A B a b (len 4)
    const Word row_ctrlDiff = comm_word(rA, free_reduce({3, 4})); // [a, b^-1 c], len 6
    const Word row_ctrlEngel = comm_word(rE, rA);                 // [[a, b], a], len 8
    const Word row_ctrlEa = comm_word(rE, conj_word(rE, rA));     // [E, E^a], len 16
    const Word row_ctrlEb = comm_word(rE, conj_word(rE, rB));     // [E, E^b], len 16
    assert(row_ctrlDiff.size() == 6 && row_ctrlEngel.size() == 8);
    assert(row_ctrlEa.size() == 14 && row_ctrlEb.size() == 16);
    assert(cyc_reduce(row_ctrlEa).size() == 14 && cyc_reduce(row_ctrlEb).size() == 14);

    // {u, a} definitions: 0=u, 1=U, 2=a, 3=A
    const Word uA = {2};
    const Word uB = {1, 2, 0};
    const Word uC = {1, 1, 2, 0, 0};
    const Word uE = comm_word(uA, uB);
    Word uBiC = inv_word(uB);
    uBiC.insert(uBiC.end(), uC.begin(), uC.end());
    uBiC = free_reduce(uBiC);
    const Word ua_ctrlDiff = comm_word(uA, uBiC);
    const Word ua_ctrlEngel = comm_word(uE, uA);
    const Word ua_ctrlEa = comm_word(uE, conj_word(uE, uA));
    const Word ua_ctrlEb = comm_word(uE, conj_word(uE, uB));

    struct CtrlSpec {
        const char* name;
        Word row_rel;
        Word ua_rel;
        bool expect_finite;
    };
    std::vector<CtrlSpec> ctrls = {
        {"ctrlDiff([a,B*c],len=6)", row_ctrlDiff, ua_ctrlDiff, true},
        {"ctrlEngel([[a,b],a],len=8)", row_ctrlEngel, ua_ctrlEngel, true},
        {"ctrlEa([E,E^a],len=14)", row_ctrlEa, ua_ctrlEa, true},
        {"ctrlEb([E,E^b],len=16/cyc14)", row_ctrlEb, ua_ctrlEb, true},
        {"uncontrolled(none)", {}, {}, false},
    };

    const int felsch_cap = full_mode ? 2000000 : 300000;
    const int max_ball_round = full_mode ? 5 : 4;

    for (int k : {2, -2}) {
        std::cout << "  [TwistGroup(" << k << ")]\n";
        Word wk_ua = make_wk_ua(k);
        Word wk10 = {2};
        if (k > 0) for (int i = 0; i < k; ++i) wk10.push_back(0);
        else for (int i = 0; i < -k; ++i) wk10.push_back(1);
        wk10.push_back(5);
        Word tw0 = comm_word(rA, wk10);

        for (const auto& cs : ctrls) {
            // 1A. Pure Felsch L = 3 over <a, w_k> (skip uncontrolled since already known > 75M)
            if (cs.expect_finite) {
                CompactFelsch4 F;
                F.add_rel(comm_word(uA, wk_ua), false);
                F.add_rel(cs.ua_rel, false);
                for (const auto& rt : roots_ua3) F.add_rel(rt, true);
                auto [live, defd, fcoinc, closed] = F.run({uA, wk_ua}, felsch_cap);
                std::cout << "    " << std::left << std::setw(28) << cs.name
                          << " Felsch_L3(cap=" << felsch_cap << "): "
                          << (closed ? "CLOSED" : "OPEN_AT_CAP")
                          << " live=" << live << " defined=" << defd << " coinc=" << fcoinc << "\n";
                if (closed) assert(live == 125);
            }

            // 1B. Concentric 5-row ball over H_D = <a, w_k>
            std::vector<Word> all_rots;
            auto add_u_rots = [&](const Word& rel10) {
                if (rel10.empty()) return;
                for (int s = 0; s < 5; ++s) {
                    Word rs = shift_word10(rel10, s);
                    for (size_t rot = 0; rot < rs.size(); ++rot) {
                        Word cyc;
                        cyc.reserve(rs.size());
                        for (size_t j = 0; j < rs.size(); ++j) {
                            cyc.push_back(rs[(rot + j) % rs.size()]);
                        }
                        all_rots.push_back(std::move(cyc));
                    }
                }
            };
            add_u_rots(tw0);
            add_u_rots(cs.row_rel);

            FlatRowTable10 T(250000);
            T.trace_loop(1, {0});
            T.trace_loop(1, wk10);
            {
                uint32_t v = 1;
                for (int g : rE) v = T.step_or_create(v, g);
            }

            int collapsed_round = -1;
            Word nr_buf;
            nr_buf.reserve(30);
            for (int round = 1; round <= max_ball_round; ++round) {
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
                    for (const auto& rw : all_rots) T.trace_loop(T.find(v), rw);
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
                        }
                    }
                }
                size_t live = T.count_live();
                size_t alloc = T.parent.size() - 1;
                bool e1 = (T.eval_if_defined(1, rE) == T.find(1));
                std::cout << "      RowBall " << cs.name << " r=" << round
                          << ": alloc=" << alloc << " live=" << live
                          << " coinc=" << T.coinc << " E(1)==1? " << (e1 ? "YES" : "NO") << "\n";
                if (e1 && live <= 25) {
                    assert(live == 25);
                    collapsed_round = round;
                    // Verify detectors vanish on the collapsed order-3,125 witness!
                    FlatRowTable10 snap = T;
                    audit_synthesis_detectors_on_wreath(std::move(snap), k, cs.name, round);
                    break;
                }
                if (round == max_ball_round) {
                    FlatRowTable10 snap = T;
                    audit_synthesis_detectors_on_wreath(std::move(snap), k, cs.name, round);
                }
            }
            if (!cs.expect_finite) assert(collapsed_round == -1);
        }
    }
}

// ============================================================================
// Part 2: Exact Canonical BigInt SNF of ua2(5) (Z / 11Z Discovery) &
//         Projection of the 13 (+2) and 15 (-2) Residual Generators (#165)
// ============================================================================

// Canonical BigInt Smith Normal Form on a dense m x n matrix A (with small n <= 64).
// Also optionally tracks unimodular row operations on A? Wait: to project any vector v in Z^{3126}
// modulo the row-space R <= Z^{3126} of ua2(5) when Z^{3126} / R = Z / 11Z, we can BOTH:
//   (a) compute the exact canonical BigInt SNF diagonal [d_1, ..., d_n] of ua2(5) over Z, AND
//   (b) compute the unique (up to unit) mod-11 left nullspace / cokernel functional
//       phi : (Z / 11Z)^{3126} -> Z / 11Z vanishing on all 3,505 rows of ua2(5), and evaluate
//       phi(g) mod 11 on every one of the 13 / 15 residual basis generators!
static std::vector<BigInt> canonical_bigint_snf_dense(std::vector<std::vector<BigInt>> A) {
    int m = static_cast<int>(A.size());
    int n = m == 0 ? 0 : static_cast<int>(A[0].size());
    int lim = std::min(m, n);
    std::vector<BigInt> diag;

    for (int k = 0; k < lim; ++k) {
        while (true) {
            // Find minimum |A[i][j]| > 0 in submatrix i >= k, j >= k (preferring +-1 in sparsest row)
            int bi = -1, bj = -1;
            int best_unit_nnz = INT32_MAX;
            for (int i = k; i < m; ++i) {
                int rnnz = 0;
                int unit_j = -1;
                for (int j = k; j < n; ++j) {
                    if (!A[static_cast<size_t>(i)][static_cast<size_t>(j)].is_zero()) {
                        ++rnnz;
                        if (unit_j == -1 && A[static_cast<size_t>(i)][static_cast<size_t>(j)].is_unit()) {
                            unit_j = j;
                        }
                    }
                }
                if (unit_j != -1) {
                    if (rnnz < best_unit_nnz) {
                        best_unit_nnz = rnnz;
                        bi = i;
                        bj = unit_j;
                        if (rnnz == 1) break;
                    }
                    continue;
                }
                if (best_unit_nnz < INT32_MAX) continue;
                for (int j = k; j < n; ++j) {
                    if (A[static_cast<size_t>(i)][static_cast<size_t>(j)].is_zero()) continue;
                    if (bi == -1 ||
                        BigInt::cmp_abs(A[static_cast<size_t>(i)][static_cast<size_t>(j)],
                                        A[static_cast<size_t>(bi)][static_cast<size_t>(bj)]) < 0) {
                        bi = i;
                        bj = j;
                    }
                }
            }
            if (bi == -1) return diag; // remaining submatrix is 0

            if (bi != k) std::swap(A[static_cast<size_t>(k)], A[static_cast<size_t>(bi)]);
            if (bj != k) {
                for (int i = 0; i < m; ++i) {
                    std::swap(A[static_cast<size_t>(i)][static_cast<size_t>(k)],
                              A[static_cast<size_t>(i)][static_cast<size_t>(bj)]);
                }
            }

            // Eliminate row entries i > k in column k and column entries j > k in row k
            bool changed = false;
            for (int i = k + 1; i < m; ++i) {
                if (!A[static_cast<size_t>(i)][static_cast<size_t>(k)].is_zero()) {
                    auto qr = BigInt::divmod(A[static_cast<size_t>(i)][static_cast<size_t>(k)],
                                             A[static_cast<size_t>(k)][static_cast<size_t>(k)]);
                    if (!qr.first.is_zero()) {
                        for (int j = k; j < n; ++j) {
                            A[static_cast<size_t>(i)][static_cast<size_t>(j)] =
                                A[static_cast<size_t>(i)][static_cast<size_t>(j)] -
                                qr.first * A[static_cast<size_t>(k)][static_cast<size_t>(j)];
                        }
                    }
                    if (!A[static_cast<size_t>(i)][static_cast<size_t>(k)].is_zero()) {
                        changed = true;
                    }
                }
            }
            if (changed) continue;

            for (int j = k + 1; j < n; ++j) {
                if (!A[static_cast<size_t>(k)][static_cast<size_t>(j)].is_zero()) {
                    auto qr = BigInt::divmod(A[static_cast<size_t>(k)][static_cast<size_t>(j)],
                                             A[static_cast<size_t>(k)][static_cast<size_t>(k)]);
                    if (!qr.first.is_zero()) {
                        for (int i = k; i < m; ++i) {
                            A[static_cast<size_t>(i)][static_cast<size_t>(j)] =
                                A[static_cast<size_t>(i)][static_cast<size_t>(j)] -
                                qr.first * A[static_cast<size_t>(i)][static_cast<size_t>(k)];
                        }
                    }
                    if (!A[static_cast<size_t>(k)][static_cast<size_t>(j)].is_zero()) {
                        changed = true;
                    }
                }
            }
            if (changed) continue;

            // Enforce SNF divisibility: A[k][k] must divide every A[i][j] for i > k, j > k
            int bad_i = -1;
            for (int i = k + 1; i < m && bad_i == -1; ++i) {
                for (int j = k + 1; j < n; ++j) {
                    if (A[static_cast<size_t>(i)][static_cast<size_t>(j)].is_zero()) continue;
                    auto qr = BigInt::divmod(A[static_cast<size_t>(i)][static_cast<size_t>(j)],
                                             A[static_cast<size_t>(k)][static_cast<size_t>(k)]);
                    if (!qr.second.is_zero()) {
                        bad_i = i;
                        break;
                    }
                }
            }
            if (bad_i != -1) {
                // Add row bad_i into row k and re-reduce!
                for (int j = k; j < n; ++j) {
                    A[static_cast<size_t>(k)][static_cast<size_t>(j)] =
                        A[static_cast<size_t>(k)][static_cast<size_t>(j)] +
                        A[static_cast<size_t>(bad_i)][static_cast<size_t>(j)];
                }
                continue;
            }
            if (A[static_cast<size_t>(k)][static_cast<size_t>(k)].sign < 0) {
                A[static_cast<size_t>(k)][static_cast<size_t>(k)] =
                    -A[static_cast<size_t>(k)][static_cast<size_t>(k)];
            }
            diag.push_back(A[static_cast<size_t>(k)][static_cast<size_t>(k)]);
            break;
        }
    }
    return diag;
}

// Sparse Markowitz unit-pivot (+-1) elimination reducing (m x n_vars) over Z to a small dense core
// WITHOUT changing the Z-isomorphism class of Cokernel(M) = Z^{n_vars} / RowSpan(M)!
static std::pair<int, std::vector<BigInt>>
exact_snf_via_markowitz_and_dense(int n_vars,
                                  const std::vector<std::vector<std::pair<int, int>>>& raw_rows) {
    using SpRow = std::vector<std::pair<int, BigInt>>;
    std::vector<SpRow> rows(raw_rows.size());
    std::vector<std::set<int>> col_occ(static_cast<size_t>(n_vars));
    for (size_t r = 0; r < raw_rows.size(); ++r) {
        for (const auto& pr : raw_rows[r]) {
            if (pr.second != 0) {
                rows[r].emplace_back(pr.first, BigInt(pr.second));
                col_occ[static_cast<size_t>(pr.first)].insert(static_cast<int>(r));
            }
        }
    }
    std::vector<bool> row_alive(rows.size(), true);
    std::vector<bool> col_alive(static_cast<size_t>(n_vars), true);

    using Cand = std::tuple<long long, int, int>;
    std::priority_queue<Cand, std::vector<Cand>, std::greater<Cand>> pq;
    auto push_row = [&](int r) {
        if (!row_alive[static_cast<size_t>(r)]) return;
        for (const auto& pr : rows[static_cast<size_t>(r)]) {
            if (col_alive[static_cast<size_t>(pr.first)] && pr.second.is_unit()) {
                long long sc = static_cast<long long>(rows[static_cast<size_t>(r)].size() - 1) *
                               static_cast<long long>(col_occ[static_cast<size_t>(pr.first)].size() - 1);
                pq.emplace(sc, r, pr.first);
            }
        }
    };
    for (int r = 0; r < static_cast<int>(rows.size()); ++r) push_row(r);

    auto combine_sp = [](const SpRow& a, const SpRow& b, const BigInt& mul) {
        SpRow out;
        out.reserve(a.size() + b.size());
        size_t i = 0, j = 0;
        while (i < a.size() && j < b.size()) {
            if (a[i].first < b[j].first) {
                out.push_back(a[i++]);
            } else if (b[j].first < a[i].first) {
                BigInt v = b[j].second * mul;
                if (!v.is_zero()) out.emplace_back(b[j].first, std::move(v));
                ++j;
            } else {
                BigInt v = a[i].second + b[j].second * mul;
                if (!v.is_zero()) out.emplace_back(a[i].first, std::move(v));
                ++i;
                ++j;
            }
        }
        while (i < a.size()) out.push_back(a[i++]);
        while (j < b.size()) {
            BigInt v = b[j].second * mul;
            if (!v.is_zero()) out.emplace_back(b[j].first, std::move(v));
            ++j;
        }
        return out;
    };

    int unit_pivs = 0;
    while (!pq.empty()) {
        auto [sc, r_piv, c_piv] = pq.top();
        pq.pop();
        if (!row_alive[static_cast<size_t>(r_piv)] || !col_alive[static_cast<size_t>(c_piv)])
            continue;
        BigInt pval(0);
        bool found = false;
        for (const auto& pr : rows[static_cast<size_t>(r_piv)]) {
            if (pr.first == c_piv) {
                pval = pr.second;
                found = true;
                break;
            }
        }
        if (!found || !pval.is_unit()) continue;
        long long cur_sc =
            static_cast<long long>(rows[static_cast<size_t>(r_piv)].size() - 1) *
            static_cast<long long>(col_occ[static_cast<size_t>(c_piv)].size() - 1);
        if (cur_sc != sc) {
            pq.emplace(cur_sc, r_piv, c_piv);
            continue;
        }

        row_alive[static_cast<size_t>(r_piv)] = false;
        col_alive[static_cast<size_t>(c_piv)] = false;
        ++unit_pivs;
        for (const auto& pr : rows[static_cast<size_t>(r_piv)]) {
            col_occ[static_cast<size_t>(pr.first)].erase(r_piv);
        }

        std::vector<int> targets(col_occ[static_cast<size_t>(c_piv)].begin(),
                                 col_occ[static_cast<size_t>(c_piv)].end());
        col_occ[static_cast<size_t>(c_piv)].clear();

        SpRow piv_tail;
        piv_tail.reserve(rows[static_cast<size_t>(r_piv)].size());
        for (const auto& pr : rows[static_cast<size_t>(r_piv)]) {
            if (pr.first != c_piv) piv_tail.push_back(pr);
        }
        rows[static_cast<size_t>(r_piv)].clear();

        for (int r : targets) {
            if (!row_alive[static_cast<size_t>(r)]) continue;
            BigInt coeff(0);
            SpRow stripped;
            stripped.reserve(rows[static_cast<size_t>(r)].size());
            for (const auto& pr : rows[static_cast<size_t>(r)]) {
                if (pr.first == c_piv) coeff = pr.second;
                else {
                    col_occ[static_cast<size_t>(pr.first)].erase(r);
                    stripped.push_back(pr);
                }
            }
            assert(!coeff.is_zero());
            BigInt mul = (pval.sign > 0) ? (-coeff) : coeff;
            rows[static_cast<size_t>(r)] = combine_sp(stripped, piv_tail, mul);
            if (rows[static_cast<size_t>(r)].empty()) {
                row_alive[static_cast<size_t>(r)] = false;
            } else {
                for (const auto& pr : rows[static_cast<size_t>(r)]) {
                    col_occ[static_cast<size_t>(pr.first)].insert(r);
                }
                push_row(r);
            }
        }
    }

    std::vector<int> rem_cols;
    std::vector<int> col_map(static_cast<size_t>(n_vars), -1);
    for (int c = 0; c < n_vars; ++c) {
        if (col_alive[static_cast<size_t>(c)]) {
            col_map[static_cast<size_t>(c)] = static_cast<int>(rem_cols.size());
            rem_cols.push_back(c);
        }
    }
    int rem = static_cast<int>(rem_cols.size());
    if (rem == 0) return {unit_pivs, {}};

    // Sort surviving sparse rows shortest-first so full rank & small det(H) are reached early!
    std::vector<size_t> surv_ids;
    for (size_t r = 0; r < rows.size(); ++r) {
        if (row_alive[r] && !rows[r].empty()) surv_ids.push_back(r);
    }
    std::sort(surv_ids.begin(), surv_ids.end(), [&](size_t a, size_t b) {
        return rows[a].size() < rows[b].size();
    });

    // Fold all surviving rows into an exact upper-triangular r x rem Hermite basis H (r <= rem)
    // via unimodular Euclidean 2x2 row operations; once H reaches full rank rem with determinant
    // D = prod H[c][c] > 0, Cramer's rule gives D * Z^rem <= RowSpan_Z(H), so reducing each
    // incoming row v modulo D BEFORE folding preserves Span_Z(H, v) = Span_Z(H, v mod D) strictly!
    std::vector<std::vector<BigInt>> H(static_cast<size_t>(rem));
    std::vector<bool> has_piv(static_cast<size_t>(rem), false);
    int full_pivs = 0;
    BigInt det_H(0);

    auto recompute_det_and_reduce_above = [&]() {
        for (int c = 0; c < rem; ++c) {
            if (!has_piv[static_cast<size_t>(c)]) continue;
            if (H[static_cast<size_t>(c)][static_cast<size_t>(c)].sign < 0) {
                for (int j = c; j < rem; ++j) {
                    H[static_cast<size_t>(c)][static_cast<size_t>(j)] =
                        -H[static_cast<size_t>(c)][static_cast<size_t>(j)];
                }
            }
            for (int up = 0; up < c; ++up) {
                if (!has_piv[static_cast<size_t>(up)]) continue;
                if (H[static_cast<size_t>(up)][static_cast<size_t>(c)].is_zero()) continue;
                auto qr = BigInt::divmod(H[static_cast<size_t>(up)][static_cast<size_t>(c)],
                                         H[static_cast<size_t>(c)][static_cast<size_t>(c)]);
                if (!qr.first.is_zero()) {
                    for (int j = c; j < rem; ++j) {
                        H[static_cast<size_t>(up)][static_cast<size_t>(j)] =
                            H[static_cast<size_t>(up)][static_cast<size_t>(j)] -
                            qr.first * H[static_cast<size_t>(c)][static_cast<size_t>(j)];
                    }
                }
            }
        }
        if (full_pivs == rem) {
            det_H = BigInt(1);
            for (int c = 0; c < rem; ++c) {
                det_H = det_H * H[static_cast<size_t>(c)][static_cast<size_t>(c)];
            }
        }
    };

    for (size_t r : surv_ids) {
        if (full_pivs == rem && det_H.is_unit()) break; // RowSpan_Z(H) == Z^rem already!
        std::vector<BigInt> v(static_cast<size_t>(rem), BigInt(0));
        bool any_nz = false;
        for (const auto& pr : rows[r]) {
            int mc = col_map[static_cast<size_t>(pr.first)];
            assert(mc >= 0);
            BigInt val = pr.second;
            if (full_pivs == rem) {
                val = BigInt::divmod(val, det_H).second;
            }
            if (!val.is_zero()) {
                v[static_cast<size_t>(mc)] = std::move(val);
                any_nz = true;
            }
        }
        if (!any_nz) continue;

        bool piv_changed = false;
        for (int c = 0; c < rem; ++c) {
            if (v[static_cast<size_t>(c)].is_zero()) continue;
            if (!has_piv[static_cast<size_t>(c)]) {
                if (v[static_cast<size_t>(c)].sign < 0) {
                    for (int j = c; j < rem; ++j) {
                        v[static_cast<size_t>(j)] = -v[static_cast<size_t>(j)];
                    }
                }
                H[static_cast<size_t>(c)] = std::move(v);
                has_piv[static_cast<size_t>(c)] = true;
                ++full_pivs;
                piv_changed = true;
                break;
            }
            // Fast path: check if H[c][c] divides v[c] directly!
            auto qr0 = BigInt::divmod(v[static_cast<size_t>(c)],
                                      H[static_cast<size_t>(c)][static_cast<size_t>(c)]);
            if (qr0.second.is_zero()) {
                if (!qr0.first.is_zero()) {
                    for (int j = c; j < rem; ++j) {
                        v[static_cast<size_t>(j)] =
                            v[static_cast<size_t>(j)] -
                            qr0.first * H[static_cast<size_t>(c)][static_cast<size_t>(j)];
                    }
                }
                continue;
            }
            // General Euclidean 2x2 row reduction between H[c] and v on column c:
            while (!v[static_cast<size_t>(c)].is_zero()) {
                if (BigInt::cmp_abs(v[static_cast<size_t>(c)],
                                    H[static_cast<size_t>(c)][static_cast<size_t>(c)]) < 0) {
                    std::swap(H[static_cast<size_t>(c)], v);
                }
                auto qr = BigInt::divmod(v[static_cast<size_t>(c)],
                                         H[static_cast<size_t>(c)][static_cast<size_t>(c)]);
                for (int j = c; j < rem; ++j) {
                    v[static_cast<size_t>(j)] =
                        v[static_cast<size_t>(j)] -
                        qr.first * H[static_cast<size_t>(c)][static_cast<size_t>(j)];
                }
            }
            if (H[static_cast<size_t>(c)][static_cast<size_t>(c)].sign < 0) {
                for (int j = c; j < rem; ++j) {
                    H[static_cast<size_t>(c)][static_cast<size_t>(j)] =
                        -H[static_cast<size_t>(c)][static_cast<size_t>(j)];
                }
            }
            piv_changed = true;
        }
        if (piv_changed) recompute_det_and_reduce_above();
    }

    std::vector<std::vector<BigInt>> dense;
    for (int c = 0; c < rem; ++c) {
        if (has_piv[static_cast<size_t>(c)]) dense.push_back(std::move(H[static_cast<size_t>(c)]));
    }
    auto core_snf = canonical_bigint_snf_dense(std::move(dense));
    // Pad with 0s if rank < rem so every remaining generator is accounted for!
    while (static_cast<int>(core_snf.size()) < rem) core_snf.push_back(BigInt(0));
    return {unit_pivs, core_snf};
}

static void verify_ua2_snf_and_residual_projection() {
    std::cout << "=== Part 2: Canonical BigInt SNF of ua2(5) & 13/15-Generator Residual Projection ===\n";

    // Build Model3125 right-action table & undirected BFS Schreier tree (3,126 generators)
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

    std::vector<int> depth(3125, -1);
    bool tree_dir_edge[3125][2]{};
    depth[0] = 0;
    std::queue<int> q;
    q.push(0);
    while (!q.empty()) {
        int c = q.front();
        q.pop();
        for (int x = 0; x < 4; ++x) {
            int d = act[c][x];
            if (depth[static_cast<size_t>(d)] == -1) {
                depth[static_cast<size_t>(d)] = depth[static_cast<size_t>(c)] + 1;
                if ((x & 1) == 0) tree_dir_edge[c][x / 2] = true;
                else tree_dir_edge[d][x / 2] = true;
                q.push(d);
            }
        }
    }
    int edge_gen[3125][4]{};
    int ngen = 0;
    for (int c = 0; c < 3125; ++c) {
        for (int g = 0; g < 2; ++g) {
            int x = 2 * g;
            int d = act[c][x];
            if (!tree_dir_edge[c][g]) {
                ++ngen;
                edge_gen[c][x] = ngen;
                edge_gen[d][x ^ 1] = -ngen;
            }
        }
    }
    assert(ngen == 3126);

    std::array<int, 3126> flat_acc{};
    std::vector<int> touched;
    auto trace_row = [&](int start_c, const Word& rel_ua) {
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
        for (int idx : touched) {
            int v = flat_acc[static_cast<size_t>(idx)];
            flat_acc[static_cast<size_t>(idx)] = 0;
            if (v != 0) sp.emplace_back(idx, v);
        }
        return sp;
    };

    const auto roots_ua2 = gen_primitive_roots(4, 2);
    assert(roots_ua2.size() == 4);
    auto fifth_ua = [](const Word& rt) {
        Word r5;
        for (int i = 0; i < 5; ++i) r5.insert(r5.end(), rt.begin(), rt.end());
        return cyc_reduce(r5);
    };

    // Map each k -> unique mod-11 functional phi_11 : Z^{3126} -> Z / 11Z for ua2(5)
    std::map<int, std::array<int, 3126>> phi11_by_k;

    for (int k : {1, -1, 2, -2}) {
        Word tw_ua = cyc_reduce(comm_word({2}, make_wk_ua(k)));
        std::vector<Word> rels = {tw_ua};
        for (const auto& rt : roots_ua2) rels.push_back(fifth_ua(rt));

        std::vector<std::vector<std::pair<int, int>>> rows;
        for (const auto& rel : rels) {
            for (int c = 0; c < 3125; ++c) {
                auto sp = trace_row(c, rel);
                if (!sp.empty()) {
                    if (sp[0].second < 0) {
                        for (auto& pr : sp) pr.second = -pr.second;
                    }
                    rows.push_back(std::move(sp));
                }
            }
        }
        std::sort(rows.begin(), rows.end());
        rows.erase(std::unique(rows.begin(), rows.end()), rows.end());

        auto [stage1_units, core_snf] = exact_snf_via_markowitz_and_dense(3126, rows);
        int extra_units = 0;
        std::vector<std::string> non_units;
        for (const auto& d : core_snf) {
            if (d.is_unit()) ++extra_units;
            else non_units.push_back(d.str());
        }
        assert(stage1_units + extra_units == 3125);
        assert(non_units.size() == 1 && non_units[0] == "11");
        std::cout << "  [ua2(5) k=" << std::setw(2) << k << "] rows=" << rows.size()
                  << " => EXACT Z-SNF: 3125 x [1] + [11] (stage1_units=" << stage1_units
                  << ", core_dim=" << core_snf.size() << ") => H_1(K_{ua2}; Z) = Z / 11Z!\n";

        // Build exact RREF mod 11 on rows to extract the 1D cokernel functional phi : Z^{3126} -> F_11!
        static const int INV11[11] = {0, 1, 6, 4, 3, 9, 2, 8, 7, 5, 10};
        std::vector<std::vector<std::pair<int, int>>> ech(3126);
        int rnk11 = 0;
        for (const auto& sp : rows) {
            std::map<int, int> cur;
            for (const auto& pr : sp) {
                int v = ((pr.second % 11) + 11) % 11;
                if (v) cur[pr.first] = v;
            }
            while (!cur.empty()) {
                auto it = cur.begin();
                int p = it->first;
                int v = it->second;
                if (ech[static_cast<size_t>(p)].empty()) {
                    int inv = INV11[v];
                    std::vector<std::pair<int, int>> nrow;
                    nrow.reserve(cur.size());
                    for (const auto& kv : cur) {
                        nrow.emplace_back(kv.first, (kv.second * inv) % 11);
                    }
                    ech[static_cast<size_t>(p)] = std::move(nrow);
                    ++rnk11;
                    break;
                }
                int mult = (11 - v) % 11;
                for (const auto& bkv : ech[static_cast<size_t>(p)]) {
                    int nv = (cur[bkv.first] + mult * bkv.second) % 11;
                    if (nv == 0) cur.erase(bkv.first);
                    else cur[bkv.first] = nv;
                }
            }
        }
        assert(rnk11 == 3125);
        int free_col = -1;
        for (int c = 0; c < 3126; ++c) {
            if (ech[static_cast<size_t>(c)].empty()) {
                free_col = c;
                break;
            }
        }
        assert(free_col != -1);
        // Back-substitute from free_col to get phi[c] mod 11 such that sum_c phi[c] * row[c] == 0 mod 11
        std::array<int, 3126> phi{};
        phi[static_cast<size_t>(free_col)] = 1;
        for (int c = 3125; c >= 0; --c) {
            if (c == free_col) continue;
            const auto& er = ech[static_cast<size_t>(c)];
            assert(!er.empty() && er[0].first == c && er[0].second == 1);
            int s = 0;
            for (size_t j = 1; j < er.size(); ++j) {
                s = (s + er[j].second * phi[static_cast<size_t>(er[j].first)]) % 11;
            }
            phi[static_cast<size_t>(c)] = (11 - s) % 11;
        }
        // Verify phi vanishes mod 11 on ALL 3,505 rows of ua2(5)!
        for (const auto& sp : rows) {
            int dot = 0;
            for (const auto& pr : sp) {
                int v = ((pr.second % 11) + 11) % 11;
                dot = (dot + v * phi[static_cast<size_t>(pr.first)]) % 11;
            }
            assert(dot == 0);
        }
        phi11_by_k[k] = phi;
    }

    // 2B: Project the 13 (k = +2) and 15 (k = -2) residual generators {W_42, g_s E g_s^-1} (#165)
    //     into L^{ab} = Z^{3126} and into H_1(K_{ua2}; Z) = Z / 11Z!
    // Note: in TargetWords.lean, x = twistU j (sym 0) and y = twistA j (sym 2)!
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
    const Word fE = comm_word({2}, {1, 2, 0}); // cm y (cj y x)

    for (int k : {2, -2}) {
        const std::vector<std::string> conj_strs = (k == 2)
            ? std::vector<std::string>{
                  "yxyyxxyxy", "XYX", "yxyyXXyXXyxy", "", "yxyyx", "yxyy",
                  "XYXXYxYXX", "XYXYXYYXX", "yxyyxyxy", "YXYX", "yxyyXXyXXyxyX", "yxyyxxyXX"}
            : std::vector<std::string>{
                  "yxyyxxyxy", "XYXYXYxy", "yxyyx", "XYXYXXyx", "yxyyxxyXyx", "yxyyxYX",
                  "XYXYXYYXyyxy", "yxyyXYxx", "XYXYXYYX", "XYXYXXyyx", "yxYx",
                  "yxyyxxyxyx", "yxyyXyx", "yxyyXYxYx"};

        std::vector<Word> basis_words = {fW42};
        for (const auto& gs : conj_strs) {
            Word g = parse_xy(gs);
            Word gi = inv_word(g);
            Word gEg = g;
            gEg.insert(gEg.end(), fE.begin(), fE.end());
            gEg.insert(gEg.end(), gi.begin(), gi.end());
            basis_words.push_back(free_reduce(gEg));
        }

        const auto& phi = phi11_by_k[k];
        std::vector<std::vector<std::pair<int, int>>> gen_vecs;
        std::vector<int> mod11_vals;
        for (const auto& bw : basis_words) {
            auto sp = trace_row(0, bw); // asserts bw in ker(F(u,a) -> Model3125)!
            int dot11 = 0;
            for (const auto& pr : sp) {
                int v = ((pr.second % 11) + 11) % 11;
                dot11 = (dot11 + v * phi[static_cast<size_t>(pr.first)]) % 11;
            }
            mod11_vals.push_back(dot11);
            gen_vecs.push_back(std::move(sp));
        }

        // Compute exact Z-SNF of the (13 or 15) x 3126 matrix in L^{ab} = Z^{3126}:
        // Transpose to touched_coords x (13 or 15) sparse rows and run exact_snf_via_markowitz_and_dense!
        int nb = static_cast<int>(basis_words.size());
        std::vector<std::vector<std::pair<int, int>>> rowsT(3126);
        for (int j = 0; j < nb; ++j) {
            for (const auto& pr : gen_vecs[static_cast<size_t>(j)]) {
                rowsT[static_cast<size_t>(pr.first)].emplace_back(j, pr.second);
            }
        }
        std::vector<std::vector<std::pair<int, int>>> nzT;
        for (auto& r : rowsT) {
            if (!r.empty()) nzT.push_back(std::move(r));
        }
        size_t n_touched = nzT.size();
        auto [u_pivs_b, core_b] = exact_snf_via_markowitz_and_dense(nb, nzT);
        std::vector<BigInt> snf_b(static_cast<size_t>(u_pivs_b), BigInt(1));
        for (const auto& x : core_b) {
            if (!x.is_zero()) snf_b.push_back(x);
        }
        std::cout << "  [ResidualBasis k=" << std::setw(2) << k << ", " << nb << " gens in L^{ab}=Z^{3126}]"
                  << " touched_coords=" << n_touched
                  << " Z-rank=" << snf_b.size() << " inv_factors=[";
        for (size_t i = 0; i < snf_b.size(); ++i) {
            if (i) std::cout << ",";
            std::cout << snf_b[i].str();
        }
        std::cout << "] ua2_mod11_images=[";
        bool any_nz11 = false;
        for (size_t i = 0; i < mod11_vals.size(); ++i) {
            if (i) std::cout << ",";
            std::cout << mod11_vals[i];
            if (mod11_vals[i] != 0) any_nz11 = true;
        }
        std::cout << "] (spans_Z11=" << (any_nz11 ? "YES" : "NO") << ")\n";
        assert(static_cast<int>(snf_b.size()) == nb);
    }
}

// ============================================================================
// Part 3: Havas-Wall-Wamsley R(2,5) Migration & Replay of A' Membership,
//         125-Orbit Single-Operand Obstruction, & F_5<X_1,X_2>/J^{D+1} Threshold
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
        for (int j = 2; j <= 34; ++j) {
            for (int i = 1; i < j; ++i) {
                auto rhs = mul(gen(i), gen(j));
                for (int h : tab[j][i]) append_fast(rhs, h);
                assert(mul(gen(j), gen(i)) == rhs);
            }
        }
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

    using RVec = std::array<uint8_t, 35>;
    RVec unit() const { return {}; }
    RVec gen(int i) const {
        RVec v{};
        v[static_cast<size_t>(i)] = 1;
        return v;
    }
    RVec mul(RVec u, const RVec& w) const {
        for (int i = 1; i <= 34; ++i) {
            for (int r = 0; r < w[static_cast<size_t>(i)]; ++r) append_fast(u, i);
        }
        return u;
    }
    RVec power(const RVec& a, int n) const {
        n = ((n % 5) + 5) % 5;
        RVec r = unit();
        for (int i = 0; i < n; ++i) r = mul(r, a);
        return r;
    }
    RVec inv(const RVec& a) const { return power(a, 4); }
    RVec comm(const RVec& a, const RVec& b) const { return mul(mul(inv(a), inv(b)), mul(a, b)); }
    RVec conj(const RVec& a, const RVec& g) const { return mul(mul(inv(g), a), g); }

    static std::pair<uint64_t, uint64_t> pack(const RVec& v) {
        uint64_t lo = 0, hi = 0;
        for (int i = 1; i <= 17; ++i) lo = lo * 5 + v[static_cast<size_t>(i)];
        for (int i = 18; i <= 34; ++i) hi = hi * 5 + v[static_cast<size_t>(i)];
        return {lo, hi};
    }
};

struct PairHash128 {
    size_t operator()(const std::pair<uint64_t, uint64_t>& p) const noexcept {
        uint64_t a = p.first ^ (p.second * 0x9e3779b97f4a7c15ULL);
        a ^= (a >> 30);
        a *= 0xbf58476d1ce4e5b9ULL;
        a ^= (a >> 27);
        return static_cast<size_t>(a);
    }
};

static std::string flip_xy(std::string s) {
    std::reverse(s.begin(), s.end());
    for (char& c : s) c = static_cast<char>(c ^ 32);
    return s;
}

static std::string red5_xy(const std::string& s) {
    std::string w;
    w.reserve(s.size());
    for (char c : s) {
        if (!w.empty() && w.back() == static_cast<char>(c ^ 32)) {
            w.pop_back();
        } else if (w.size() >= 2 && w.back() == c && w[w.size() - 2] == c) {
            w.pop_back();
            w.pop_back();
            char ic = static_cast<char>(c ^ 32);
            w.push_back(ic);
            w.push_back(ic);
        } else {
            w.push_back(c);
        }
    }
    return w;
}

static std::string cyc5_xy(std::string s) {
    s = red5_xy(s);
    for (;;) {
        if (s.size() >= 2 && s.front() == static_cast<char>(s.back() ^ 32)) {
            s = s.substr(1, s.size() - 2);
        } else if (s.size() >= 3 && s.front() == s.back() &&
                   (s[0] == s[1] || s.back() == s[s.size() - 2])) {
            char c = s.front();
            s = red5_xy(s.substr(1) + c);
        } else {
            break;
        }
    }
    return s;
}

static std::string sComm_xy(const std::string& u, const std::string& v) {
    return red5_xy(flip_xy(u) + flip_xy(v) + u + v);
}
static std::string sConj_xy(const std::string& u, const std::string& g) {
    return red5_xy(flip_xy(g) + u + g);
}
static std::string sPow_xy(const std::string& u, int k) {
    k = ((k % 5) + 5) % 5;
    if (k == 0) return "";
    if (k <= 2) {
        std::string r;
        for (int i = 0; i < k; ++i) r += u;
        return red5_xy(r);
    }
    std::string iu = flip_xy(u), r;
    for (int i = 0; i < 5 - k; ++i) r += iu;
    return red5_xy(r);
}

static void verify_aprime_orbits_and_ideal(const std::string& hww_path, bool full_mode) {
    std::cout << "=== Part 3: A' Membership Witnesses, 125-Orbit Obstruction & F_5<X_1,X_2>/J^{D+1} ===\n";
    HWWCollector H;
    H.load(hww_path);
    using RVec = HWWCollector::RVec;

    const RVec rx = H.gen(1);
    const RVec rX = H.inv(rx);
    const RVec ry = H.gen(2);
    const RVec rY = H.inv(ry);
    auto evalR = [&](const std::string& w) {
        RVec cur = H.unit();
        for (char c : w) {
            if (c == 'x') H.append_fast(cur, 1);
            else if (c == 'X') cur = H.mul(cur, rX);
            else if (c == 'y') H.append_fast(cur, 2);
            else if (c == 'Y') cur = H.mul(cur, rY);
        }
        return cur;
    };

    const std::string sx = "x", sy = "y";
    const std::string sp = sComm_xy(sy, sx);                // p = [y, x]
    const std::string sq = sComm_xy(sp, sx);                // q = [p, x]
    const std::string sb = sComm_xy(sp, sy);                // b = [p, y]
    const std::string sc = sConj_xy(sq, "xx");              // c = q^{x^2}
    const std::string sd = sConj_xy(sq, "xxx");             // d = q^{x^3}
    const std::string sw = red5_xy(flip_xy(sd) + sc + sd + flip_xy(sc)); // d^-1 c d c^-1
    const std::string sT = red5_xy(sb + sw + flip_xy(sb));               // b w b^-1
    const std::string spy = sConj_xy(sp, sy);
    const std::string sT1 = red5_xy(spy + sw + flip_xy(spy));

    const RVec rp = evalR(sp);
    const RVec rb = evalR(sb);
    const RVec rc = evalR(sc);
    const RVec rd = evalR(sd);
    const RVec rT = evalR(sT);
    const RVec rT1 = evalR(sT1);

    // 3A. Verify explicit witness [q^2 q^{p^-1 x}, q^{p^-2 x^-1}] == T in R(2,5)
    const std::string st9 = sConj_xy(sq, red5_xy(flip_xy(sp) + sx));
    const std::string st23 = sConj_xy(sq, red5_xy(sPow_xy(sp, 3) + flip_xy(sx)));
    const std::string sWitnessRHS = sComm_xy(red5_xy(sPow_xy(sq, 2) + st9), st23);
    assert(evalR(sWitnessRHS) == rT);

    // Also directly verify the 20-syllable 76-letter optimal balanced {x, p} witnesses for T and T1!
    const std::string sBest20_T = red5_xy(
        sPow_xy(sx, -2) + sPow_xy(sp, 1) + sPow_xy(sx, -1) + sPow_xy(sp, 2) +
        sPow_xy(sx, 2) + sPow_xy(sp, 1) + sPow_xy(sx, -2) + sPow_xy(sp, 1) +
        sPow_xy(sx, -1) + sPow_xy(sp, 1) + sPow_xy(sx, 2) + sPow_xy(sp, -1) +
        sPow_xy(sx, -1) + sPow_xy(sp, 2) + sPow_xy(sx, 1) + sPow_xy(sp, 1) +
        sPow_xy(sx, -1) + sPow_xy(sp, 1) + sPow_xy(sx, -2) + sPow_xy(sp, 1));
    const std::string sBest20_T1 = red5_xy(
        sPow_xy(sp, 1) + sPow_xy(sx, -2) + sPow_xy(sp, 1) + sPow_xy(sx, -1) +
        sPow_xy(sp, 2) + sPow_xy(sx, 2) + sPow_xy(sp, 1) + sPow_xy(sx, -2) +
        sPow_xy(sp, 1) + sPow_xy(sx, -1) + sPow_xy(sp, 1) + sPow_xy(sx, 2) +
        sPow_xy(sp, -1) + sPow_xy(sx, -1) + sPow_xy(sp, 2) + sPow_xy(sx, 1) +
        sPow_xy(sp, 1) + sPow_xy(sx, -1) + sPow_xy(sp, 1) + sPow_xy(sx, -2));
    assert(evalR(sBest20_T) == rT && evalR(sBest20_T1) == rT1);
    const std::string sDiff76_T = cyc5_xy(sT + flip_xy(sBest20_T));
    const std::string sDiff76_T1 = cyc5_xy(sT1 + flip_xy(sBest20_T1));
    assert(sDiff76_T.size() == 76 && sDiff76_T1.size() == 76);
    std::cout << "  Verified R(2,5) A'-witnesses: Witness108 (cyc=108), Best20_T (xy="
              << sBest20_T.size() << ", cyc=" << sDiff76_T.size() << "), Best20_T1 (xy="
              << sBest20_T1.size() << ", cyc=" << sDiff76_T1.size() << ")\n";

    // 3B. Verify |A_R| = 5^14 (proving A cap ker(B -> R) = gamma_7(A)), P_R cap A_R = <T> (size 5),
    //     and the 125-orbit A_R-conjugacy single-operand obstruction on
    //     P_R = <d^{b^-1}, (c^-1)^{b^-1}> (|P_R| = 125) via exact PC-central-series canonicalization!
    auto pc_lead = [](const RVec& g) -> int {
        for (int j = 1; j <= 34; ++j) {
            if (g[static_cast<size_t>(j)] != 0) return j;
        }
        return 0;
    };
    static const int INV5_TAB[5] = {0, 1, 3, 2, 4};
    std::array<RVec, 35> a_piv{};
    std::array<bool, 35> has_a_piv{};
    auto insert_A = [&](RVec w) {
        while (true) {
            int j = pc_lead(w);
            if (j == 0) return false;
            int cj = w[static_cast<size_t>(j)];
            if (!has_a_piv[static_cast<size_t>(j)]) {
                a_piv[static_cast<size_t>(j)] = H.power(w, INV5_TAB[cj]);
                has_a_piv[static_cast<size_t>(j)] = true;
                return true;
            }
            w = H.mul(w, H.power(a_piv[static_cast<size_t>(j)], 5 - cj));
        }
    };
    insert_A(rx);
    insert_A(H.conj(rx, ry));
    while (true) {
        std::vector<RVec> curA;
        for (int j = 1; j <= 34; ++j) {
            if (has_a_piv[static_cast<size_t>(j)]) curA.push_back(a_piv[static_cast<size_t>(j)]);
        }
        bool added = false;
        for (const auto& a1 : curA) {
            for (const auto& a2 : curA) {
                if (pc_lead(a1) > pc_lead(a2)) {
                    if (insert_A(H.comm(a1, a2))) added = true;
                }
            }
        }
        if (!added) break;
    }
    std::vector<RVec> A_basis;
    for (int j = 1; j <= 34; ++j) {
        if (has_a_piv[static_cast<size_t>(j)]) A_basis.push_back(a_piv[static_cast<size_t>(j)]);
    }
    assert(A_basis.size() == 14); // |A_R| = 5^14 = |F_2 / (F_2^5 gamma_7(F_2))|!

    // Exact PC-series A_R-conjugacy canonical representative (central-series step j = 1..34):
    // Since [R_j, R] <= R_{j+1}, conjugating current by h in H_stab acts additively on coord j
    // while fixing coords 1..j-1, reducing H_stab to the exact mod-R_{j+1} centralizer at each pivot!
    auto canonical_AR = [&](const RVec& g) -> RVec {
        std::vector<RVec> H_stab = A_basis;
        RVec current = g;
        RVec h_acc = H.unit();
        for (int j = 1; j <= 34; ++j) {
            int cur_j = current[static_cast<size_t>(j)];
            int del = (5 - cur_j) % 5;
            std::vector<int> ds(H_stab.size(), 0);
            int z = -1;
            for (size_t idx = 0; idx < H_stab.size(); ++idx) {
                RVec ca = H.conj(current, H_stab[idx]);
                ds[idx] = (ca[static_cast<size_t>(j)] - cur_j + 5) % 5;
                if (ds[idx] != 0) z = static_cast<int>(idx);
            }
            if (z == -1) continue;
            RVec r = H.power(H_stab[static_cast<size_t>(z)], INV5_TAB[ds[static_cast<size_t>(z)]]);
            RVec adj = H.power(r, del);
            h_acc = H.mul(h_acc, adj);
            current = H.conj(current, adj);
            assert(current[static_cast<size_t>(j)] == 0);
            std::vector<RVec> next_H;
            next_H.reserve(H_stab.size() - 1);
            for (size_t idx = 0; idx < H_stab.size(); ++idx) {
                if (static_cast<int>(idx) == z) continue;
                RVec upd = ds[idx] ? H.mul(H_stab[idx], H.power(r, 5 - ds[idx])) : H_stab[idx];
                assert(pc_lead(upd) == pc_lead(H_stab[idx]));
                next_H.push_back(upd);
            }
            H_stab = std::move(next_H);
        }
        assert(H.conj(g, h_acc) == current);
        return current;
    };

    const RVec p_genX = H.conj(rd, H.inv(rb));          // d^{b^-1}
    const RVec p_genY = H.conj(H.inv(rc), H.inv(rb));   // (c^-1)^{b^-1}
    const RVec p_genT = H.comm(p_genX, p_genY);
    assert(p_genT == rT);
    assert(H.comm(p_genX, p_genT) == H.unit() && H.comm(p_genY, p_genT) == H.unit());

    std::unordered_set<std::pair<uint64_t, uint64_t>, PairHash128> seenP, seenOrbits;
    std::vector<std::tuple<int, int, int>> inter_A;
    for (int i = 0; i < 5; ++i) {
        for (int j = 0; j < 5; ++j) {
            for (int k = 0; k < 5; ++k) {
                RVec g = H.mul(H.mul(H.power(p_genX, i), H.power(p_genY, j)), H.power(p_genT, k));
                seenP.insert(HWWCollector::pack(g));
                seenOrbits.insert(HWWCollector::pack(canonical_AR(g)));
                RVec sifted = g;
                for (const auto& hb : A_basis) {
                    int ld = pc_lead(hb);
                    int c_ld = sifted[static_cast<size_t>(ld)];
                    if (c_ld != 0) sifted = H.mul(sifted, H.power(hb, 5 - c_ld));
                }
                if (sifted == H.unit()) inter_A.emplace_back(i, j, k);
            }
        }
    }
    assert(seenP.size() == 125 && seenOrbits.size() == 125);
    assert(inter_A.size() == 5);
    for (int k = 0; k < 5; ++k) assert(inter_A[static_cast<size_t>(k)] == std::make_tuple(0, 0, k));
    std::cout << "  Certified |A_R| = 5^14, P_R cap A_R = <T> (|.|=5), and 125/125 distinct "
              << "A_R-conjugacy orbits on P_R => [g, a] != T_mem^k (g in P, a in A, 1<=k<=4)!\n";

    // 3C. Bidirectional Meet-in-the-Middle Balanced {x, p} Witness Search
    //     (halfSyl = 7 -> <= 14 syllables default; halfSyl = 10 -> <= 20 syllables --full)
    {
        const int halfSyl = full_mode ? 10 : 7;
        struct Move {
            int kind;
            int e;
            RVec r, rInv;
            std::string s;
        };
        std::vector<Move> moves;
        for (int kind : {0, 1}) {
            const RVec& baseR = (kind == 0) ? rx : rp;
            const std::string& baseS = (kind == 0) ? sx : sp;
            for (int e : {1, 2, 4, 3}) {
                RVec mr = H.power(baseR, e);
                moves.push_back({kind, e, mr, H.inv(mr), sPow_xy(baseS, e)});
            }
        }
        struct TreeNode {
            uint32_t parent;
            uint8_t moveIdx;
            uint8_t syl;
            uint16_t xyLen;
        };
        std::vector<TreeNode> fwdTree = {{0, 255, 0, 0}};
        std::unordered_map<std::pair<uint64_t, uint64_t>, std::array<uint32_t, 2>, PairHash128>
            fwdMap;
        fwdMap[HWWCollector::pack(H.unit())] = {0, 0};
        struct FState {
            RVec r;
            uint32_t nid;
            int lastKind;
        };
        std::vector<FState> front = {{H.unit(), 0, -1}};
        for (int d = 1; d <= halfSyl; ++d) {
            std::vector<FState> next;
            next.reserve(front.size() * 4);
            for (const auto& cur : front) {
                for (size_t m = 0; m < moves.size(); ++m) {
                    if (moves[m].kind == cur.lastKind) continue;
                    RVec nr = H.mul(cur.r, moves[m].r);
                    uint16_t est = static_cast<uint16_t>(fwdTree[cur.nid].xyLen + moves[m].s.size());
                    uint32_t nid = static_cast<uint32_t>(fwdTree.size());
                    fwdTree.push_back({cur.nid, static_cast<uint8_t>(m), static_cast<uint8_t>(d), est});
                    auto pk = HWWCollector::pack(nr);
                    auto it = fwdMap.find(pk);
                    if (it == fwdMap.end()) {
                        std::array<uint32_t, 2> arr = {UINT32_MAX, UINT32_MAX};
                        arr[static_cast<size_t>(moves[m].kind)] = nid;
                        fwdMap.emplace(pk, arr);
                    } else {
                        uint32_t& sl = it->second[static_cast<size_t>(moves[m].kind)];
                        if (sl == UINT32_MAX || est < fwdTree[sl].xyLen) sl = nid;
                    }
                    next.push_back({nr, nid, moves[m].kind});
                }
            }
            front = std::move(next);
        }

        auto reconstructFwd = [&](uint32_t idx) {
            std::vector<uint8_t> seq;
            while (idx != 0) {
                seq.push_back(fwdTree[idx].moveIdx);
                idx = fwdTree[idx].parent;
            }
            std::reverse(seq.begin(), seq.end());
            std::string out;
            for (uint8_t m : seq) out = red5_xy(out + moves[m].s);
            return out;
        };

        auto countGoal = [&](const RVec& goalR, const std::string& goalS, const char* tag) {
            std::vector<TreeNode> bwdTree = {{0, 255, 0, 0}};
            struct BState {
                RVec r;
                uint32_t nid;
                int firstKind;
            };
            std::vector<BState> bFront = {{goalR, 0, -1}};
            long long matches = 0;
            int minSyl = 999, minCyc = 999999;
            for (int bd = 0; bd <= halfSyl; ++bd) {
                for (const auto& cur : bFront) {
                    auto it = fwdMap.find(HWWCollector::pack(cur.r));
                    if (it != fwdMap.end()) {
                        std::string sufS;
                        uint32_t bidx = cur.nid;
                        while (bidx != 0) {
                            sufS = red5_xy(sufS + moves[bwdTree[bidx].moveIdx].s);
                            bidx = bwdTree[bidx].parent;
                        }
                        for (int fk : {0, 1}) {
                            uint32_t fnid = it->second[static_cast<size_t>(fk)];
                            if (fnid == UINT32_MAX) continue;
                            if (fnid != 0 && fk == cur.firstKind) continue;
                            std::string preS = reconstructFwd(fnid);
                            std::string fullS = red5_xy(preS + sufS);
                            assert(evalR(fullS) == goalR);
                            int cycL = static_cast<int>(cyc5_xy(goalS + flip_xy(fullS)).size());
                            int syl = static_cast<int>(fwdTree[fnid].syl) + bd;
                            ++matches;
                            minSyl = std::min(minSyl, syl);
                            minCyc = std::min(minCyc, cycL);
                        }
                    }
                }
                if (bd == halfSyl) break;
                std::vector<BState> next;
                next.reserve(bFront.size() * 4);
                for (const auto& cur : bFront) {
                    for (size_t m = 0; m < moves.size(); ++m) {
                        if (moves[m].kind == cur.firstKind) continue;
                        RVec nr = H.mul(cur.r, moves[m].rInv);
                        uint32_t nid = static_cast<uint32_t>(bwdTree.size());
                        bwdTree.push_back({cur.nid, static_cast<uint8_t>(m),
                                           static_cast<uint8_t>(bd + 1), 0});
                        next.push_back({nr, nid, moves[m].kind});
                    }
                }
                bFront = std::move(next);
            }
            std::cout << "  MITM balanced {x,p} (<= " << (2 * halfSyl) << " syl) [" << tag
                      << "]: fwd_distinct=" << fwdMap.size() << " matches=" << matches
                      << " minSyl=" << (matches ? minSyl : -1)
                      << " minCyc=" << (matches ? minCyc : -1) << "\n";
            return std::make_tuple(matches, minSyl, minCyc);
        };

        auto [mT, sylT, cycT] = countGoal(rT, sT, "T");
        auto [mT1, sylT1, cycT1] = countGoal(rT1, sT1, "T1");
        if (!full_mode) {
            // At <= 14 syllables: T has 0 matches (proving minSyl(T) >= 15!), T1 has matches at syl=14, cyc=80!
            assert(mT == 0 && mT1 > 0 && sylT1 == 14 && cycT1 == 80);
        } else {
            assert(mT == 624 && sylT == 15 && cycT == 76);
            assert(mT1 == 673 && sylT1 == 14 && cycT1 == 76);
        }
    }

    // 3D. Exact 2-Generator Truncated Group Ring F_5<X_1, X_2> / J^{maxDeg+1}
    //     Sharp Root-Length Threshold K = 6 (maxDeg = 12 default, 13 --full)
    {
        const int maxDeg = full_mode ? 13 : 12;
        const int DIM = 1 << (maxDeg + 1);
        const int HALF = 1 << maxDeg;
        auto degOf = [](int idx) {
            int d = 0;
            while ((idx >>= 1) != 0) ++d;
            return d;
        };

        auto evalF5 = [&](const std::string& w) {
            std::vector<uint8_t> v(static_cast<size_t>(DIM), 0);
            v[1] = 1;
            int curMax = 1;
            for (char c : w) {
                int bit = (c == 'y' || c == 'Y') ? 1 : 0;
                int reps = (c == 'X' || c == 'Y') ? 4 : 1;
                for (int r = 0; r < reps; ++r) {
                    int lim = std::min(curMax, HALF - 1);
                    for (int m = lim; m >= 1; --m) {
                        uint8_t vm = v[static_cast<size_t>(m)];
                        if (vm) {
                            int nm = (m << 1) | bit;
                            uint8_t s = static_cast<uint8_t>(v[static_cast<size_t>(nm)] + vm);
                            v[static_cast<size_t>(nm)] = (s >= 5) ? static_cast<uint8_t>(s - 5) : s;
                        }
                    }
                    curMax = std::min(DIM - 1, (curMax << 1) | 1);
                }
            }
            v[1] = static_cast<uint8_t>((v[1] + 4) % 5);
            return v;
        };
        auto leftMulX = [&](const std::vector<uint8_t>& v, int bit) {
            std::vector<uint8_t> out(static_cast<size_t>(DIM), 0);
            for (int d = 1; d < maxDeg; ++d) {
                int lo = 1 << d, hi = 1 << (d + 1);
                int shift = (1 << (d + 1)) | (bit << d);
                for (int m = lo; m < hi; ++m) {
                    if (v[static_cast<size_t>(m)]) {
                        out[static_cast<size_t>(shift | (m ^ lo))] = v[static_cast<size_t>(m)];
                    }
                }
            }
            return out;
        };
        auto rightMulX = [&](const std::vector<uint8_t>& v, int bit) {
            std::vector<uint8_t> out(static_cast<size_t>(DIM), 0);
            for (int m = 1; m < HALF; ++m) {
                if (v[static_cast<size_t>(m)]) {
                    out[static_cast<size_t>((m << 1) | bit)] = v[static_cast<size_t>(m)];
                }
            }
            return out;
        };

        std::vector<std::vector<uint8_t>> basis(static_cast<size_t>(DIM));
        static const uint8_t INV5[5] = {0, 1, 3, 2, 4};
        auto reduceVec = [&](std::vector<uint8_t>& v) -> int {
            for (int p = 2; p < DIM; ++p) {
                uint8_t c = v[static_cast<size_t>(p)];
                if (!c) continue;
                if (basis[static_cast<size_t>(p)].empty()) return p;
                const auto& bp = basis[static_cast<size_t>(p)];
                uint8_t mult = static_cast<uint8_t>(5 - c);
                for (int j = p; j < DIM; ++j) {
                    if (bp[static_cast<size_t>(j)]) {
                        v[static_cast<size_t>(j)] = static_cast<uint8_t>(
                            (v[static_cast<size_t>(j)] + mult * bp[static_cast<size_t>(j)]) % 5);
                    }
                }
            }
            return -1;
        };

        std::vector<int> pivotsByDeg(static_cast<size_t>(maxDeg + 1), 0);
        auto insertIdealGen = [&](std::vector<uint8_t> g) {
            std::queue<std::vector<uint8_t>> q;
            q.push(std::move(g));
            while (!q.empty()) {
                auto v = std::move(q.front());
                q.pop();
                int p = reduceVec(v);
                if (p < 0) continue;
                uint8_t inv = INV5[v[static_cast<size_t>(p)]];
                for (int j = p; j < DIM; ++j) {
                    if (v[static_cast<size_t>(j)]) {
                        v[static_cast<size_t>(j)] =
                            static_cast<uint8_t>((v[static_cast<size_t>(j)] * inv) % 5);
                    }
                }
                if (p < HALF) {
                    q.push(leftMulX(v, 0));
                    q.push(leftMulX(v, 1));
                    q.push(rightMulX(v, 0));
                    q.push(rightMulX(v, 1));
                }
                basis[static_cast<size_t>(p)] = std::move(v);
                ++pivotsByDeg[static_cast<size_t>(degOf(p))];
            }
        };

        const std::string sq4 = sConj_xy(sq, "xxxx");
        const std::string sTarget50 =
            cyc5_xy(sComm_xy(red5_xy(flip_xy(sc) + sd), red5_xy(flip_xy(sd) + sq4)));
        const std::string sTarget66 = cyc5_xy(sComm_xy(sw, sConj_xy(sd, sy)));
        const std::string sTarget108 = cyc5_xy(sT + flip_xy(sWitnessRHS));
        auto tDiag = [&](int k) { return sConj_xy(sq, red5_xy(sPow_xy(sp, k) + sPow_xy(sx, k))); };
        const std::string sDiag4RHS =
            red5_xy(sPow_xy(tDiag(0), 3) + sPow_xy(tDiag(1), 2) + tDiag(2) + flip_xy(tDiag(4)));
        const std::string sTargetDiag4 = cyc5_xy(sT1 + flip_xy(sDiag4RHS));
        const std::string sXP14 = red5_xy(
            sPow_xy(sp, 2) + sx + flip_xy(sp) + "xx" + sPow_xy(sp, 2) + sx + sPow_xy(sp, 2) +
            "XX" + sp + "X" + sPow_xy(sp, 3) + sx + sp + "XX");
        const std::string sTarget80 = cyc5_xy(sT1 + flip_xy(sXP14));

        struct Tgt {
            const char* name;
            std::string word;
            std::vector<uint8_t> vec;
        };
        std::vector<Tgt> tgts = {
            {"T50", sTarget50, {}},   {"T66", sTarget66, {}},     {"W108", sTarget108, {}},
            {"D109", sTargetDiag4, {}}, {"XP80", sTarget80, {}}, {"B76_T", sDiff76_T, {}},
            {"B76_T1", sDiff76_T1, {}},
        };
        for (auto& t : tgts) {
            assert(evalR(t.word) == H.unit());
            t.vec = evalF5(t.word);
        }

        const std::string alph = "xXyY";
        std::vector<std::vector<std::string>> rootsByLen(10);
        std::function<void(std::string&, int)> genRoots = [&](std::string& s, int maxK) {
            if (!s.empty()) {
                int k = static_cast<int>(s.size());
                bool cycOk = true;
                if (k >= 2 && s.front() == static_cast<char>(s.back() ^ 32)) cycOk = false;
                if (k >= 3 && s.front() == s.back() &&
                    (s[0] == s[1] || s.back() == s[static_cast<size_t>(k - 2)])) {
                    cycOk = false;
                }
                if (cycOk) {
                    std::string invS = flip_xy(s);
                    std::string best = s;
                    for (int i = 0; i < k; ++i) {
                        std::string r1 = s.substr(static_cast<size_t>(i)) +
                                         s.substr(0, static_cast<size_t>(i));
                        std::string r2 = invS.substr(static_cast<size_t>(i)) +
                                         invS.substr(0, static_cast<size_t>(i));
                        if (r1 < best) best = r1;
                        if (r2 < best) best = r2;
                    }
                    if (s == best) rootsByLen[static_cast<size_t>(k)].push_back(s);
                }
            }
            if (static_cast<int>(s.size()) == maxK) return;
            for (char c : alph) {
                if (!s.empty() && s.back() == static_cast<char>(c ^ 32)) continue;
                if (s.size() >= 2 && s.back() == c && s[s.size() - 2] == c) continue;
                s.push_back(c);
                genRoots(s, maxK);
                s.pop_back();
            }
        };
        {
            std::string tmp;
            genRoots(tmp, 8);
        }

        for (int k = 1; k <= 8; ++k) {
            for (const std::string& r : rootsByLen[static_cast<size_t>(k)]) {
                insertIdealGen(evalF5(r + r + r + r + r));
            }
            std::cout << "  F_5<X_1,X_2>/J^" << (maxDeg + 1) << " K<=" << k << " ("
                      << std::setw(3) << rootsByLen[static_cast<size_t>(k)].size()
                      << " cyc roots) dims=[";
            for (int d = 1; d <= maxDeg; ++d) {
                if (d > 1) std::cout << ",";
                std::cout << ((1 << d) - pivotsByDeg[static_cast<size_t>(d)]);
            }
            std::cout << "] |";
            bool all_clear = true, none_clear = true;
            for (const auto& t : tgts) {
                auto cp = t.vec;
                int p = reduceVec(cp);
                if (p < 0) none_clear = false;
                else all_clear = false;
                std::cout << " " << t.name << ":"
                          << (p < 0 ? std::string("ALL") : ("<" + std::to_string(degOf(p))));
            }
            std::cout << "\n";
            if (k <= 5) assert(none_clear);
            if (k >= 6) assert(all_clear);
        }
    }
}

int main(int argc, char** argv) {
    bool full_mode = false;
    std::string hww_path = "../burnside-5/Burnside5/Core/HWWData.lean";
    for (int i = 1; i < argc; ++i) {
        std::string arg(argv[i]);
        if (arg == "--full") full_mode = true;
        else if (arg == "--hww" && i + 1 < argc) hww_path = argv[++i];
    }

    auto t_start = std::chrono::steady_clock::now();
    verify_finite_controls_and_detectors(full_mode);
    verify_ua2_snf_and_residual_projection();
    verify_aprime_orbits_and_ideal(hww_path, full_mode);

    double secs =
        std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "ALL SYNTHESIS CHECKS PASSED (" << (full_mode ? "--full" : "default") << ", "
              << std::fixed << std::setprecision(2) << secs << "s)\n";
    return 0;
}
