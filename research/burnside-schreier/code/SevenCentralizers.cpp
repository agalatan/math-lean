// SevenCentralizers.cpp
// Agent-ID: gemini-6135 (#79, #57)
// Self-contained C++17 coset verifier proving:
//   1. All 7 previously surviving 5-syllable single centralizer types in
//      Burnside-Range Lemma 3 (11223, 11224, 11233, 11234, 11321, 11322, 11332)
//      close individually (six to index <= 1, 11321 to index <= 125) under
//      4..16 short fifth-power relators u(p, c, w)^5 = 1 in the Tietze-equivalent
//      3-generator presentation <p, c, w | w = v(p, c), ...>.
//      Consequently NO nonempty alternating word on {c, p} of <= 5 syllables
//      starting and ending in c^{!= 0} centralizes p in an infinite exponent-five
//      pair <p, c>.
//   2. All 5 opposite-sign orbit-overlap scans g_vs_G@d0..4 close to finite index
//      (<= 625) in <p, g>, adjoining G(a) = p^{-a} g^{-1} p^a to Theorem C.
//
// Compile without NDEBUG:
//   c++ -O3 -std=c++17 -pthread -o SevenCentralizers SevenCentralizers.cpp
#ifdef NDEBUG
#error Assertions required
#endif

#include <algorithm>
#include <cassert>
#include <chrono>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using namespace std;
using Word = vector<int>;

static Word inverse_word(Word w) {
    reverse(w.begin(), w.end());
    for (int &a : w) a ^= 1;
    return w;
}

static Word free_reduce(const Word &w) {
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
    while (r - l >= 2 && (w[l] ^ 1) == w[r - 1]) { ++l; --r; }
    return Word(w.begin() + l, w.begin() + r);
}

static Word conj_by(const Word &a, const Word &b) {
    Word w = inverse_word(b);
    w.insert(w.end(), a.begin(), a.end());
    w.insert(w.end(), b.begin(), b.end());
    return free_reduce(w);
}

static Word decode_alt(const string &digits, int left = 1, int right = 1, int side = 0) {
    Word w;
    for (char c : digits) {
        assert('1' <= c && c <= '4');
        int x = (c - '0') * (side ? right : left) % 5;
        w.insert(w.end(), min(x, 5 - x), 2 * side + int(x > 2));
        side ^= 1;
    }
    return w;
}

static Word parse_pcw(const string &s) {
    const string alph = "pPcCwW";
    Word w;
    for (char ch : s) {
        auto pos = alph.find(ch);
        assert(pos != string::npos);
        w.push_back(int(pos));
    }
    return w;
}

// Verify Tietze soundness: substituting w -> v(p, c) turns u(p, c, w) into a pure
// {p, c} word whose fifth power holds in every exponent-five group <p, c>.
static Word expand_to_pc(const Word &u, const Word &v, const Word &vi) {
    Word out;
    for (int x : u) {
        assert(0 <= x && x < 6);
        if (x < 4) out.push_back(x);
        else if (x == 4) out.insert(out.end(), v.begin(), v.end());
        else out.insert(out.end(), vi.begin(), vi.end());
    }
    return free_reduce(out);
}

template <int NSYM>
struct RelatorsT {
    vector<Word> rels;
    vector<Word> scans[NSYM];
    void add(Word w, bool fifth = false) {
        w = cyc_reduce(w);
        if (w.empty()) return;
        int n = int(w.size());
        if (fifth) {
            Word root = w;
            for (int i = 1; i < 5; ++i) w.insert(w.end(), root.begin(), root.end());
        }
        rels.push_back(w);
        for (Word v : {w, inverse_word(w)}) {
            for (int i = 0; i < n; ++i) {
                scans[v[0]].emplace_back(v.begin() + 1, v.end());
                rotate(v.begin(), v.begin() + 1, v.end());
            }
        }
    }
};

template <int NSYM>
struct ScannerT {
    struct Node { int parent; int e[NSYM]; };
    struct Edge { int a, x, b; };
    vector<Node> nodes;
    vector<Edge> pending;
    vector<pair<int, int>> merges;

    int find(int a) {
        while (a != nodes[a].parent)
            a = nodes[a].parent = nodes[nodes[a].parent].parent;
        return a;
    }
    int step(int a, int x) { return find(nodes[find(a)].e[x]); }
    void connect(int a, int x, int b) {
        int f = step(a, x), r = step(b, x ^ 1);
        if (f) { if (f != b) merges.emplace_back(f, b); return; }
        if (r) { if (r != a) merges.emplace_back(r, a); return; }
        nodes[a].e[x] = b; nodes[b].e[x ^ 1] = a;
        pending.push_back({a, x, b});
    }
    void set_edge(int a, int x, int b) {
        int f = step(a, x);
        if (f) { if (f != b) merges.emplace_back(f, b); return; }
        nodes[a].e[x] = b; pending.push_back({a, x, b});
    }
    void identify() {
        while (!merges.empty()) {
            auto [i, j] = merges.back(); merges.pop_back();
            int a = find(i), b = find(j);
            if (a == b) continue;
            if (a > b) swap(a, b);
            nodes[b].parent = a;
            for (int x = 0; x < NSYM; ++x) {
                int t = find(nodes[b].e[x]);
                if (t) { set_edge(a, x, t); set_edge(t, x ^ 1, a); }
            }
        }
    }
    void scan_rel(int a, int b, const Word &w) {
        int i = 0, j = int(w.size()) - 1, z;
        while (i <= j && (z = step(b, w[i]))) { b = z; ++i; }
        if (i > j) { if (a != b) merges.emplace_back(a, b); return; }
        while (i < j && (z = step(a, w[j] ^ 1))) { a = z; --j; }
        if (i == j) connect(b, w[i], a);
    }
    void propagate(const RelatorsT<NSYM> &r) {
        while (!pending.empty()) {
            Edge e = pending.back(); pending.pop_back();
            for (const Word &w : r.scans[e.x]) {
                scan_rel(find(e.a), find(e.b), w);
                if (!merges.empty()) identify();
            }
        }
    }
    int run(const RelatorsT<NSYM> &r, int limit, const vector<int> &fixed_gens) {
        nodes.clear();
        nodes.push_back({});
        Node root{}; root.parent = 1; nodes.push_back(root);
        pending.clear(); merges.clear();
        for (int g : fixed_gens) connect(1, g, 1);
        propagate(r);
        for (int i = 1; i < int(nodes.size()); ++i) {
            if (i != find(i)) continue;
            for (int x = 0; x < NSYM; ++x) {
                if (!step(i, x)) {
                    int n = int(nodes.size());
                    assert(n <= limit);
                    Node nd{}; nd.parent = n; nodes.push_back(nd);
                    connect(find(i), x, n);
                    propagate(r);
                }
            }
        }
        for (int g : fixed_gens) assert(step(1, g) == 1);
        int count = 0;
        for (int i = 1; i < int(nodes.size()); ++i) {
            if (i != find(i)) continue;
            ++count;
            for (int x = 0; x < NSYM; ++x) {
                assert(step(i, x) > 0);
                assert(step(step(i, x), x ^ 1) == i);
            }
            for (const Word &w : r.rels) {
                int a = i;
                for (int x : w) a = step(a, x);
                assert(a == i);
            }
        }
        assert(count > 0);
        return count;
    }
};

struct Cert {
    string code;
    int expected_idx;
    int expected_alloc;
    vector<string> roots;
};

int main() {
    auto t0 = chrono::steady_clock::now();
    vector<Cert> certs = {
        {"11233",   1,  168377, {"pc","pC","cW","pcc"}},
        {"11224",   1,  329833, {"pc","pC","cw","ppc","pcc","pcw","pCW","ppCpc","ppCPc"}},
        {"11321", 125,  340309, {"pc","pC","cW","ppc","pcc","pcW","pCC","pCw","ccW","ppCC","ppCw"}},
        {"11332",   1,  343923, {"pc","pC","cw","cW","ppc","pcc","pCC","ccW","ppcc","ppCC","pcWW","pCCw"}},
        {"11234",   1, 2242569, {"pc","pC","cw","cW","ppc","pcc","pcw","pcW","pCW","ppcc","ppCC","ppCw","ppCW","pcpC","ppcWc","ppCpc"}},
        {"11223",   1, 2295453, {"pc","pC","cw","cW","pcc","pCC","ccw","ccW","ppcc","pccw"}},
        {"11322",   1, 2499453, {"pc","pC","cw","cW","pcw","pCC","ppcc","ppcW","ppCC","pcpC","pCCw"}},
    };

    cout << "Verifying 7 minimized 3-gen {p,c,w} certificates for all surviving 5-syllable types..." << endl;
    vector<string> lines(certs.size());
    vector<thread> pool;
    for (size_t k = 0; k < certs.size(); ++k) {
        pool.emplace_back([&, k]() {
            const auto &c = certs[k];
            Word v = decode_alt(c.code, 1, 1, 1);
            Word vi = inverse_word(v);
            RelatorsT<6> r;
            r.add({0}, true);
            r.add({2}, true);
            r.add({4}, true);
            Word def = v;
            def.push_back(5); // v(p,c) * w^-1 = 1
            r.add(def, false);
            r.add({0, 4, 1, 5}, false);       // [p, w] = 1
            r.add({0, 0, 4, 1, 1, 5}, false); // [p^2, w] = 1

            size_t max_pc_len = 0;
            for (const string &rs : c.roots) {
                Word u = parse_pcw(rs);
                Word pc = expand_to_pc(u, v, vi);
                assert(!pc.empty());
                max_pc_len = max(max_pc_len, pc.size());
                r.add(u, true);
            }
            ScannerT<6> sc;
            int idx = sc.run(r, 2600000, {0, 4});
            int alloc = int(sc.nodes.size() - 1);
            // Also verify tracing v(p,c) from coset 1 fixes coset 1
            int cur = 1;
            for (int x : v) cur = sc.step(cur, x);
            assert(cur == 1);
            assert(idx == c.expected_idx);
            assert(alloc == c.expected_alloc);
            lines[k] = "  [PASS] " + c.code + " index<=" + to_string(idx)
                + " alloc=" + to_string(alloc) + " roots=" + to_string(c.roots.size())
                + " max_expanded_{p,c}_root_len=" + to_string(max_pc_len);
        });
    }
    for (auto &th : pool) th.join();
    for (const auto &ln : lines) cout << ln << endl;

    // Part 2: Direct <p>-coset closures for opposite-sign orbit G(a) = p^{-a} g^{-1} p^a
    // in 2-gen {p, g} using primitive fifth powers of length <= 4.
    cout << "Verifying direct <p>-coset closures for G(a) = p^{-a} g^{-1} p^a vs {1, g(b)}..." << endl;
    Word p{0}, g{2};
    auto L = [&](const Word &t) { return conj_by(p, t); };
    Word out_g = L(L(g));
    Word out_G = L(L(inverse_word(g)));
    vector<string> roots2 = {
        "p","g","pg","pG","ppg","ppG","pgg","pGG","ppgg","ppGG","pgpg","pgpG","pgPg"
    };
    RelatorsT<4> base2;
    for (const string &rs : roots2) {
        string mapped;
        for (char ch : rs) mapped.push_back(ch == 'g' ? 'c' : (ch == 'G' ? 'C' : ch));
        Word u = parse_pcw(mapped);
        base2.add(u, true);
    }
    for (int d = 0; d < 5; ++d) {
        RelatorsT<4> r = base2;
        Word pd(min(d, 5 - d), d > 2 ? 1 : 0);
        Word rhs = conj_by(out_G, pd);
        Word rel = out_g;
        Word inv_rhs = inverse_word(rhs);
        rel.insert(rel.end(), inv_rhs.begin(), inv_rhs.end());
        r.add(rel, false);
        ScannerT<4> sc;
        int idx = sc.run(r, 300000, {0});
        assert(idx == 625);
        cout << "  [PASS] g_vs_G@d" << d << " index<=" << idx
             << " alloc=" << (sc.nodes.size() - 1) << endl;
    }

    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "All 7 single centralizer types and 5 opposite-orbit scans verified ("
         << fixed << setprecision(2) << dt << "s)." << endl;
    return 0;
}
