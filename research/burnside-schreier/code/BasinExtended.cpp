// BasinExtended.cpp
// Agent-ID: gemini-6135 (#79, #57)
// Provably exhaustive fifth-power cyclic-word basin search for slack <= 8.
// Extends Burnside-Orbits/Basin.cpp (restricted to slack <= 6) to slack <= 8
// by adding the unique sub-period move d = 2, k = 1 when allow >= 8
// (5*2 - 2*1 = 8, whereas for d >= 3 and k <= d - 1 we have 5d - 2k >= 3d + 2 >= 11 > 8).
//
// Default mode (--fast, or no flags): verifies E_3(x, d_0) (52 letters) through
// slack = 8 (20,682 states) and E_4(x, d_0) (104 letters) at slack = 6 (14,603 states)
// in ~2 seconds. Pass --full to also exhaust E_4(x, d_0) at slack = 7 (60,067 states)
// and E_5(X, [X^-1, Y^-1]) (112 letters) through slack = 8 (1,256,647 states).
//
// Compile without NDEBUG:
//   c++ -O3 -std=c++17 -o BasinExtended BasinExtended.cpp
#ifdef NDEBUG
#error Assertions required
#endif

#include <algorithm>
#include <cassert>
#include <chrono>
#include <iomanip>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>

using namespace std;

static string inv_s(string s) {
    reverse(s.begin(), s.end());
    for (char &x : s) x ^= 32;
    return s;
}
static string free_mul(const string &a, const string &b) {
    string r;
    r.reserve(a.size() + b.size());
    for (char c : a) { if (!r.empty() && (r.back() ^ c) == 32) r.pop_back(); else r.push_back(c); }
    for (char c : b) { if (!r.empty() && (r.back() ^ c) == 32) r.pop_back(); else r.push_back(c); }
    return r;
}
static string by_s(const string &w, const string &t) { return free_mul(free_mul(inv_s(t), w), t); }
static string comm_s(const string &w, const string &t) { return free_mul(inv_s(w), by_s(w, t)); }
static string engel_s(string w, const string &t, int n) {
    for (int i = 0; i < n; ++i) w = comm_s(w, t);
    return w;
}
static string reduce_cyc(const string &s) {
    string r;
    r.reserve(s.size());
    for (char x : s) if (!r.empty() && (r.back() ^ x) == 32) r.pop_back(); else r.push_back(x);
    size_t k = 0;
    while (k < r.size() / 2 && (r[k] ^ r[r.size() - 1 - k]) == 32) ++k;
    return r.substr(k, r.size() - 2 * k);
}
static string least_rot(string a) {
    if (a.empty()) return a;
    int i = 0, j = 1, k = 0, n = int(a.size());
    a += a;
    while (i < n && j < n && k < n) {
        if (a[i + k] == a[j + k]) { ++k; continue; }
        if (a[i + k] > a[j + k]) { i += k + 1; if (i == j) ++i; }
        else { j += k + 1; if (i == j) ++j; }
        k = 0;
    }
    return a.substr(min(i, j), n);
}
static string canonical(const string &a) { return min(least_rot(a), least_rot(inv_s(a))); }

struct Move { int i, d, k; };
static vector<Move> moves_full_period(const string &w, int allow) {
    string s = w + w;
    int n = int(w.size());
    vector<Move> out;
    for (int d = 1; d <= min(n, (2 * n + allow) / 5); ++d) {
        int m = 0;
        for (int i = 2 * n - d - 1; i >= 0; --i) {
            m = (s[i] == s[i + d] ? m + 1 : 0);
            if (i >= n || ((s[i] ^ s[i + d - 1]) == 32)) continue;
            int k = min({n, m + d, 5 * d});
            if (5 * d - 2 * k <= allow) out.push_back({i, d, k});
        }
    }
    return out;
}
static string apply_move(const string &w, Move mv) {
    auto [i, d, k] = mv;
    string a = w.substr(i) + w.substr(0, i);
    string r = a.substr(0, d);
    string rel = r + r + r + r + r;
    assert(k <= int(a.size()) && rel.substr(0, k) == a.substr(0, k));
    return canonical(reduce_cyc(inv_s(rel.substr(k)) + a.substr(k)));
}

struct CmpLen {
    bool operator()(const string &a, const string &b) const {
        return a.size() == b.size() ? a < b : a.size() < b.size();
    }
};

static size_t run_basin(const string &tag, const string &raw_w, int slack, size_t expected_total) {
    assert(slack >= 0 && slack <= 8);
    auto t0 = chrono::steady_clock::now();
    string u = canonical(reduce_cyc(raw_w));
    int n = int(u.size());
    set<string, CmpLen> open{u};
    unordered_set<string> done;
    done.reserve(expected_total * 2);
    vector<size_t> counts(slack + 1, 0);
    size_t steps = 0;

    while (!open.empty()) {
        string s = *open.begin();
        open.erase(open.begin());
        if (!done.insert(s).second) continue;
        ++steps;
        counts[s.size() - n]++;
        int allow = n + slack - int(s.size());

        for (auto mv : moves_full_period(s, allow)) {
            string t = apply_move(s, mv);
            assert(int(t.size()) >= n);
            if (!done.count(t)) open.insert(std::move(t));
        }
        if (allow >= 5) {
            for (int j = 0; j < int(s.size()); ++j) {
                for (char c : string("xXyY")) {
                    string t = canonical(reduce_cyc(s.substr(0, j) + string(5, c) + s.substr(j)));
                    assert(int(t.size()) >= n);
                    if (!done.count(t)) open.insert(std::move(t));
                }
            }
        }
        if (allow >= 8) {
            for (int j = 0; j < int(s.size()); ++j) {
                char c1 = s[j];
                string a = s.substr(j) + s.substr(0, j);
                for (char c2 : string("xXyY")) {
                    if ((c1 ^ c2) == 32) continue;
                    string r{c1, c2};
                    string rel = r + r + r + r + r;
                    string t = canonical(reduce_cyc(inv_s(rel.substr(1)) + a.substr(1)));
                    assert(int(t.size()) >= n);
                    if (!done.count(t)) open.insert(std::move(t));
                }
            }
        }
    }
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[EXHAUSTED] " << tag << " slack=" << slack << " n=" << n
         << " total=" << steps << " (" << fixed << setprecision(2) << dt << "s) counts:";
    for (auto c : counts) cout << " " << c;
    cout << endl;
    assert(steps == expected_total);
    return steps;
}

int main(int argc, char **argv) {
    bool full = (argc >= 2 && string(argv[1]) == "--full");
    string x = "x", y = "y";
    string v = by_s(x, y);
    string d_mk = free_mul(free_mul(x, v), free_mul(inv_s(x), inv_s(v)));
    string d_fr = free_mul(free_mul(x, y), free_mul(inv_s(x), inv_s(y)));

    string E3_mk = reduce_cyc(engel_s(x, d_mk, 3));
    string E4_mk = reduce_cyc(engel_s(x, d_mk, 4));
    string E5_fr = reduce_cyc(engel_s(x, d_fr, 5));
    assert(E3_mk.size() == 52 && E4_mk.size() == 104 && E5_fr.size() == 112);

    run_basin("E3_marked_52", E3_mk, 6, 2178);
    run_basin("E3_marked_52", E3_mk, 7, 7342);
    run_basin("E3_marked_52", E3_mk, 8, 20682);
    run_basin("E4_marked_104", E4_mk, 6, 14603);
    if (full) {
        run_basin("E4_marked_104", E4_mk, 7, 60067);
        run_basin("E5_free_112", E5_fr, 7, 322073);
        run_basin("E5_free_112", E5_fr, 8, 1256647);
    }
    return 0;
}
