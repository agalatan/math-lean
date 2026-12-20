// codex-2f29.  c++ -std=c++17 -O3 Discount.cpp -o discount
//              ./discount < seeds.txt
// Rebuild the word-avoidance automaton. Find scores and a potential.
// Recheck the two required inequalities using integer products only.
#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

struct State {
    int next[2] = {-1,-1};
    int fail = 0;
    bool reject = false;
};

struct Automaton {
    vector<State> g{State{}};
    vector<int> order{0};

    Automaton() {
        string w;
        size_t count = 0;
        while (cin >> w) {
            assert(!w.empty() && w.size() <= 26);
            int p = 0;
            for (char c : w) {
                int a = c - 'a';
                assert(a == 0 || a == 1);
                if (g[p].next[a] < 0) {
                    g[p].next[a] = int(g.size());
                    g.emplace_back();
                }
                p = g[p].next[a];
            }
            assert(!g[p].reject);
            g[p].reject = true;
            ++count;
        }
        assert(count == 3614);
        for (size_t i = 0; i < order.size(); ++i) {
            int p = order[i];
            assert(!g[g[p].fail].reject); // No forbidden proper suffix.
            for (int a : {0,1}) {
                int fallback = p ? g[g[p].fail].next[a] : 0;
                int &u = g[p].next[a];
                if (u < 0) u = fallback;
                else {
                    assert(!g[p].reject); // No forbidden proper prefix.
                    g[u].fail = fallback;
                    order.push_back(u);
                }
            }
        }
        assert(order.size() == g.size());
    }

    // lambda, cutoff, alpha and rho are supplied in thousandths.
    void check(int lambda, int cutoff, int alpha, int rho) const {
        constexpr int64_t unit = 1000000;
        vector<int64_t> v(g.size()), z(g.size());
        for (int p : order) if (!g[p].reject) v[p] = unit;
        auto sum = [&](const vector<int64_t>& x, int p) {
            return x[g[p].next[0]] + x[g[p].next[1]];
        };
        bool change = true;
        while (change) {
            change = false;
            for (int p : order) if (v[p]) {
                int64_t t = 1000 * sum(v,p) / lambda;
                if (t < 1000 * cutoff) t = 0;
                if (t < v[p]) {
                    v[p] = t;
                    change = true;
                }
            }
        }
        assert(v[0] > 0);
        change = true;
        while (change) {
            change = false;
            for (auto it = order.rbegin(); it != order.rend(); ++it) {
                int p = *it;
                if (!v[p]) continue;
                // z is nonnegative. Round upwards when updating.
                int64_t t = 1000 * rho - v[p] + (1000*sum(z,p) + alpha-1)/alpha;
                if (t > z[p]) {
                    z[p] = t;
                    change = true;
                    assert(z[p] < 1000000000 && p != 0);
                }
            }
        }
        assert(z[0] == 0);
        int active = 0;
        for (int p : order) {
            assert(v[p] >= 0 && v[p] <= unit && z[p] >= 0);
            if (g[p].reject) assert(v[p] == 0);
            if (!v[p]) {
                assert(z[p] == 0);
                continue;
            }
            ++active;
            assert(1000 * sum(v,p) >= lambda * v[p]);
            assert(alpha * (v[p] - rho*1000 + z[p]) >= 1000 * sum(z,p));
        }
        cout << lambda << ' ' << cutoff << ' ' << alpha << ' ' << rho
             << ' ' << g.size() << ' ' << active << ' ' << v[0] << ' ' << z[0] << '\n';
    }
};

int main() {
    Automaton a;
    cout << "lambda cutoff alpha rho states active root_score root_potential\n";
    a.check(1910, 400, 1840, 870);
    a.check(1910, 400, 1850, 880);
    a.check(1915, 260, 1855, 870);
}
