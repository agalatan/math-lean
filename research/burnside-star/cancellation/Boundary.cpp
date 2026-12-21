// codex-8e3d, #304. Exact boundary estimates for Angles.md.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;

void check(bool valid) {
    if (!valid) throw logic_error("boundary check failed");
}

constexpr int n = 36;
using Turns = array<int,n>;
using Series = array<int,16>;  // monomial index starts with sentinel bit 1

Series times_power(Series v, int color, int exponent) {
    for (int j = 0; j < exponent; ++j)
        for (int w = 7; w >= 1; --w) {
            int k = 2*w + color;
            v[k] = (v[k] + v[w]) % 5;
        }
    return v;
}

Turns verify_boundary(string word) {
    check(word.size() == 42);
    Turns t{};
    int i = -1;
    for (char c : word) {
        int color = c == 'b' || c == 'B';
        if (i < 0 || color != i%2) ++i;
        check(i < n && i%2 == color);
        t[i] = (t[i] + (c == 'a' || c == 'b' ? 1 : 4)) % 5;
    }
    const Series one{0,1};
    Series v = one;
    set<pair<int, Series>> seen;
    for (int j = 0; j < n; ++j) {
        check(t[j] != 0);
        Series best = v;
        for (int k = 1; k < 5; ++k)
            best = min(best, times_power(v, j%2, k));
        check(seen.emplace(j%2, best).second);
        v = times_power(v, j%2, t[j]);
    }
    check(v == one);
    return t;
}

// A phase reads along the boundary, opposite to the oriented inner face.
// The first two turns repeat for decagons.
struct Phase {
    array<int,4> t;
    int rate() const { return (t[0] == t[2] && t[1] == t[3]) ? 2 : 1; }
    int rotate(int l) const {
        int v = 0;
        for (int j = 0; j < 4; ++j) v = 4*v + t[(l+j)%4]-1;
        return v;
    }
};
constexpr int phases = 256, inf = 100000;
Phase phase[phases];
using Row = array<int,phases>;
Row cost[5][phases];

// Largest charge on an arm between periods f and g.
// A one-edge arm requires no internal turn.
int fee(int f, int g) {
    const auto &x = phase[f], &y = phase[g];
    int weight = x.rate() + y.rate();
    int cap = weight == 4 ? 2 : 4;
    int l = 1;
    while (l < cap && x.t[l]+y.t[4-l] == 5) ++l;
    return l*weight;
}

void prepare() {
    for (int f = 0; f < phases; ++f)
        for (int j = 0; j < 4; ++j)
            phase[f].t[j] = 1 + ((f >> (6-2*j)) & 3);
    for (int f = 0; f < phases; ++f) {
        for (int g = 0; g < phases; ++g) {
            for (auto &matrix : cost) matrix[f][g] = 24; // degree >= 5
            int z = phase[f].t[0] + phase[g].t[0];
            cost[z%5][f][g] = 20 - fee(f,g); // degree 3
            for (int p = 0; p < phases; ++p) {
                int &entry = cost[(z+phase[p].t[0])%5][f][g];
                entry = min(entry,40 - fee(f,p) - fee(p,g)); // degree 4
            }
        }
    }
}

struct Arc { int start, end, len, charge; };

int minimum(Turns t, int dmax, int umax) {
    vector<Arc> arcs[n];
    int longest[3]{};
    for (int i = 0; i < n; ++i) {
        for (int f = 0; f < phases; ++f) {
            const Phase &x = phase[f];
            int w = x.rate();
            for (int l = 1; l <= n; ++l) {
                longest[w] = max(longest[w],l);
                arcs[i].push_back({f,x.rotate(l),l,2*l*w});
                if (x.t[l%4] != t[(i+l)%n]) break;
            }
        }
    }
    check(longest[1] == umax && longest[2] == dmax);
    check(dmax < n && umax < n);

    // Cut at the start of the arc containing the fixed edge 0 -> 1.
    int best = inf;
    for (int i = 0; i < n; ++i) for (auto first : arcs[i]) {
        if ((n-i)%n >= first.len) continue;
        Row dp[n+1];
        for (auto &row : dp) row.fill(inf);
        dp[first.len][first.end] = -first.charge;
        for (int r = first.len; r < n; ++r) {
            int pos = (i+r)%n;
            Row enter;
            enter.fill(inf);
            for (int u = 0; u < phases; ++u) if (dp[r][u] < inf) {
                const auto &row = cost[t[pos]][u];
                for (int v = 0; v < phases; ++v)
                    enter[v] = min(enter[v],dp[r][u]+row[v]);
            }
            for (auto e : arcs[pos]) if (r+e.len <= n && enter[e.start] < inf) {
                int &x = dp[r+e.len][e.end];
                x = min(x,enter[e.start]-e.charge);
            }
        }
        for (int u = 0; u < phases; ++u)
            best = min(best,dp[n][u]+cost[t[i]][u][first.start]);
    }
    check(best < inf);
    return best;
}

void run(string name, string word, int d, int u, int expected) {
    auto t = verify_boundary(word);
    int bound = minimum(t,d,u);
    check(bound == expected);
    cout << name << "   " << d << "  " << u << "  "
         << bound << "  " << (40+bound+7)/8 << endl;
}

int main() {
    prepare();
    cout << "word D  U  min  meetings" << endl;
    run("E+", "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB", 4,8,24);
    run("E-", "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB", 4,8,24);
    run("J1", "aabAABaBBabAbbABababABABaBabAbABabbabABBAB", 5,6,-5);
    run("J2", "aabABABaBBabAbABababABBABaBabAABabbabAbbAB", 5,7,20);
}
