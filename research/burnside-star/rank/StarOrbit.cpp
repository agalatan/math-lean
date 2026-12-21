// codex-8e3d · #248. All binary monomials through degree 14 over F_5.
// Conjugation differences adapted from ../score/Cyclic.cpp. No table input.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Run with assertions enabled.
#endif
using namespace std;

constexpr int N = 1 << 15;
using Row = vector<unsigned char>;
const string J = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
const string Y1 = "AABAAbaaBaabb", Y2 = "AABAAbbaaBaab";
const string letters = "aAbB";

string repeat(const string& s) { return s+s+s+s+s; }

string inverse(string s) {
    reverse(s.begin(), s.end());
    for (char& c : s) c = letters.at(letters.find(c)^1);
    return s;
}

// Index 1 is the empty monomial. Append a bit for X=0 or Y=1.
Row logarithm(const string& w) {
    Row r(N);
    r[1] = 1;
    for (char c : w) {
        int i = int(letters.find(c));
        assert(0 <= i && i < 4);
        int b = i/2;
        if (i%2 == 0) {
            for (int j=N/2-1; j>0; --j) r[2*j+b] = (r[2*j+b]+r[j])%5;
        } else {
            for (int j=1; j<N/2; ++j) r[2*j+b] = (r[2*j+b]+5-r[j])%5;
        }
    }
    assert(r[1] == 1);
    r[1] = 0;
    for (int i=2; i<32; ++i) assert(!r[i]);
    // log(1+r) = r+2r^2. The factors contributing to r^2 have degree <= 9.
    for (int i=32; i<1024; ++i) if (r[i]) {
        for (int d=32; (i+1)*d<=N; d*=2) {
            for (int j=0; j<d; ++j)
                r[i*d+j] = (r[i*d+j]+2*r[i]*r[d+j])%5;
        }
    }
    return r;
}

// Return y satisfying y(1+Z) = Zr-rZ.
Row difference(const Row& r, int bit) {
    Row y(N);
    for (int d=2; d<N; d*=2) {
        for (int i=d; i<2*d; ++i) {
            int v = (i >= d+d/2) == bool(bit) ? r[d/2+i%(d/2)] : 0;
            if (i%2 == bit) v -= r[i/2]+y[i/2];
            y[i] = (v+10)%5;
        }
    }
    return y;
}

struct Space {
    vector<Row> piv = vector<Row>(N);
    vector<int> keys;

    Row reduce(Row r, bool insert=false) {
        static constexpr int inv[5] = {0,1,3,2,4};
        for (int i=32; i<N; ++i) if (r[i]) {
            if (!piv[i].empty()) {
                int f = 5-r[i];
                const auto& p = piv[i];
                for (int j=i; j<N; ++j) r[j] = (r[j]+f*p[j])%5;
            } else if (insert) {
                int f = inv[r[i]];
                for (int j=i; j<N; ++j) r[j] = (f*r[j])%5;
                keys.push_back(i);
                piv[i] = std::move(r);
                return {};
            }
        }
        return r;
    }
    void visit(const string& w) {
        if (!w.empty()) reduce(logarithm(repeat(w)), true);
        if (w.size() < 5) for (char c : letters) visit(w+c);
    }
    void close() {
        visit("");
        for (size_t j=0; j<keys.size(); ++j) {
            int i = keys[j];
            if (i < N/2) for (int b : {0,1}) reduce(difference(piv[i], b), true);
        }
        cout << "rank " << keys.size() << endl;
        assert(keys.size() == 2485);
    }
};

using State = pair<int,int>;
State walk(const string& w) {
    int x=0, z=0;
    for (char c : w) {
        x = (x+5+(c=='a')-(c=='A'))%5;
        z = (z+10+(x+2)*((c=='b')-(c=='B')))%5;
    }
    return {x,z};
}

// codex-8e3d, #272. The two centralizers used in Powers.md.
string comm(const string& x, const string& y) {
    return inverse(x)+inverse(y)+x+y;
}

void power_tests(Space& b) {
    const string E = "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB";
    const string M = "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB";
    const string c = comm("a","b");
    auto key = [&](const string& w) { return b.reduce(logarithm(w)); };
    // Index N denotes the zero row.
    auto lead = [&](const string& w, int i, int v) {
        Row r = key(w);
        assert(all_of(r.begin(), r.begin()+i, [](int x) { return x == 0; }));
        if (i < N) assert(r[i] == v && v != 0);
    };
    lead(E, 9547, 1);
    lead(comm(E,"a"), 19027, 4);
    lead(comm(E,"b"), 19661, 4);
    lead(repeat(c), N, 0);
    cout << "G5 model: E+ at 9547, brackets at 19027 and 19661." << endl;

    // Normal closure of all derived fifths. Include both diagonal and
    // mixed evaluations of the quadratic terms on weight-four generators.
    size_t old = b.keys.size();
    vector<string> level = {c}, fourth;
    auto add = [&](const string& u) { b.reduce(logarithm(repeat(c+u)), true); };
    for (int i=3; i<=6; ++i) {
        vector<string> next;
        for (const string& u : level) for (string t : {"a","b"}) {
            next.push_back(comm(u,t));
            if (i >= 4) add(next.back());
        }
        level = std::move(next);
        if (i == 4) fourth = level;
    }
    for (const auto& u : fourth) for (const auto& v : fourth) add(u+v);
    for (size_t j=old; j<b.keys.size(); ++j)
        for (int k : {0,1}) b.reduce(difference(b.piv[b.keys[j]], k), true);
    vector<int> extra(b.keys.begin()+old, b.keys.end());
    sort(extra.begin(), extra.end());
    assert(extra == vector<int>({4757,4949,5483,19027,19669,19893}));

    lead(E, 9547, 1);
    lead(comm(E,"a"), N, 0);
    lead(comm(E,"b"), 19661, 4);
    lead(M, 4709, 2);
    lead(comm(M,"a"), N, 0);
    lead(comm(M,"b"), 9547, 1);
    lead(comm(M,c), N, 0);
    lead(J, 4973, 1);
    lead(comm(J,"a"), 9941, 2);
    lead(comm(J,"b"), N, 0);
    lead(comm(J,c), N, 0);
    cout << "Six derived pivots, all three targets and brackets checked." << endl;
}

int main() {
    Space b;
    b.close();
    auto key = [&](const string& w) { return b.reduce(logarithm(w)); };
    vector<string> reps = {""};
    map<State,Row> states;
    for (size_t i=0; i<reps.size(); ++i) {
        string w = reps[i];
        auto r = key(inverse(w)+J+w);
        auto entry = states.emplace(walk(w), r);
        if (entry.second) for (char c : letters) reps.push_back(w+c);
        else assert(entry.first->second == r);
    }
    assert(states.size() == 25 && reps.size() == 101);
    for (int d : {12,13,14}) {
        set<Row> seen;
        for (const auto& pair : states)
            seen.emplace(pair.second.begin(),pair.second.begin()+(2<<d));
        cout << "degree " << d << " orbit " << seen.size() << endl;
        assert(seen.size() == size_t(d==12 ? 1 : d==13 ? 5 : 25));
    }
    assert(states.at({3,4}) == key(repeat(Y1)));
    assert(states.at({2,1}) == key(repeat(inverse(Y2))));
    Row wrong1 = key(repeat(inverse(Y1))), wrong2 = key(repeat(Y2));
    for (const auto& pair : states) {
        assert(pair.second != Row(N));
        assert(pair.second != wrong1);
        assert(pair.second != wrong2);
    }
    cout << "Both prescribed signs and all 100 transitions checked." << endl;
    power_tests(b);
}
