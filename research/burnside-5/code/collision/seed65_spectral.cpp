// codex-8e3d, #65. The 65 translated norms with every internal fifth power.
// Build at repository root with -std=c++17 -isystem research/burnside-star/code.
#include "../shear/ExceptionalModel.hpp"

namespace {
using Family = pair<string, int>;
const vector<Family> seed = {
    {"A",4}, {"A",3}, {"A",2}, {"A",1}, {"AA",4}, {"AA",2},
    {"AB",0}, {"Ac",1}, {"d",0}, {"aD",2}, {"ac",1}, {"aC",1}, {"ad",2}};
const string letters = "abcdeABCDE";
const set<int> tree = {10, 14, 4, 22};
vector<E> y(5), t(5), edge(26);

bool trivial(Basis &b, const E &z) {
    return z.wt() >= 5 && !b.independent(logrow(z));
}

// A conjugate minus the original log is linear and raises the degree.
// The span present on entry must already be invariant under all generators.
void closeUnder(Basis &b, const E &l, const vector<E> &generators) {
    if (!b.independent(project(l), true) || l.wt() >= n) return;
    for (const E &g : generators) {
        E r = ad(g, l);
        for (int i = 2; i < N; ++i) r.a[i] = (r.a[i] + 5 - l.a[i]) % 5;
        closeUnder(b, r, generators);
    }
}

E root(const Family &f) {
    E w;
    for (char c : f.first) {
        size_t j = letters.find(c);
        assert(j != string::npos);
        w = w * (j < 5 ? y[j] : inv(y[j-5]));
    }
    return w * pw(A, -f.second);
}

string normWord(const Family &f) {
    string w;
    for (int i = 0; i < 5; ++i)
        for (char c : f.first) {
            size_t j = letters.find(c);
            assert(j != string::npos);
            w += letters[(j + i*f.second) % 5 + (j < 5 ? 0 : 5)];
        }
    return w;
}

E trace(int i, const string &word, vector<int> &codes) {
    int pos = i;
    E w;
    codes.clear();
    for (char c : word) {
        size_t j = letters.find(c);
        assert(j != string::npos);
        bool forward = j < 5;
        int next = (pos + (forward ? int(j) : 10 - int(j))) % 5;
        int code = 5 * (forward ? pos : next) + int(j % 5) + 1;
        if (!tree.count(code)) {
            codes.push_back(forward ? code : -code);
            w = w * (forward ? edge[code] : inv(edge[code]));
        }
        pos = next;
    }
    assert(pos == i);
    return w;
}

// Compare the entire tree, marker and row input with the tracked JSON.
// Format comparison only, removing whitespace. No data are executed.
void checkSeed(Basis &b, const vector<E> &markers) {
    const vector<string> names = {"a", "BAba", "DcDe", "EdEa", "AeAb"};
    vector<int> codes;
    auto list = [&] {
        string s = "[";
        for (int j : codes) {
            if (s.size() > 1) s += ',';
            s += to_string(j);
        }
        return s + "]";
    };
    string expected = R"({"tree":[10,14,4,22],"markers":[)";
    for (int j = 0; j < 5; ++j) {
        E v = trace(0, names[j], codes);
        assert(trivial(b, v * inv(markers.at(j))));
        if (j) expected += ',';
        codes.push_back(-26-j);
        expected += list();
    }
    expected += R"(],"rows":[)";
    int count = 0;
    for (const auto &f : seed) {
        string w = normWord(f);
        for (int i = 0; i < 5; ++i) {
            assert(trivial(b, trace(i, w, codes)));
            if (count++) expected += ',';
            expected += R"({"i":)" + to_string(i) + R"(,"w":")" + w
                        + R"(","word":)" + list() + "}";
        }
    }
    assert(count == 65);
    expected += R"(],"laplacian":)";
    string actual;
    for (char c; cin >> c;) actual += c;
    assert(actual.compare(0, expected.size(), expected) == 0);
    cout << "Matched 4 tree edges, 5 marker definitions and 65 norms to seed.json.\n";
}

// In the model all six projective lines in <Tc,Td> must survive.
bool independentTriples(Basis &b, const E &tc, const E &td) {
    if (trivial(b, td)) return false;
    E w = tc;
    for (int i = 0; i < 5; ++i) {
        if (trivial(b, w)) return false;
        w = w * td;
    }
    return true;
}

// C e_j=e_{j+1}, D e_j=zeta^(j^2-1) e_j. K and the two triples are
// diagonal too. On the constant vector u, (5-Delta)u=5v, with v
// indicating the fixed indices of D. The second application gives 10u.
void checkSpectrum() {
    auto phase = [](int j) { return (j*j + 4) % 5; };
    auto k = [&](int j) { return (phase(j) + 5 - phase(j+1)) % 5; };
    int fixed = 0;
    for (int j = 0; j < 5; ++j) {
        assert((k(j+1) + 5 - k(j)) % 5 == 3);
        fixed += phase(j) == 0;
    }
    assert(fixed == 2);
    int x = 5 * fixed;
    assert(x == 10 && (x - 5) * (12*x - 157) == -185);
    cout << "Diagonal phase witness: X = 10, W = -185.\n";
}
} // namespace

int main() {
    setup();
    nc = int(coords.size());
    assert(nc == 2533);
    for (int i = 0; i < 5; ++i) y[i] = pw(A, -i) * B * pw(A, i);
    t = {E{}, inv(y[4]), inv(y[3]), y[3], inv(y[1])};
    vector<E> u;
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j) {
            int k = 5*i+j+1;
            edge[k] = t[i] * y[j] * inv(t[(i+j)%5]);
            if (tree.count(k)) assert(edge[k].f() == N);
            else u.push_back(edge[k]);
        }
    assert(u.size() == 21);

    // Impose x^5 and the eleven nonzero-step roots normally in P.
    Basis b;
    impose(b, logarithm(pw(A, 5)));
    for (const auto &f : seed)
        if (f.second != 0) impose(b, logarithm(pw(root(f), 5)));

    // U = preimage of <y> modulo degree 3. Roots of weight >= 3
    // have trivial fifths. Normalize all others to y times weight >= 3.
    Mat samples;
    assert(gen.at(0).s == "ab" && gen.at(1).s.size() == 3);
    grid(B, 1, 1, 0, samples);
    assert(samples.size() == 736);
    b.add(samples);

    // These two families only need normal closure in Y = ker(exp_x).
    // The remaining generator x^5 of Y was killed normally in P.
    for (const auto &f : seed)
        if (f.second == 0) closeUnder(b, logarithm(pw(root(f), 5)), y);
    assert(b.depth() == 2479);
    cout << "Internal exponent-five grid " << samples.size()
         << ", log span rank " << b.depth() << " of " << nc << ".\n";

    E p = comm(B, A), q = comm(p, A);
    E c = pw(A, -2) * q * pw(A, 2), d = inv(A) * c * A;
    checkSeed(b, {B, comm(p,B), c, d, inv(A)*d*A});
    E k = comm(c, d), tc = comm(k, c), td = comm(k, d);
    assert(independentTriples(b, tc, td));
    for (const E *z : {&tc, &td}) {
        assert(trivial(b, comm(*z, c)));
        assert(trivial(b, comm(*z, d)));
    }
    for (int i = 0; i < 5; ++i)
        assert(trivial(b, pw(y[i], 5)) == (i == 0 || i == 3));
    cout << "Independent central Tc,Td. The marked pair generates V_3125.\n";
    checkSpectrum();

    // Impose aB at step 3 under U-conjugation only. The 21 non-tree
    // labels generate U modulo the x^5 relations already present.
    string extra = normWord({"aB", 3});
    Basis all = b;
    vector<int> codes;
    vector<E> loops;
    for (int i = 0; i < 5; ++i) {
        loops.push_back(logarithm(trace(i, extra, codes)));
        if (i == 0) assert(codes == vector<int>({1,24,-20,17,-13,15,-6,8}));
        closeUnder(all, loops.back(), u);
    }
    assert(all.depth() == 2483);
    assert(!trivial(all, tc) && trivial(all, tc * inv(td)));
    for (int i = 0; i < 5; ++i) {
        Basis one = b;
        closeUnder(one, loops[i], u);
        assert(one.depth() == 2482 && independentTriples(one, tc, td));
        for (int j = 0; j < i; ++j) {
            Basis two = one;
            closeUnder(two, loops[j], u);
            assert(two.depth() == all.depth());
            assert(!trivial(two, tc) && trivial(two, tc * inv(td)));
        }
    }
    cout << "aB step 3: 5 single starts, rank 2482 with independent triples.\n"
         << "All 10 pairs and all starts, rank 2483 with Tc=Td nontrivial.\n";
}
