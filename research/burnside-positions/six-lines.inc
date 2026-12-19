// codex-2f29. Append to FourteenFactorsW52.cpp lines 1-321.
// See SixLines.md for proof, input revision, and build instructions.
using DC = DegreeContext;
using Row = std::vector<uint8_t>;
using Rows = std::vector<Row>;
using Grid = std::array<std::array<Rows, 5>, 6>;
using Label = std::array<int, 6>;

static bool vanishes(const Row &r) {
    return std::all_of(r.begin(), r.end(), [](int x) { return x == 0; });
}

static void extend(LinearSpan &S, const Rows &rows) {
    for (const auto &v : rows) S.push(v);
}

// Restrict to pivot coordinates. This is injective on the given row space.
static Row project(const LinearSpan &S, const Row &v) {
    Row w;
    for (const auto &p : S.piv) w.push_back(v[p.first]);
    return w;
}

static Rows project(const LinearSpan &S, const Rows &V) {
    Rows W;
    for (const auto &v : V) W.push_back(project(S, v));
    return W;
}

static Row reduce_mod(const LinearSpan &S, Row v) {
    for (const auto &[p, r] : S.piv) if (v[p]) DC::add_scaled(v, r, 5 - v[p]);
    return v;
}

static Label base5(int n) {
    Label a{};
    for (int &v : a) { v = n % 5; n /= 5; }
    assert(n == 0);
    return a;
}

// Quadratic-label power moments and the effect of arbitrary higher labels.
struct Moments {
    Row B[6][5];
    LinearSpan tails7, tails8;
    explicit Moments(const DC &C) {
        LinearSpan first;
        Row sum(C.vecLen);
        for (int i = 0; i < 6; ++i) {
            for (int p = 0; p < 5; ++p) {
                B[i][p].resize(C.vecLen);
                if (p == 0) B[i][p] = C.logs[i][0];
                else for (int a = 0; a < 5; ++a) {
                    int coef = -1;
                    for (int j = p; j < 4; ++j) coef *= a;
                    C.add_scaled(B[i][p], C.logs[i][a], coef);
                }
                if (p >= 2) assert(vanishes(C.cut(B[i][p], p + 4)));
            }
            first.push(C.cut(B[i][1], 6));
            C.add_scaled(sum, B[i][1]);
            for (int a = 0; a < 5; ++a) {
                Row v(C.vecLen);
                int k = 1;
                for (int p = 0; p <= 4; ++p) {
                    C.add_scaled(v, B[i][p], k);
                    k *= a;
                }
                assert(v == C.logs[i][a]);
                for (const auto &r : C.fixed_diff[i][a]) {
                    tails7.push(C.cut(r, 7));
                    tails8.push(C.cut(r, 8));
                }
            }
        }
        assert(first.size() == 5 && vanishes(C.cut(sum, 6)));
        assert(tails7.size() == 10 && tails8.size() == 33);
        // Any two second- or third-moment columns are independent modulo tails.
        for (int i = 0; i < 6; ++i) for (int j = i + 1; j < 6; ++j) {
            auto S = tails7, T = tails8;
            for (int t : {i, j}) {
                assert(S.push(C.cut(B[t][2], 7)));
                assert(T.push(C.cut(B[t][3], 8)));
            }
        }
    }
};

// Enumerate sorted nonzero weights and all ordered centered labels.
// The weights have been divided by the nonzero common first moment.
static std::vector<Label> zero_cubes() {
    std::vector<Label> answer;
    for (int n : {2, 3, 4}) {
        int count = n == 2 ? 25 : n == 3 ? 125 : 625;
        for (int i = 0; i < count; ++i) {
            Label k = base5(i);
            if (k[0] == 0 || !std::is_sorted(k.begin(), k.begin() + n)) continue;
            for (int j = 0; j < count; ++j) {
                Label a = base5(j);
                int M[4] = {};
                for (int h = 0; h < n; ++h) {
                    int t = k[h];
                    for (int p = 0; p < 4; ++p) { M[p] += t; t *= a[h]; }
                }
                if (M[0] % 5 || M[1] % 5 != 1 || M[2] % 5 || M[3] % 5) continue;
                assert(n == 4 && k[0] == 1 && k[1] == 2 && k[2] == 3 && k[3] == 4);
                answer.push_back(a);
            }
        }
    }
    assert(answer.size() == 5);
    return answer;
}

static void nonzero_moment(const DC &C, const Moments &M) {
    auto quads = zero_cubes();
    int means = 0, cubes = 0, tests = 0;
    for (int n = 0; n < 625; ++n) {
        auto m = base5(n * 25);
        Row F(C.vecLen);
        for (int i = 0; i < 6; ++i) {
            C.add_scaled(F, M.B[i][1]);
            C.add_scaled(F, M.B[i][2], 2 * m[i]);
        }
        if (!M.tails7.contains(C.cut(F, 7))) continue;
        ++means;
        assert(n == 375); // (0,0,0,0,0,3)
        for (int j = 0; j < 15625; ++j) {
            auto r = base5(j);
            if (std::count_if(r.begin(), r.end(), [](int x) { return x == 1 || x == 4; }) < 4) continue;
            auto G = C.cut(F, 8);
            for (int i = 0; i < 6; ++i) C.add_scaled(G, M.B[i][3], r[i] + 3*m[i]*m[i]);
            if (!M.tails8.contains(G)) continue;
            ++cubes;
            assert(std::count(r.begin(), r.end(), 0) == 1);
            for (const auto &q : quads) {
                Row V(C.vecLen);
                LinearSpan S;
                extend(S, C.zero_rows);
                auto add = [&](int i, int a, int k) {
                    a = mod5(a + m[i]);
                    C.add_scaled(V, C.logs[i][a], k);
                    extend(S, C.fixed_diff[i][a]);
                };
                for (int i = 0; i < 6; ++i) {
                    if (r[i] == 0) {
                        for (int k = 1; k <= 4; ++k) add(i, q[k-1], k);
                    } else {
                        assert(r[i] == 1 || r[i] == 4);
                        int d = r[i] == 1 ? 1 : 2;
                        add(i, d, 3 * RECIP[d]);
                        add(i, -d, -3 * RECIP[d]);
                    }
                }
                assert(S.size() == 177);
                for (int lambda = 1; lambda <= 4; ++lambda) {
                    auto w = C.target;
                    C.add_scaled(w, V, -lambda);
                    assert(!S.contains(w));
                    ++tests;
                }
            }
        }
    }
    assert(means == 1 && cubes == 12 && tests == 240);
    std::cout << "Nonzero moment: 1 mean tuple, 12 cubic tuples, 0/240 degree-10 tests.\n";
}

struct Compact {
    Grid fixed, pinned;
    Rows zero;
    Row target;
    explicit Compact(const DC &C) {
        LinearSpan S;
        extend(S, C.zero_rows);
        for (const auto &V : C.rowsByDir) extend(S, V);
        assert(S.size() == 198 && S.contains(C.target));
        zero = project(S, C.zero_rows);
        target = project(S, C.target);
        for (int i = 0; i < 6; ++i) for (int a = 0; a < 5; ++a) {
            fixed[i][a] = project(S, C.fixed_diff[i][a]);
            pinned[i][a] = project(S, C.differences(C.roots[i][a], 1, 2));
        }
    }
};

static void common_labels(const DC &C, const Compact &K) {
    int survivors = 0;
    for (int n = 0; n < 625; ++n) {
        auto a = base5(25 * n);
        LinearSpan T;
        extend(T, K.zero);
        for (int i = 0; i < 6; ++i) extend(T, K.fixed[i][a[i]]);
        if (!T.contains(K.target)) continue;
        ++survivors;
        LinearSpan A;
        for (int i = 0; i < 6; ++i)
            extend(A, C.linear_cols(C.roots[i][a[i]], 3, 8));
        assert(A.size() == 15);
        for (int i = 0; i < 6; ++i)
            for (const auto &v : C.linear_cols(C.roots[i][a[i]], 2, 8)) assert(A.push(v));
        assert(A.size() == 27);
        for (int u = 0; u < 6; ++u) for (int v = u; v < 6; ++v) {
            // u=v for a quadruple, u<v for two triples.
            LinearSpan S;
            extend(S, K.zero);
            for (int i = 0; i < 6; ++i)
                extend(S, (i == u || i == v) ? K.fixed[i][a[i]] : K.pinned[i][a[i]]);
            assert(S.size() == (u == v ? 120 : 125));
            assert(!S.contains(K.target));
        }
    }
    assert(survivors == 4);
    std::cout << "Common labels: 4/625 unpinned, 0/84 after cubic pinning.\n";
}

static void split_labels(const DC &C, const Compact &K) {
    int regular = 0, exceptional = 0;
    LinearSpan quartic;
    Grid cubic;
    for (int i = 0; i < 6; ++i) for (int a = 0; a < 5; ++a) {
        extend(quartic, C.linear_cols(C.roots[i][a], 3, 8));
        cubic[i][a] = C.linear_cols(C.roots[i][a], 2, 8);
    }
    assert(quartic.size() == 15);
    for (int q = 0; q < 6; ++q) for (int n = 0; n < 125; ++n) {
        auto m = base5(n * 25);
        LinearSpan B = quartic, P, F;
        extend(P, K.zero);
        extend(F, K.zero);
        int t = 0;
        for (int i = 0; i < 6; ++i) if (i != q) {
            extend(B, cubic[i][m[t]]);
            extend(P, K.pinned[i][m[t]]);
            extend(F, K.fixed[i][m[t]]);
            ++t;
        }
        const bool special = n == (q == 5 ? 0 : 75);
        for (int a = 0; a < 5; ++a) for (int b = a + 1; b < 5; ++b) {
            auto A = B;
            extend(A, cubic[q][a]);
            extend(A, cubic[q][b]);
            assert(A.size() == (special ? 27 : 29));
            if (special) ++exceptional;
            else ++regular;
        }
        if (special) {
            if (q != 0) {
                for (int a = 0; a < 5; ++a) extend(F, K.fixed[q][a]);
                assert(F.size() == 147 && !F.contains(K.target));
            }
            // q=0 leaves ten special cases for the pair calculation.
        } else if (q != 0) {
            for (int a = 0; a < 5; ++a) extend(P, K.pinned[q][a]);
            assert(!P.contains(K.target));
        } else {
            for (int a = 0; a < 5; ++a) for (int b = a + 1; b < 5; ++b) {
                auto T = P;
                extend(T, K.pinned[q][a]);
                extend(T, K.pinned[q][b]);
                assert(!T.contains(K.target));
            }
        }
    }
    assert(regular == 7440 && exceptional == 60);
    std::cout << "Split labels: 7440 regular and 50 exceptional excluded, 10 left.\n";
}

// At a fixed quadratic label, keep the 2 cubic and 3 quartic labels.
// Modulo the rows added to H, the log is constant + L(t) + Q(t,t)/2.
struct PairData {
    Row L[5], Q[5][5];
    PairData(const DC &C, int i, int a, LinearSpan &H) {
        const auto &r = C.roots[i][a];
        extend(H, C.differences(r, 1, 3));
        auto eval = [&](int j, int k = -1) {
            auto w = times_series(r, C.gens[1+j].second, C.rootCap);
            if (k >= 0) w = times_series(w, C.gens[1+k].second, C.rootCap);
            return C.sub_vec(C.log5(w), C.logs[i][a]);
        };
        for (int j = 0; j < 5; ++j) {
            assert(C.gens[1+j].first == (j < 2 ? 2 : 3));
            L[j] = eval(j);
        }
        for (int j = 0; j < 5; ++j) for (int k = j; k < 5; ++k) {
            Q[j][k] = C.sub_vec(C.sub_vec(eval(j, k), L[j]), L[k]);
            Q[k][j] = Q[j][k];
            if (j >= 2) H.push(Q[j][k]);  // all quartic-quartic terms
        }
        for (int j = 0; j < 5; ++j) C.add_scaled(L[j], Q[j][j], -3);
        // All third forward differences with respect to the cubic labels.
        for (int l = 0; l <= 3; ++l) {
            Row v(C.vecLen);
            for (int mask = 0; mask < 8; ++mask) {
                auto w = r;
                for (int j = 0; j < 3; ++j) if ((mask >> j) & 1)
                    w = times_series(w, C.gens[j < l ? 1 : 2].second, C.rootCap);
                C.add_scaled(v, C.log5(w), __builtin_popcount(mask) % 2 ? 1 : -1);
            }
            H.push(v);
        }
    }
};

// The 35 weighted pair differences must map to zero through degree 8.
// Track row operations on an identity block to compute this kernel.
static Rows kernel8(const DC &C, const std::vector<PairData> &P) {
    LinearSpan S;
    const int width = (2 << 8) - 32;
    for (int i = 0; i < 7; ++i) for (int j = 0; j < 5; ++j) {
        auto v = C.cut(P[i].L[j], 8);
        v.resize(width + 35);
        v[width + 5*i + j] = 1;
        assert(S.push(v));
    }
    Rows ker;
    for (const auto &[p, v] : S.piv) if (p >= width)
        ker.emplace_back(v.begin() + width, v.end());
    assert(ker.size() == 8);
    for (int h = 2; h < 8; ++h) for (int i = 0; i < 7; ++i)
        assert(!ker[h][5*i] && !ker[h][5*i+1]);
    return ker;
}

static void conjugation_rows(const DC &C, LinearSpan &H) {
    Row w(C.N);
    std::copy(C.target.begin(), C.target.end(), w.begin() + 32);
    for (int j : {2, 3}) {
        Row x(4);
        x[j] = 1;
        auto t = C.sub_vec(times_series(w, x, C.N), times_series(x, w, C.N));
        H.push(Row(t.begin() + 32, t.end()));
    }
}

// Fix a projective ratio of the first two kernel coordinates, or take both zero.
// Enumerate the six remaining coefficients only after a degree-9 linear filter.
static int check_direction(const DC &C, const std::vector<PairData> &P,
                           const LinearSpan &H, const Rows &ker, int z) {
    Row d(35);
    if (z < 5) { d = ker[0]; C.add_scaled(d, ker[1], z); }
    if (z == 5) d = ker[1];
    Rows D = {d};
    for (int h = 2; h < 8; ++h) D.push_back(ker[h]);

    LinearSpan T = H, A;
    for (const auto &p : H.piv) A.push(C.cut(p.second, 9));
    Rows linear, mixed;
    for (int h = 0; h < 7; ++h) {
        Row L(C.vecLen);
        for (int i = 0; i < 7; ++i) {
            for (int k = 0; k < 5; ++k) C.add_scaled(L, P[i].L[k], D[h][5*i+k]);
            for (int j = 0; j < (h == 0 ? 5 : 2); ++j) {
                Row v(C.vecLen);
                for (int k = 0; k < 5; ++k) C.add_scaled(v, P[i].Q[j][k], D[h][5*i+k]);
                if (j >= 2) T.push(v);
                else {
                    if (h == 0) A.push(C.cut(v, 9));
                    else assert(vanishes(C.cut(v, 9)));
                    mixed.push_back(v);
                }
            }
        }
        linear.push_back(L);
    }
    // Quartic means affect only T, and cubic means contribute 14 columns.
    // Compute a short degree-9 filter and the full test modulo T.
    Rows low;
    LinearSpan R;
    for (const auto &v : linear) {
        low.push_back(reduce_mod(A, C.cut(v, 9)));
        R.push(low.back());
    }
    low = project(R, low);
    linear.push_back(C.target);
    LinearSpan B;
    for (auto &v : linear) { v = reduce_mod(T, v); B.push(v); }
    for (auto &v : mixed) { v = reduce_mod(T, v); B.push(v); }
    linear = project(B, linear);
    mixed = project(B, mixed);

    int passed9 = 0;
    for (int m = 0; m < 15625; ++m) {
        auto w = base5(m);
        auto x = low[0];
        for (int i = 0; i < 6; ++i) C.add_scaled(x, low[i+1], w[i]);
        if (!vanishes(x)) continue;
        ++passed9;
        auto g = linear[0];
        for (int i = 0; i < 6; ++i) C.add_scaled(g, linear[i+1], w[i]);
        LinearSpan V;
        for (int i = 0; i < 14; ++i) {
            auto v = mixed[i];
            for (int j = 0; j < 6; ++j) C.add_scaled(v, mixed[(j+1)*14+i], w[j]);
            V.push(v);
        }
        for (int k = 1; k <= 4; ++k) {
            auto y = linear[7];
            C.add_scaled(y, g, -k);
            assert(!V.contains(y));
        }
    }
    return passed9;
}

static void special_cases(const DC &C) {
    int passed9 = 0;
    for (int a = 0; a < 5; ++a) for (int b = a + 1; b < 5; ++b) {
        LinearSpan H;
        extend(H, C.zero_rows);
        conjugation_rows(C, H);
        std::vector<PairData> P;
        P.emplace_back(C, 0, a, H);
        P.emplace_back(C, 0, b, H);
        for (int i = 1; i < 6; ++i) P.emplace_back(C, i, i == 5 ? 3 : 0, H);
        auto ker = kernel8(C, P);
        for (int z = 0; z < 7; ++z) {
            int n = check_direction(C, P, H, ker, z);
            assert(n == (z == 0 ? 625 : (z == 6 || a == 0 ? 125 : 0)));
            passed9 += n;
        }
    }
    assert(passed9 == 10000);
    std::cout << "Special cases: 10000 pass degree 9, 0/40000 scaled tests through degree 11.\n";
}

int main() {
    DC C(10, true);
    Moments M(C);
    nonzero_moment(C, M);
    Compact K(C);
    common_labels(C, K);
    split_labels(C, K);
    DC E(11, false);
    special_cases(E);
    std::cout << "14 nonzero-vector roots on six lines excluded.\n";
}
