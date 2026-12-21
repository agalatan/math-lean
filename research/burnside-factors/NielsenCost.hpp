// codex-8e3d, #395. Included by PrimitivePrefix.cpp.
namespace cost {
constexpr int size0 = 172; // 180 minus the eight coordinates below degree five
constexpr int count0 = 24;
constexpr int tests = 14;

Row residual(Row v, const Basis &b) {
    Row r;
    for (int j = 0; j < int(coords.size()); ++j) {
        if (b.b[j].empty()) r.push_back(v[j]);
        else if (v[j]) {
            int k = 5-v[j];
            for (int i = j; i < int(coords.size()); ++i)
                v[i] = (v[i]+k*b.b[j][i]) % 5;
        }
    }
    assert(r.size() == size0);
    return r;
}

Mat closure(Basis &b, vector<E> words) {
    int dep = b.depth();
    impose(b,std::move(words));
    Mat vs;
    for (int j = dep; j < b.depth(); ++j) vs.push_back(b.b[b.piv[j]]);
    b.pop(dep);
    for (auto &v : vs) v = residual(std::move(v),b);
    return vs;
}

Row moments(int i, int j) {
    Row m;
    for (int d = 1; d <= 4; ++d) for (int k = 0; k <= d; ++k) {
        int f = 1;
        for (int l = 0; l < d; ++l) f = f * (l < k ? j : i) % 5;
        m.push_back(f);
    }
    return m;
}

struct Images {
    Mat controls, labels, differences, central, targets, pairs, fixed;
    int vertical = 0, special = 0, line[5] = {};
    vector<Mat> orbits;
    Row goal;
    Images(Basis &b, const vector<Pair> &bases) {
        Marks id{A,B};
        E x = id.eval(J2), q = pw(id.eval("abAb"),5);
        goal = residual(row(x*q),b);
        central = closure(b,{comm(x,A),comm(x,B),comm(q,A),comm(q,B)});
        E extra;
        for (const auto &[p,r] : bases) {
            Marks s{id.eval(p),id.eval(r)};
            E u = s.eval(J1);
            int i = count(r.begin(),r.end(),'a') % 5;
            int j = count(r.begin(),r.end(),'b') % 5;
            int bit = 1 << labels.size();
            if (!i) vertical |= bit;
            if (!i && j == 3) { special = bit; extra = u; }
            for (int l = 1; l <= 4; ++l)
                if (i == l || (!i && j == 1)) line[l] |= bit;
            labels.push_back(moments(i,j));
            controls.push_back(residual(row(u),b));
            orbits.push_back(closure(b,{u}));
            for (auto &v : closure(b,{comm(u,A),comm(u,B)}))
                differences.push_back(v);
        }
        assert(special);
        // Modulo each six-label set, A-rotations exhaust both orbits.
        vector<E> rotations;
        for (int i = 0; i < 5; ++i) {
            E u = ad(pw(A,-i),x), v = ad(pw(A,-i),extra);
            fixed.push_back(residual(row(comm(u,B)),b));
            fixed.push_back(residual(row(comm(v,B)),b));
            targets.push_back(residual(row(u*q),b));
            rotations.push_back(v);
        }
        for (auto &v : rotations) for (auto &w : rotations) {
            pairs.push_back(residual(row(v*inv(w)),b));
            pairs.push_back(residual(row(inv(w)*v),b));
        }
    }
    void verify() const {
        nc = size0 + tests;
        Basis s;
        auto put = [&](Row v, Row m = {}) {
            v.resize(size0);
            v.insert(v.end(),m.begin(),m.end());
            v.resize(nc);
            s.add(v);
        };
        for (auto &v : central) put(v);
        for (auto &v : differences) put(v);
        assert(s.depth() == 127);
        for (int k = 0; k < count0; ++k) put(controls[k],labels[k]);
        assert(s.depth() == 141);
        for (int j = size0; j < nc; ++j) assert(s.b[j].empty());
        auto m = moments(0,1);
        for (int j = 0; j < tests; ++j) m[j] *= (j == tests-1 ? 4 : 3);
        put(goal,m);
        assert(s.depth() == 141);
    }
};

// Row-reduce the fourteen moment equations, then enumerate the ten
// free residues. Track both signs by solving for total 1 or 2.
struct Counts {
    int a[tests][count0+1] = {};
    int v[count0] = {};
    int freq[49] = {};
    int bound;
    vector<pair<int,int>> good;
    Counts(const Mat &labels, int e, int cap) : bound(cap) {
        Row target = moments(0,1);
        for (int j = 0; j < tests; ++j) {
            for (int k = 0; k < count0; ++k) a[j][k] = labels[k][j];
            a[j][count0] = e * target[j] * (j == tests-1 ? 4 : 3) % 5;
        }
        for (int j = 0; j < tests; ++j) {
            int k = j;
            while (k < tests && !a[k][j]) ++k;
            assert(k < tests);
            if (j != k) swap(a[k],a[j]);
            int f = rec[a[j][j]];
            for (int &u : a[j]) u = u*f % 5;
            for (int i = 0; i < tests; ++i) if (i != j) {
                f = 5-a[i][j];
                for (int l = j; l <= count0; ++l) a[i][l] = (a[i][l]+f*a[j][l]) % 5;
            }
        }
        walk(tests,0);
    }
    void walk(int k,int cost) {
        if (k < count0) {
            for (int t = 0; t < 5; ++t) {
                v[k] = t;
                walk(k+1,cost+min(t,5-t));
            }
            return;
        }
        for (int j = 0; j < tests; ++j) {
            int h = a[j][count0]+200;
            for (int i = tests; i < count0; ++i) h -= a[j][i]*v[i];
            v[j] = h % 5;
            cost += min(v[j],5-v[j]);
        }
        ++freq[cost];
        if (cost <= bound) {
            int mask = 0;
            for (int j = 0; j < count0; ++j) if (v[j]) mask |= 1<<j;
            good.push_back({cost,mask});
        }
    }
};

void addMask(Basis &b, const Images &data, int mask) {
    for (int i = 0; i < count0; ++i) if (mask >> i & 1) b.add(data.orbits[i]);
}

void checkVertical(const Images &data) {
    Basis b;
    b.add(data.central);
    addMask(b,data,data.vertical);
    assert(b.independent(data.goal));
    int count = 0;
    for (int i = 0; i < count0; ++i) if (!(data.vertical >> i & 1)) {
        int d = b.depth();
        b.add(data.orbits[i]);
        assert(b.independent(data.goal));
        for (int j = 0; j < i; ++j) if (!(data.vertical >> j & 1)) {
            int dep = b.depth();
            b.add(data.orbits[j]);
            assert(b.independent(data.goal));
            b.pop(dep);
            ++count;
        }
        b.pop(d);
    }
    assert(count == 190);
}

void checkLine(const Images &data, int mask) {
    Basis b;
    addMask(b,data,mask);
    for (const auto &v : data.fixed) assert(!b.independent(v));
    int dep = b.depth();
    b.add(data.central);
    assert(b.independent(data.goal));
    b.pop(dep);
    for (int i = 0; i < count0; ++i) if (!(mask >> i & 1)) {
        b.add(data.orbits[i]);
        for (int k = 0; k < 5; ++k)
            assert(b.independent(data.targets[k]) == !((1<<i) == data.special && k == 1));
        b.pop(dep);
    }
    for (auto &v : data.pairs) {
        Row r = data.targets[1];
        for (int j = 0; j < size0; ++j) r[j] = (r[j] + 5 - v[j]) % 5;
        assert(b.independent(r));
    }
}

void verifyCost(Basis &b,const vector<Pair> &bases) {
    Images data(b,bases);
    int save = nc;
    data.verify();
    nc = size0;
    for (int e : {1,2}) {
        Counts c(data.labels,e,e == 1 ? 10 : 7);
        int nsol = 0;
        for (int j : c.freq) nsol += j;
        assert(nsol == 9765625);
        auto &v = c.good;
        if (e == 1) {
            assert(v.size() == 5 && c.freq[5] == 1 && c.freq[7] == 4);
            for (int i = 1; i <= 4; ++i)
                assert(count(v.begin(),v.end(),make_pair(7,data.line[i])) == 1);
        } else assert(v.size() == 1 && c.freq[7] == 1);
        assert(count(v.begin(),v.end(),make_pair(e == 1 ? 5 : 7,data.vertical)) == 1);
    }
    cout << "Both moment systems checked" << endl;
    checkVertical(data);
    for (int i = 1; i <= 4; ++i) checkLine(data,data.line[i]);
    cout << "Vertical sets, four lines and opposite pairs checked" << endl;
    nc = save;
}
} // namespace cost
