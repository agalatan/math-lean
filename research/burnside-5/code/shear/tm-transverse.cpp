// codex-8e3d, #718. TMTRANSVERSE.md. Compile with assertions enabled.
constexpr int n = 10;
#include "../../../burnside-star/code/Magnus.hpp"

namespace {
Mat horizontal, unrestricted[5], fixedLabel[5][5], high[5][5];
Mat linear[5][5], quadratic[5][5], cubicSquare[5][5];
Row target, origin[5][5];

Row plusScaled(Row a, const Row &b, int c) {
    for (int i = 0; i < nc; ++i)
        a[i] = (a[i] + (c % 5 + 5) * b[i]) % 5;
    return a;
}
Mat changes(const E &p, int start) {
    Mat gridRows;
    grid(p, start, 1, 0, gridRows);
    Row base = gridRows.front();
    gridRows.erase(gridRows.begin());
    for (auto &row : gridRows) row = plusScaled(row, base, -1);
    return gridRows;
}
void prepare() {
    setup();
    nc = int(coords.size());
    assert(nc == 221 && len[coords[64]] == 8 && len[coords[65]] == 9);
    assert(len[coords[120]] == 9 && len[coords[121]] == 10);
    for (int i = 0; i < 7; ++i)
        assert(gen[i].s.size() == (i == 0 ? 2u : i < 3 ? 3u : i < 6 ? 4u : 5u));

    // A=x=a, B=y=ab. Start after one substitution.
    E u = ad(inv(A), B), s = B;
    for (int i = 1; i < 5; ++i) {
        E r = s*u;
        s = u*s;
        u = r;
    }
    E t = u*inv(s);
    assert(t.wt() == 6 && s.a[2] == 0 && s.a[3] == 1);
    target = logrow(t);
    grid(gen[0].e, 1, 2, 0, horizontal);
    grid(B, 0, 1, 0, horizontal);
    for (int i = 1; i < 5; ++i)
        horizontal.push_back(logrow(comm(t, pw(s, i))));

    for (int l = 0; l < 5; ++l) for (int h = 0; h < 5; ++h) {
        E p = A*pw(B,l)*pw(gen[0].e,h);
        auto &base = origin[l][h];
        auto &diff = fixedLabel[l][h];
        base = fifth(p);
        diff = changes(p, 1);
        high[l][h] = changes(p, 6);
        unrestricted[l].push_back(base);
        unrestricted[l].insert(unrestricted[l].end(), diff.begin(), diff.end());

        // The five coordinates z start in degrees 3,3,4,4,4.
        // The columns are unit increments and second finite differences.
        auto &first = linear[l][h];
        for (int i = 1; i <= 5; ++i)
            first.push_back(plusScaled(fifth(p*gen[i].e), base, -1));
        for (int i = 1; i <= 2; ++i) for (int j = i; j <= 5; ++j) {
            Row d = plusScaled(fifth(p*gen[i].e*gen[j].e), base, -1);
            d = plusScaled(plusScaled(d, first[i-1], -1), first[j-1], -1);
            quadratic[l][h].push_back(d);
            if (j <= 2) cubicSquare[l][h].push_back(d);
        }
    }
}
int power(int x, int n0) {
    int r = 1;
    while (n0-- > 0) r = r*x%5;
    return r;
}
void directionsAndMoments() {
    Basis b;
    b.add(horizontal);
    int d = b.depth(), count = 0;
    for (int mask = 0; mask < 32; ++mask) if (__builtin_popcount(mask) == 3) {
        for (int i = 0; i < 5; ++i) if ((mask >> i) & 1) b.add(unrestricted[i]);
        assert(b.independent(target));
        b.pop(d);
        ++count;
    }
    assert(count == 10);
    Space base;
    for (const auto &r : horizontal) base.add(r);
    base.add(target);
    for (const auto &line : fixedLabel)
        for (const auto &label : line) for (const auto &r : label) base.add(r);
    int moments = 0;
    for (int i = 0; i <= 3; ++i) for (int j = 0; j <= 4-i; ++j) {
        Space test = base;
        for (int l = 0; l < 5; ++l) for (int h = 0; h < 5; ++h) {
            Row r = origin[l][h];
            r.back() = power(l,j)*power(h,i)%5;
            test.add(r);
        }
        assert(!test.bad);
        ++moments;
    }
    cout << count << " direction exclusions, " << moments << " moment identities\n";
}

// Shift x to y^d x so the missing slope is 4. In the first family
// a pair is distinguished. In the second one slope is unrestricted.
void fourSlopes() {
    int count = 0;
    for (int freeLine = -1; freeLine < 4; ++freeLine) {
        for (int id = 0; id < (freeLine < 0 ? 625 : 125); ++id) {
            int value = id, h[4] = {};
            for (int i = 0; i < 4; ++i) if (i != freeLine) {
                h[i] = value % 5;
                value /= 5;
            }
            auto start = [&](Basis &b) {
                b.add(horizontal);
                if (freeLine >= 0) b.add(unrestricted[freeLine]);
            };
            auto startHigh = [&](Basis &b) {
                start(b);
                for (int i = 0; i < 4; ++i) if (i != freeLine) b.add(high[i][h[i]]);
            };
            nc = 65;
            Basis a;
            start(a);
            assert(!a.independent(target));
            int d = a.depth();
            for (int i = 0; i < 4; ++i) if (i != freeLine) a.add(linear[i][h[i]]);
            assert(a.depth()-d == (freeLine < 0 ? 20 : 15));

            nc = 121;
            Basis b;
            startHigh(b);
            assert(!b.independent(target));
            d = b.depth();
            for (int j = 0; j < 4; ++j) if (j != freeLine) {
                for (int i = 0; i < 4; ++i) if (i != freeLine &&
                        (freeLine < 0 ? i != j : i == j)) b.add(cubicSquare[i][h[i]]);
                assert(b.depth()-d == (freeLine < 0 ? 9 : 3));
                b.pop(d);
                ++count;
            }
            nc = 221;
            Basis z;
            startHigh(z);
            assert(z.independent(target));
        }
    }
    assert(count == 4000);
    cout << count << " four-slope exclusions\n";
}

// A degree-two polynomial with four nonzero square values has either
// the constant square value or zero at the remaining point.
void discriminants() {
    for (int x = 0; x < 5; ++x) for (int y = 0; y < 5; ++y)
        for (int z = 0; z < 5; ++z) {
            int hits = 0, zeros = 0;
            for (int i = 0; i < 5; ++i) {
                int d = (x+y*i+z*i*i)%5;
                hits += (d*d%5 == 1);
                zeros += (d == 0);
            }
            if (hits >= 4 && !zeros) assert(y == 0 && z == 0);
        }
}
void twoLabels() {
    discriminants();
    int count = 0;
    for (int u = 0; u < 5; ++u) for (int v = 0; v < 5; ++v) for (int f : {1,2}) {
        Basis b;
        b.add(horizontal);
        Row w(nc+1);
        for (int i = 0; i < 5; ++i) {
            int p = (u*i+v+f)%5, q = (u*i+v+5-f)%5;
            b.add(fixedLabel[i][p]);
            b.add(fixedLabel[i][q]);
            w = plusScaled(plusScaled(w, origin[i][p], 1), origin[i][q], -1);
        }
        for (int k = 1; k < 5; ++k) {
            assert(b.independent(plusScaled(target, w, -k)));
            ++count;
        }
    }
    cout << count << " two-label exclusions\n";
}
void oneLabel() {
    int singular = 0;
    for (int id = 0; id < 625; ++id) {
        int h[5] = {}, value = id; // conjugate by a power of s to give h[0]=0
        Basis b;
        b.add(horizontal);
        for (int i = 0; i < 5; ++i) {
            if (i) {
                h[i] = value%5;
                value /= 5;
            }
            b.add(high[i][h[i]]);
        }
        int d = b.depth();
        for (int i = 0; i < 5; ++i) {
            b.add(fixedLabel[i][h[i]]);
            assert(b.independent(target));
            b.pop(d);
        }
        for (int i = 0; i < 5; ++i) b.add(quadratic[i][h[i]]);
        assert(!b.independent(target));
        d = b.depth();
        for (int i = 0; i < 5; ++i) b.add(linear[i][h[i]]);
        bool affine = true;
        for (int i = 0; i < 5; ++i) affine &= (h[i] == h[1]*i%5);
        assert(b.depth()-d == (affine ? 20 : 25));
        singular += affine;
    }
    assert(singular == 5);
    cout << "625 single-label assignments, " << singular << " affine exceptions\n";
}
} // namespace
int main() {
    prepare();
    directionsAndMoments();
    fourSlopes();
    twoLabels();
    oneLabel();
}
