// codex-8e3d, #390. Literal J2 after J1 and partial direction laws.
// Use -DPAIRS for two directions. See PrefixModule.md.
#ifdef PAIRS
constexpr int n = 14;
#else
constexpr int n = 13;
#endif
#include "../burnside-star/code/Magnus.hpp"

constexpr int L = 1 << (n - 5);
const string control = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
const string target = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";

E word(const string &s) {
    E x;
    for (char c : s) {
        assert(c == 'a' || c == 'A' || c == 'b' || c == 'B');
        E g = (c == 'a' || c == 'A') ? A : B;
        x = x * (c == 'a' || c == 'b' ? g : inv(g));
    }
    assert(x.wt() == 6);
    return x;
}

// Index 1 is the empty difference. Append a or b by doubling and
// adding 0 or 1. The last eight entries are the target module.
Mat tags(2 * L, Row(8));
void module() {
    // (b-1) from e z^i to the y-row. Checked in PrefixModule.py.
    const int Q[4][4] = {{1,0,0,0},{1,0,1,1},{2,1,1,2},{0,3,3,3}};
    tags[1][0] = 1;
    for (int j = 1; j < L; ++j) {
        for (int i = 0; i < 8; ++i) {
            if (i % 4 != 3) tags[2*j][i+1] = tags[j][i];
            if (i < 4) for (int k = 0; k < 4; ++k) {
                auto &u = tags[2*j+1][4+k];
                u = (u + tags[j][i] * Q[i][k]) % 5;
            }
        }
    }
    for (int j = L; j < 2*L; ++j) assert(tags[j] == Row(8));
}

Row extend(Row v) {
    assert(v.size() == coords.size()+1 && v.back() == 0);
    v.resize(nc);
    return v;
}

struct Orbit {
    Mat rows, brackets;
    explicit Orbit(E root) {
        vector<E> u(L);
        u[1] = root;
        for (int j = 1; j < L; ++j) {
            if (j > 1) u[j] = comm(u[j/2], j%2 ? B : A);
            assert(u[j].wt() >= 6 + len[j]);
            rows.push_back(extend(logrow(u[j])));
            for (int k = 1; k < j && 12 + len[j] + len[k] <= n; ++k)
                brackets.push_back(extend(logrow(comm(u[j], u[k]))));
        }
    }
};

int main() {
    setup();
    nc = int(coords.size()) + 8;
    assert(gen[0].s == "ab");
    module();
    Orbit one(word(control)), two(word(target));
    Mat full[7];
    for (int i = 0; i < 6; ++i) grid(i == 5 ? B : A*pw(B,i), 0,1,0,full[i]);
    grid(gen[0].e,1,2,0,full[6]);
    for (auto &set : full) for (auto &v : set) v = extend(std::move(v));

    int cases = 0;
    for (int s = 0; s < 64; ++s) {
        int count = __builtin_popcount(s);
        if (n == 14 ? count != 2 : count != 3 && count != 4) continue;
        ++cases;
        bool vertical = s & 32;
        Basis z;
        z.add(full[6]);
        for (int i = 0; i < 6; ++i) if (s >> i & 1) z.add(full[i]);
        assert(nc - z.depth() == (count == 2 ? 492 : count == 3 ? 119 : 54));
        z.add(one.rows);
        z.add(one.brackets);
        int order = nc - z.depth(); // eight untagged coordinates below degree five
        if (count >= 3) {
            assert(order == (count == 3 ? (vertical ? 76 : 56) : (vertical ? 39 : 36)));
            for (int k = 0; k < int(coords.size()); ++k)
                if (len[coords[k]] == 13) assert(!z.b[k].empty());
        }
        // Abelianize the normal closure of the second word.
        z.add(two.brackets);
        int base = z.depth();
        z.add(two.rows);
        int rank = z.depth() - base;
        if (count == 3) assert(rank == (vertical ? 13 : 8));
        if (count == 4) assert(rank == 0);
        z.pop(base);
        for (int j = 1; j < L; ++j) {
            Row v = two.rows[j-1];
            copy(tags[j].begin(), tags[j].end(), v.end()-8);
            z.add(v);
        }
        // The pure tags are precisely the tail of the ordered module basis.
        int dim = count == 2 ? 8 : count == 3 ? (vertical ? 6 : 5) : 0;
        for (int i = 0; i < 8; ++i)
            assert(z.b[nc-8+i].empty() == (i < dim));
        assert(z.depth() == base + rank + 8 - dim);
        cout << s << " order exponent " << order << " orbit rank " << rank
             << " module rank " << dim << '\n';
    }
    assert(cases == (n == 14 ? 15 : 35));
}
