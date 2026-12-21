// codex-8e3d. Standalone checker of the group, the two law families
// and the cost of the missing powers. Usage in Grid.md.
#ifdef NDEBUG
#error Run the checker with assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;

constexpr int n = 41;
using Row = array<unsigned char, n+1>;
const Row one{};
vector<int> tail[n+1][n+1];
int last[n+1], weight[n+1];

// Append i to a normal word. Skip commuting digits up to the first
// nonempty correction. Reinsert the suffix with corrections in order.
void append(Row& v, int i) {
    int j = i+1;
    while (j <= last[i] && (!v[j] || tail[i][j].empty())) ++j;
    v[i] = (v[i]+1)%5;
    if (j > last[i]) return;
    auto copy = v;
    fill(v.begin()+j, v.end(), 0);
    for (; j <= n; ++j) for (int k = 0; k < copy[j]; ++k) {
        append(v,j);
        for (int c : tail[i][j]) append(v,c);
    }
}
Row unit(int i) { Row v{}; v[i] = 1; return v; }
Row operator*(Row x, const Row& y) {
    for (int i = 1; i <= n; ++i)
        for (int j = 0; j < y[i]; ++j) append(x,i);
    return x;
}
Row inv(const Row& x) {
    Row y{};
    for (int i = n; i >= 1; --i)
        for (int j = 0; j < (5-x[i])%5; ++j) append(y,i);
    return y;
}
Row pw(Row x, int a) {
    Row y{};
    while (a-- > 0) y = y*x;
    return y;
}
Row conj(Row x, Row y) { return inv(y)*x*y; }
Row br(Row x, Row y) { return inv(x)*conj(x,y); }
Row word(string w) {
    Row r{};
    for (char c : w) {
        assert(c=='a' || c=='A' || c=='b' || c=='B');
        auto g = unit(c=='a' || c=='A' ? 1 : 2);
        r = r*(c=='a' || c=='b' ? g : inv(g));
    }
    return r;
}
void checkGroup() {
    int digits;
    assert(cin >> digits && digits == n);
    for (int i,j,l; cin >> i;) {
        assert(cin >> j >> l);
        assert(0 < i && i < j && j <= n && l > 0 && tail[i][j].empty());
        last[i] = max(last[i],j);
        while (l-- > 0) {
            int k;
            assert(cin >> k && k > j && k <= n);
            tail[i][j].push_back(k);
        }
    }
    assert(cin.eof());
    weight[1] = weight[2] = 1;
    int overlaps = 0;
    for (int j = 2; j <= n; ++j) for (int i = 1; i < j; ++i) {
        for (int k : tail[i][j]) weight[k] = max(weight[k],weight[i]+weight[j]);
        Row a = unit(i), b = unit(j), ab = a*b;
        for (int k : tail[i][j]) append(ab,k);
        assert(ab*pw(a,4) == b && pw(b,4)*ab == a);
        overlaps += 2;
        for (int k = j+1; k <= n; ++k) {
            Row bc = b*unit(k);
            for (int l : tail[j][k]) append(bc,l);
            assert(bc*a == unit(k)*ab);
            ++overlaps;
        }
    }
    assert(overlaps == 12300);
    for (int i = 1; i <= n; ++i) assert(0 < weight[i] && weight[i] <= 15);
    cout << overlaps << " critical overlaps, filtration ends by 16\n";
}

// Echelon forms for subgroups. The first nonzero coordinate is the pivot.
// 'reduce' cancels pivots by left multiplication, in increasing order.
struct Basis {
    array<Row,n+1> piv{}, ipiv{};
    vector<Row> rows;
    Row reduce(Row v) const {
        for (int i = 1; i <= n; ++i) if (v[i]) {
            if (!piv[i][i]) break;
            int r = v[i];
            while (r-- > 0) v = ipiv[i]*v;
            assert(!v[i]);
        }
        return v;
    }
    void add(Row w) {
        Row v = reduce(w);
        if (v == one) return;
        int i = 1;
        while (!v[i]) ++i;
        const int inverse[] = {0,1,3,2,4};
        Row p = pw(v,inverse[v[i]]);
        assert(p[i] == 1 && !piv[i][i]);
        piv[i] = p;
        ipiv[i] = inv(p);
        rows.push_back(p);
    }
    void close(const vector<Row>& act) {
        for (size_t i = 0; i < rows.size(); ++i) {
            auto w = rows[i];
            add(pw(w,5));
            for (auto g : act) add(conj(w,g));
            for (size_t j = 0; j < i; ++j) add(br(w,rows[j]));
        }
        for (auto w : rows) {
            assert(reduce(pw(w,5)) == one);
            for (auto g : act) assert(reduce(conj(w,g)) == one);
            for (auto g : rows) assert(reduce(br(w,g)) == one);
        }
    }
};
void checkGrids() {
    auto x = unit(2), y = unit(1), v = conj(x,y);
    Basis d;
    d.add(br(v,x));
    d.close({x,v});
    vector<Row> basis;
    vector<int> cost;
    for (int i = 1; i <= n; ++i) if (d.piv[i][i]) {
        auto w = d.piv[i];
        int c = 16;
        for (int j = 1; j <= n; ++j) if (w[j]) c = min(c,weight[j]);
        basis.push_back(w);
        cost.push_back(c);
    }
    assert(cost == vector<int>({3,4,5,6,7,7,8,9,9,10,11,12}));
    for (auto g : {x,v}) d.add(g);
    assert(d.rows.size() == 14);

    int count = 0;
    auto visit = [&](auto& self, size_t pos, int budget, Row z) -> void {
        if (pos == basis.size()) {
            ++count;
            auto yz = y*z;
            for (int i = 0; i < 5; ++i) {
                for (int j = 0; j < 5; ++j) assert(pw(pw(v,j)*z*pw(x,i),5) == one);
                auto w = pw(x,i)*yz;
                assert(pw(w,5) == one);
                for (int j = i; j < 5; ++j) assert(pw(w*pw(x,j)*yz,5) == one);
            }
            return;
        }
        for (int a = 0; a < 5 && budget >= 0; ++a, budget -= cost[pos]) {
            self(self,pos+1,budget,z);
            z = z*basis[pos];
        }
    };
    visit(visit,0,15,one);
    assert(count == 89);
    cout << count << " filtered products, 45 fifth powers each\n";
}

void checkPowers() {
    Row a = unit(1), b = unit(2);
    Basis whole;
    whole.add(a);
    whole.add(b);
    whole.close({a,b});
    assert(whole.rows.size() == n);
    Row J = word("aabABABaBBabAbABababABBABaBabAABabbabAbbAB");
    Row L = word("abAABBaBabABBABBababAbABBaBBabABABBaabAbbABBabb");
    assert(J == pw(unit(41),4) && L == unit(41));
    // The two signed roots of the 25-point conjugator test.
    Row p = word("AABAAbaaBaabb"), q = inv(word("AABAAbbaaBaab"));
    assert(pw(p,5) == pw(J,3) && pw(q,5) == pw(J,3));
    assert(pw(pw(p,2),5) == J);
    Row X = pw(word("AAbAB"),5), Y = pw(word("AAbAbb"),5);
    for (int i = 35; i <= n; ++i)
        for (int j = i+1; j <= n; ++j) assert(tail[i][j].empty());
    Basis m;
    for (auto w : {X,Y}) {
        for (int i = 1; i < 35; ++i) assert(!w[i]);
        m.add(w);
    }
    assert(X[35] == 1 && X[36] == 1 && Y[35] == 3 && Y[36] == 4);
    m.close({a,b});
    for (size_t size : {7,5,4,3,2,0}) {
        assert(m.rows.size() == size);
        if (size) assert(m.reduce(J) == one);
        Basis next;
        for (auto w : m.rows) for (auto g : {a,b}) next.add(br(w,g));
        next.close({a,b});
        m = next;
    }
    // Each projective direction spans its six-dimensional preimage.
    for (auto w : {Y,X,X*Y,X*pw(Y,2),X*pw(Y,3),X*pw(Y,4)}) {
        Basis line;
        line.add(w);
        line.close({a,b});
        assert(line.rows.size() == 6 && line.reduce(J) == one);
    }
    assert(br(X*inv(Y),word("BB")) == J);
    for (auto w : {X,Y}) {
        set<Row> seen{w};
        vector<Row> q{w};
        for (size_t i = 0; i < q.size(); ++i) for (auto g : {a,b}) {
            auto t = conj(q[i],g);
            if (seen.insert(t).second) q.push_back(t);
        }
        assert(q.size() == 625 && !seen.count(w*J));
        assert(w*inv(conj(w,word("AB")))*conj(w,word("A"))*inv(conj(w,b)) == J);
    }
    cout << "41 digits generated, J2 = g41^4, L = g41, cost 4\n";
}

int main() {
    checkGroup();
    checkGrids();
    checkPowers();
}
