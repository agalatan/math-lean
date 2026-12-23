// research/burnside-star/rank/SingleCover.cpp
// codex-2127, #750. Run with FiveTable.txt in the working directory.
#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

using Row = vector<unsigned char>;
using Word = vector<int>;
using Key = pair<int,int>;
const string J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
const string J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
const vector<vector<string>> pairs = {
    {"AABAb","AAbAB"}, {"ABBaB","ABaBB"}, {"AABab","AAbaB"}, {"ABBab","ABabb"}
};

struct Rules {
    int n = 41;
    map<Key,Word> rhs;
    set<Key> definitions;

    Rules() {
        ifstream f("FiveTable.txt");
        assert(f);
        string line;
        while (getline(f,line)) {
            istringstream z(line);
            int i,j,k;
            z >> i >> j;
            assert(z && 1 <= i && i <= 8 && i < j && j <= n);
            Key p{i,j};
            assert(!rhs.count(p));
            while (z >> k) rhs[p].push_back(k);
            assert(z.eof() && !rhs[p].empty());
        }
        set<int> seen;
        for (auto &[p,w] : rhs)
            if (w.size() == 1 && seen.insert(w[0]).second) definitions.insert(p);
        assert(seen.size() == 39);
    }
};

struct Space {
    int m;
    map<int,Row> piv;
    explicit Space(int m) : m(m) {}
    void reduce(Row &v, bool add=false) {
        for (int i=0; i<m; ++i) if (v[i]) {
            auto it = piv.find(i);
            if (it != piv.end()) {
                int f = 5-v[i];
                for (int j=i; j<m; ++j) v[j] = (v[j]+f*it->second[j])%5;
            } else if (add) {
                const int inv[] = {0,1,3,2,4};
                int f = inv[v[i]];
                for (int j=i; j<m; ++j) v[j] = v[j]*f%5;
                piv[i] = v;
                return;
            }
        }
    }
    void add(Row v) { reduce(v,true); }
    int dim() const { return m-int(piv.size()); }
};

// Give one error to every power and every swap outside the abelian tail.
// Inserting i to the right of a collected product rebuilds the displaced
// suffix starting at the first noncommuting j (or at i+1 for a carry).
struct Cover {
    Rules base;
    int n,m;
    vector<Key> keys;
    vector<vector<Word>> r;
    vector<vector<int>> idx;
    Row a,t;
    Space space;

    explicit Cover(const Rules &p) : base(p), n(p.n), m(9*n-36),
        r(n+1,vector<Word>(n+1)), idx(n+1,vector<int>(n+1,-1)),
        a(n+1), t(m), space(m) {
        for (int i=1; i<=n; ++i) for (int j=i; j<=(i<=8?n:i); ++j) {
            idx[i][j] = int(keys.size());
            keys.emplace_back(i,j);
            auto it = base.rhs.find({i,j});
            if (it != base.rhs.end()) r[i][j] = it->second;
            for (int k : r[i][j]) assert(k>j && k<=n && (i<3 || k>=9));
        }
        assert(m == int(keys.size()));
        for (auto [i,j] : base.definitions) {
            Row v(m);
            assert(idx[i][j]>=0);
            v[idx[i][j]] = 1;
            space.add(v);
        }
        assert(int(space.piv.size()) == n-2);
        check();
    }
    void err(int i, int j, int x=1) {
        int k = idx[i][j];
        assert(k>=0);
        t[k] = (t[k]+x)%5;
    }
    void put(int i) {
        bool carry = ++a[i]==5;
        int b = carry ? i+1 : n+1;
        if (i<=8) for (int j=i+1; j<=n; ++j) if (a[j]) {
            err(i,j,a[j]);
            if (!r[i][j].empty() && j<b) b=j;
        }
        if (carry) {
            a[i] = 0;
            err(i,i);
        }
        if (i>=9) {
            if (carry) word(r[i][i]);
            return;
        }
        if (b>n) return;
        Row suffix(a.begin()+b,a.end());
        fill(a.begin()+b,a.end(),0);
        if (carry) word(r[i][i]);
        for (int j=b; j<=n; ++j) for (int l=0; l<suffix[j-b]; ++l) {
            put(j);
            word(r[i][j]);
        }
    }
    void clear() {
        fill(a.begin(),a.end(),0);
        fill(t.begin(),t.end(),0);
    }
    void word(const Word &w) { for (int k : w) put(k); }
    void spell(const string &s) {
        clear();
        for (char c : s) {
            assert(string("abAB").find(c)!=string::npos);
            for (int z=0; z<(c=='A'||c=='B'?4:1); ++z) put(c=='a'||c=='A'?1:2);
        }
    }
    void impose(const string &s) {
        spell(s);
        assert(a==Row(n+1));
        space.add(t);
    }
    void law(const string &s) { impose(s+s+s+s+s); }
    int order(const string &s) {
        spell(s);
        int e=1;
        while (a!=Row(n+1)) {
            assert(e<15625);
            Row v=a;
            for (int i=1; i<=8; ++i) assert(!v[i]);
            clear();
            for (int j=9; j<=n; ++j) for (int k=0; k<5*v[j]; ++k) put(j);
            e*=5;
        }
        return e;
    }
    void check() {
        Row x,y;
        auto save = [&]() { x=a; y=t; clear(); };
        auto compare = [&]() {
            assert(a==x);
            if (t!=y) {
                for (int q=0; q<m; ++q) y[q]=(y[q]+5-t[q])%5;
                space.add(y);
            }
            clear();
        };
        clear();
        // Tail-only overlaps are automatic for commuting generators with
        // triangular power rules. Check all others, counting both first moves.
        for (int i=1; i<=8; ++i) {
            word(r[i][i]); put(i); err(i,i); save();
            put(i); word(r[i][i]); err(i,i); compare();
            for (int j=i+1; j<=n; ++j) {
                put(j); word(r[i][i]); err(i,i); save();
                put(i); put(j); word(r[i][j]); err(i,j);
                for (int l=0; l<4; ++l) put(i);
                compare();

                word(r[j][j]); put(i); err(j,j); save();
                for (int l=0; l<4; ++l) put(j);
                put(i); put(j); word(r[i][j]); err(i,j); compare();

                for (int k=j+1; k<=n; ++k) {
                    put(j); put(k); word(r[j][k]);
                    if (j<=8) err(j,k);
                    put(i); save();
                    put(k); put(i); put(j); word(r[i][j]); err(i,j); compare();
                }
            }
        }
    }
    Rules extend() {
        Rules out=base;
        vector<int> freeCols;
        for (int i=0; i<m; ++i) if (!space.piv.count(i)) {
            freeCols.push_back(i);
            assert(out.definitions.insert(keys[i]).second);
        }
        for (int i=0; i<m; ++i) {
            Row e(m);
            e[i]=1;
            space.reduce(e);
            for (int j=0; j<int(freeCols.size()); ++j)
                for (int k=0; k<e[freeCols[j]]; ++k) out.rhs[keys[i]].push_back(n+1+j);
        }
        out.n+=int(freeCols.size());
        return out;
    }
};

set<string> small,big;
char flip(char c) { return c>='a' ? char(c-'a'+'A') : char(c-'A'+'a'); }
void enumerate(const string &s="") {
    if (!s.empty() && flip(s.front())!=s.back() && (s+s).find(s,1)==s.size()) {
        string v,best=s;
        for (auto it=s.rbegin(); it!=s.rend(); ++it) v+=flip(*it);
        for (const string &w : {s,v}) for (size_t j=0; j<w.size(); ++j)
            best=min(best,(w+w).substr(j,w.size()));
        (s.size()==5?big:small).insert(best);
    }
    if (s.size()<5) for (char c : string("ABab"))
        if (s.empty() || flip(s.back())!=c) enumerate(s+c);
}

struct Result { int n,j1,j2; };
Result solve(const Cover &first, const set<string> &laws, const string &extra="") {
    Cover c=first;
    while (true) {
        for (const string &w : laws) c.law(w);
        if (!extra.empty()) c.impose(extra);
        if (c.space.dim()==0) return {c.n,c.order(J1),c.order(J2)};
        assert(c.n+c.space.dim()<=91);
        c=Cover(c.extend());
        for (const string &w : small) c.law(w);
    }
}
set<string> omit(int mask) {
    auto laws=big;
    for (int i=0; i<4; ++i) if ((mask>>i)&1)
        for (auto &w : pairs[i]) assert(laws.erase(w)==1);
    return laws;
}
int main() {
    enumerate();
    assert(small.size()==17 && big.size()==24);
    Cover first{Rules()};
    assert(first.space.dim()==16);
    for (const string &w : small) first.law(w);
    assert(first.space.dim()==4);
    for (int i=0; i<2; ++i) for (const auto &w : pairs[i]) {
        auto [n,x,y]=solve(first,{w});
        cout << w << " " << n << " orders " << x << " " << y << endl;
        assert(n==91 && x==5 && y==5);
    }
    // Remaining minimal finite cases from SingleFifth.py.
    for (const string &x : pairs[2]) for (const string &y : pairs[3]) {
        auto z=solve(first,{x,y});
        cout << x << " " << y << " " << z.n << " orders " << z.j1 << " " << z.j2 << endl;
        assert(z.n==66 && z.j1==5 && z.j2==5);
    }
    for (int i=2; i<=3; ++i) for (const string &x : pairs[i]) {
        auto z = i==2 ? solve(first,{x,"AAbab","AABaB"}) : solve(first,{x,"ABBAb","ABAbb"});
        cout << x << " with auxiliary pair " << z.n << " orders " << z.j1 << " " << z.j2 << endl;
        assert(z.n==87 && z.j1==5 && z.j2==5);
    }
    for (int i=0; i<4; ++i) {
        auto [n,x,y]=solve(first,omit(1<<i));
        cout << "miss " << i+1 << " " << n << " orders " << x << " " << y << endl;
        assert(n==47 && x==5 && y==5);
    }
    // Extremal negative cases with one word imposed.
    for (int i=0; i<4; ++i) for (int j=i+1; j<4; ++j) {
        auto laws=omit((1<<i)|(1<<j));
        auto u=solve(first,laws,J1);
        assert(u.j1==1 && u.j2==5 && u.n==(i==0&&j==2?59:47));
        cout << "miss " << i+1 << j+1 << " with J1 " << u.n << " order " << u.j2 << endl;
        if (j<3) {
            auto v=solve(first,laws,J2);
            assert(v.j2==1 && v.j1==5 && v.n==u.n);
            cout << "miss " << i+1 << j+1 << " with J2 " << v.n << " order " << v.j1 << endl;
        }
    }
    auto v=solve(first,omit(8),J2);
    assert(v.n==42 && v.j2==1 && v.j1==5);
    // Extremal positive cases. Select from each pair except skip.
    for (int skip=0; skip<=4; ++skip) {
        int count=0;
        for (int t=0; t<16; ++t) {
            if (skip<4 && ((t>>skip)&1)) continue;
            set<string> laws;
            for (int i=0; i<4; ++i) if (i!=skip) laws.insert(pairs[i][(t>>i)&1]);
            auto u=solve(first,laws,skip==4?"":J1);
            assert(u.n==(skip==0||skip==2?46:41) && u.j1==1 && u.j2==1);
            if (skip<3) {
                auto w=solve(first,laws,J2);
                assert(w.n==u.n && w.j1==1 && w.j2==1);
            }
            ++count;
        }
        assert(count==(skip==4?16:8));
        cout << "positive tests, omitted pair " << (skip+1)%5 << ", " << count << " choices" << endl;
    }
}
