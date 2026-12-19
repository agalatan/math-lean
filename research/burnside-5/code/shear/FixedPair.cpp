// codex-8e3d, #86. Fixed pair in Burnside-ThreePoints, section on one involution.
// Right-coset scan adapted from code/range/Scan.cpp (itself based on
// code/shift/twelve.cpp). The six letters are b,B,x,X,c,C in that order.
// No new name is assumed distinct. Only a closed table gives a bound.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <utility>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;

using Word = vector<int>;
Word inverse(Word w) {
    reverse(w.begin(), w.end());
    for (int &a : w) a ^= 1;
    return w;
}
struct Relators {
    vector<Word> rels, scans[6];
    void add(Word w, bool fifth=false) {
        int n = int(w.size());
        if (fifth) {
            Word root = w;
            for (int i=1;i<5;i++) w.insert(w.end(),root.begin(),root.end());
        }
        rels.push_back(w);
        for (auto v : {w,inverse(w)}) for (int i=0;i<n;i++) {
            scans[v[0]].emplace_back(v.begin()+1,v.end());
            rotate(v.begin(),v.begin()+1,v.end());
        }
    }
};
struct Scan {
    static constexpr int letters=6;
    // Each positive name denotes a right coset of the base subgroup. Index 0 is
    // reserved for a missing edge. Fresh names can denote old cosets.
    struct Node { int parent, e[6]; };
    struct Edge { int a,x,b; };
    vector<Node> nodes;
    vector<Edge> pending;
    vector<pair<int,int>> merges;
    int find(int a) {
        while (a!=nodes[a].parent) a=nodes[a].parent=nodes[nodes[a].parent].parent;
        return a;
    }
    int step(int a,int x) { return find(nodes[find(a)].e[x]); }
    void connect(int a,int x,int b) {
        int f=step(a,x), r=step(b,x^1);
        if (f) { if (f!=b) merges.emplace_back(f,b); return; }
        if (r) { if (r!=a) merges.emplace_back(r,a); return; }
        nodes[a].e[x]=b; nodes[b].e[x^1]=a;
        pending.push_back({a,x,b});
    }
    void set(int a,int x,int b) {
        int f=step(a,x);
        if (f) { if (f!=b) merges.emplace_back(f,b); return; }
        nodes[a].e[x]=b; pending.push_back({a,x,b});
    }
    void identify() {
        while (!merges.empty()) {
            auto [i,j]=merges.back(); merges.pop_back();
            int a=find(i), b=find(j);
            if (a==b) continue;
            if (a>b) swap(a,b);
            nodes[b].parent=a;
            for (int x=0;x<letters;x++) {
                int t=find(nodes[b].e[x]);
                if (t) {set(a,x,t); set(t,x^1,a);}
            }
        }
    }
    // The known edge a --x--> b starts a cyclic relator xw. Fill
    // its only missing edge, or identify forced equal endpoints.
    void scan(int a,int b,const Word &w) {
        int i=0,j=int(w.size())-1,z;
        while (i<=j && (z=step(b,w[i]))) { b=z; ++i; }
        if (i>j) { if(a!=b) merges.emplace_back(a,b); return; }
        while (i<j && (z=step(a,w[j]^1))) { a=z; --j; }
        if (i==j) connect(b,w[i],a);
    }
    void propagate(const Relators &r) {
        while (!pending.empty()) {
            Edge e=pending.back(); pending.pop_back();
            for (const Word &w : r.scans[e.x]) {
                scan(find(e.a),find(e.b),w);
                if (!merges.empty()) identify();
            }
        }
    }
    int run(const Relators &r,int limit,const int other) {
        nodes.clear(); nodes.push_back({}); nodes.push_back({1,{}});
        pending.clear(); merges.clear();
        connect(1,0,1); propagate(r);
        connect(1,other,1); propagate(r);
        for (int i=1;i<int(nodes.size());i++) if (i==find(i)) {
            for (int x=0;x<letters;x++) if (!step(i,x)) {
                int n=int(nodes.size());
                if (n>limit) return 0;
                nodes.push_back({n,{}});
                connect(find(i),x,n); propagate(r);
            }
        }
        int count=0;
        assert(step(1,0)==1);
        assert(step(1,other)==1);
        for (int i=1;i<int(nodes.size());i++) if (i==find(i)) {
            count++;
            for(int x=0;x<letters;x++) {
                assert(step(i,x)>0);
                assert(step(step(i,x),x^1)==i);
            }
            for (const Word &w : r.rels) {
                int a=i;
                for (int x : w) a=step(a,x);
                assert(a==i);
            }
        }
        return count;
    }
};

int main() {
    Relators r;
    // A subset of the exponent-five laws. One rotation for each root
    // and its inverse suffices, as add registers all the cyclic scans.
    for (int a : {0,2,4}) {
        r.add({a},true);
        for (int b : {0,2,4}) if (a<b) for (int j : {b,b+1}) {
            r.add({a,j},true);
            r.add({a,a,j},true);
            r.add({a,j,j},true);
        }
    }
    for (int a : {2,3}) for (int b : {4,5}) {
        r.add({0,a,b},true);
        r.add({0,b,a},true);
    }
    r.add({0,4,1,5});             // b and c commute
    r.add({2,0,2,5,3,0,3,5});     // x b x C X b X C
    Scan s;
    int n = s.run(r,80000,4);      // cosets of <b,c>
    cout << "names " << s.nodes.size()-1 << ", survivors " << n << endl;
    assert(n==3125 && s.nodes.size()-1==17137);
}
