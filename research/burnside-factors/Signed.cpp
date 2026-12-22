// research/burnside-factors/Signed.cpp
// codex-2127 · #378. A finite pointed action for signed J2 relations.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif
using namespace std;

using Word = vector<int>;
constexpr int radius = 13, conjugators = 11;
const string pentagon = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";

// Each point i represents a block of five states, encoded 5*i+s.
// Translation T increments s. All edges and folds commute with T.
int shiftBy(int p, int k) {
    return p - p%5 + (p%5 + k)%5;
}
struct Point {
    int up = -1; // negative size or translated parent
    int edge[2] = {-1,-1};
};
deque<Point> graph;
int fresh() {
    assert(graph.size() < 400000000);
    graph.emplace_back();
    return int(graph.size()-1)*5;
}
int findPoint(int p) {
    int& up = graph[p/5].up;
    if (up < 0) return p;
    up = findPoint(up);
    return shiftBy(up,p%5);
}
int step(int p, int t) {
    p = findPoint(p);
    int& dest = graph[p/5].edge[t];
    if (dest < 0) {
        int j = p-p%5;
        for (int k=0;k<4;++k) {
            int v = fresh();
            graph[j/5].edge[t] = v;
            j = v;
        }
        graph[j/5].edge[t] = p-p%5;
    }
    return findPoint(shiftBy(dest,p%5));
}
int follow(int p, const Word& w) {
    for (int t:w) p=step(p,t);
    return p;
}
bool identify(int u, int v) {
    vector<pair<int,int>> pending{{u,v}};
    while (!pending.empty()) {
        auto [p,q] = pending.back();
        pending.pop_back();
        p = findPoint(p);
        q = findPoint(q);
        if (p==q) continue;
        // A conflict would need its own proof in the free group.
        if (p/5==q/5) return false;
        if (graph[p/5].up > graph[q/5].up) swap(p,q);
        auto& winner = graph[p/5];
        auto& child = graph[q/5];
        winner.up += child.up;
        child.up = shiftBy(p,5-q%5);
        for (int t:{0,1}) {
            if (child.edge[t]<0) continue;
            int dest = shiftBy(child.edge[t],5-child.up%5);
            if (winner.edge[t]<0) winner.edge[t] = dest;
            else pending.emplace_back(winner.edge[t],dest);
        }
    }
    return true;
}

// D normal forms of signed length at most n. Each syllable costs
// 1 or 2 and its exponent is represented by 1,2,3,4 forward steps.
template<class Callback>
void enumerate(int n, int prev, Word& w, const Callback& visit) {
    visit(w);
    for (int t:{0,1}) if (t!=prev) {
        for (int j=1;j<=4;++j) {
            int cost = min(j,5-j);
            if (cost>n) continue;
            w.insert(w.end(),j,t);
            enumerate(n-cost,t,w,visit);
            w.resize(w.size()-j);
        }
    }
}
Word spelling() {
    Word w;
    for (char c:pentagon)
        w.insert(w.end(),(c=='a'||c=='b')?1:4,(c=='b'||c=='B')?1:0);
    return w;
}

// Export a total action. A missing edge fixes that entire block.
// Replay below only reads the table and has no access to the folds.
using Action = vector<array<int,2>>;
Action freeze() {
    vector<int> first(graph.size(),-1);
    int n = 0;
    for (size_t i=0;i<graph.size();++i)
        if (graph[i].up<0) first[i] = 5*n++;
    int base = findPoint(0);
    swap(first[base/5],*find(first.begin(),first.end(),0));
    auto index = [&](int p) {
        p = findPoint(p);
        return first[p/5]+p%5;
    };
    Action a(n);
    for (size_t i=0;i<graph.size();++i) if (first[i]>=0)
        for (int t:{0,1}) {
            int j = graph[i].edge[t];
            a[first[i]/5][t] = j<0 ? first[i] : index(j);
        }
    // Shifting every state by the same amount commutes with the
    // action, so the base may use residue zero.
    graph.clear();
    return a;
}
void verify(const Action& a) {
    assert(!a.empty());
    auto apply = [&](int p,int t) {
        int dest = a.at(p/5).at(t);
        assert(dest>=0 && dest/5<int(a.size()));
        return 5*(dest/5)+(dest%5+p%5)%5;
    };
    for (int i=0;i<int(a.size());++i) for (int t:{0,1}) {
        int p=5*i;
        for (int k=0;k<5;++k) p=apply(p,t);
        assert(p==5*i);
    }
    // Independent enumeration by signed letter, rejecting only
    // immediate inverses and three consecutive identical letters.
    int tests=0, marks=0;
    auto visit = [&](auto&& recurse, string& w, int p)->void {
        auto read = [&](int u,const string& s) {
            for (char c:s) {
                int t = c=='b'||c=='B';
                u = apply(u,t);
                if (c=='A'||c=='B') for (int j=0;j<3;++j) u=apply(u,t);
            }
            return u;
        };
        int q=p;
        for (int k=1;k<5;++k) q=read(q,w);
        assert(q==0);
        ++tests;
        if (int(w.size())<=conjugators) {
            assert(read(p,pentagon)==5*(p/5)+(p%5+1)%5);
            ++marks;
        }
        if (int(w.size())==radius) return;
        for (char c:string("aAbB")) {
            if (!w.empty() && (w.back()^32)==c) continue;
            if (w.size()>=2 && w.back()==c && w[w.size()-2]==c) continue;
            w.push_back(c);
            recurse(recurse,w,read(p,string(1,c)));
            w.pop_back();
        }
    };
    string w;
    visit(visit,w,0);
    cout<<a.size()<<" blocks, "<<tests<<" fifth powers, "<<marks<<" pentagon translates\n";
}
int main() {
    // Negative control. A pointed fifth power cannot also translate
    // the base by one. Use the same edges and folding rule.
    fresh();
    Word control{0,1,0,1,0,1,0,1,0,1};
    assert(identify(follow(0,control),0));
    assert(!identify(follow(findPoint(0),control),1));
    graph.clear();

    fresh();
    Word w, x=spelling();
    enumerate(radius,-1,w,[](const Word& v) {
        int p=findPoint(0);
        for (int k=0;k<5;++k) p=follow(p,v);
        assert(identify(p,0));
    });
    enumerate(conjugators,-1,w,[&](const Word& v) {
        int p=follow(findPoint(0),v);
        assert(identify(follow(p,x),shiftBy(p,1)));
    });
    verify(freeze());
}
