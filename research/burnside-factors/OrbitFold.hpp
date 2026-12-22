// research/burnside-factors/OrbitFold.hpp
// codex-2127 · #398. Included by Persistence.cpp after Word and Row.
#pragma once

namespace OrbitFold {
// A slot 5*i+k is point k of orbit i. A link connects two slots
// representing the same point in the two different colors. Unlinked
// leaves require no extra allocation.
struct Orbit {
    int up=-1, next[5]={-1,-1,-1,-1,-1};
};
vector<Orbit> graph;
int filled=0,live=0;
int fresh() {
    assert(graph.size()<230000000);
    ++live;
    graph.emplace_back();
    return 5*(int(graph.size())-1);
}
int rot(int p,int d) { return p-p%5+(p%5+d)%5; }
// A parent points to the slot representing position zero. Other
// positions follow by cyclic translation, including on path compression.
int root(int p) {
    auto& up=graph[p/5].up;
    if (up<0) return p;
    up=root(up);
    return rot(up,p%5);
}
int cross(int p,bool extend=true) {
    int q=graph[p/5].next[p%5];
    if (q<0) {
        assert(extend);
        q=fresh();
        graph[p/5].next[p%5]=q;
        graph[q/5].next[0]=p;
        filled+=2;
    }
    return root(q);
}
// Matching two slots also matches every rotated pair of slots.
// Already defined links on both sides force another identification.
void identify(int i,int j) {
    vector<pair<int,int>> pending{{i,j}};
    while (!pending.empty()) {
        auto [p,q]=pending.back();
        pending.pop_back();
        p=root(p);
        q=root(q);
        if (p==q) continue;
        assert(p/5!=q/5);
        if (graph[p/5].up>graph[q/5].up) swap(p,q);
        Orbit &a=graph[p/5],&b=graph[q/5];
        int offset=(5+p%5-q%5)%5;
        a.up+=b.up;
        b.up=p-p%5+offset;
        --live;
        for (int k=0;k<5;k++) {
            int& x=a.next[(offset+k)%5];
            int y=b.next[k];
            if (x<0) x=y;
            else if (y>=0) {
                --filled;
                pending.emplace_back(x,y);
            }
        }
    }
}
int freeRank() {
    assert(filled%2==0);
    return 1+filled/2-live;
}
void audit() {
    int count=0,links=0;
    for (int i=0;i<int(graph.size());i++) if (graph[i].up<0) {
        count++;
        for (int k=0;k<5;k++) if (graph[i].next[k]>=0) {
            links++;
            int p=root(graph[i].next[k]),t=graph[p/5].next[p%5];
            assert(t>=0&&root(t)==5*i+k);
        }
    }
    assert(count==live&&links==filled);
}

void fold(const Word& w) {
    int color=w.start, p=root(5*color);
    walk(w,[&](int c,int d) {
        if (c!=color) p=cross(p);
        p=rot(p,d);
        color=c;
    });
    if (p!=root(5*color)) identify(p,5*color);
}

// Compute the integral a-edge vector in the finished incidence graph.
Row trace(const Word& w) {
    Row r;
    int color=w.start, p=root(5*color);
    walk(w,[&](int c,int d) {
        if (c!=color) p=cross(p,false);
        if (!c) add(r,p,1);
        p=rot(p,d);
        if (!c) add(r,p,-1);
        color=c;
    });
    assert(p==root(5*color));
    return r;
}

void transition(const vector<Word>& words,const vector<Word>& core,
                const vector<Row>& deps) {
    graph.reserve(230000000);
    int base=fresh();
    int other=cross(base);
    assert(base==0 && other==5);
    for (size_t i=0;i<words.size();++i) {
        fold(words[i]);
        if (i+1==1393296) assert(freeRank()==1393296);
    }
    audit();
    cout<<"Rank at eleven "<<freeRank()<<endl;
    assert(freeRank()==5569312);

    // Every relation from level ten in this graph must vanish under
    // projection. Test the triangular basis of that projected kernel.
    map<int,Row> pivots;
    int count=0;
    for (const Row& dep:deps) {
        if (core[dep.rbegin()->first].digits.size()==11) continue;
        ++count;
        Row r;
        for (auto [i,c]:dep) subtract(r,trace(core[i]),-c);
        while (!r.empty()) {
            auto [p,x]=*r.rbegin();
            if (!pivots.count(p)) {
                assert(abs(x)==1);
                pivots.emplace(p,std::move(r));
                break;
            }
            const auto& a=pivots.at(p);
            subtract(r,a,x*a.rbegin()->second);
        }
    }
    cout<<"Level-ten relations "<<count<<", still independent "<<pivots.size()
        <<", killed "<<count-pivots.size()<<endl;
    assert(count==784 && pivots.size()==432);
    vector<Orbit>().swap(graph);
}
} // namespace OrbitFold
