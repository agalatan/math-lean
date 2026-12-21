// research/burnside-factors/Syllables.cpp
// codex-2127 · #384. Fold based powers in C5*C5, by syllable radius.
#include <algorithm>
#include <cassert>
#include <deque>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif
using namespace std;

struct Point {
    int up = -1; // negative size or parent
    int edge[2] = {-1,-1};
};
deque<Point> graph;
int merged = 0, cycles = 0;
int fresh() {
    assert(graph.size()<400000000);
    graph.emplace_back();
    return int(graph.size())-1;
}
int root(int i) {
    if (graph[i].up<0) return i;
    return graph[i].up=root(graph[i].up);
}
int points() { return int(graph.size())-merged; }
int freeRank() { return 1+4*cycles-points(); }

int moveBy(int i,int color,int amount) {
    i=root(i);
    if (graph[i].edge[color]<0) {
        ++cycles;
        int j=i;
        for (int k=0;k<4;++k) {
            int v=fresh();
            graph[j].edge[color]=v;
            j=v;
        }
        graph[j].edge[color]=i;
    }
    while (amount-->0) i=root(graph[i].edge[color]);
    return i;
}

void identify(int i,int j) {
    vector<pair<int,int>> pending{{i,j}};
    int lostEdges=0;
    while (!pending.empty()) {
        auto [p,q]=pending.back();
        pending.pop_back();
        p=root(p);
        q=root(q);
        if (p==q) continue;
        ++merged;
        if (graph[p].up>graph[q].up) swap(p,q);
        graph[p].up+=graph[q].up;
        graph[q].up=p;
        for (int c:{0,1}) {
            int u=graph[p].edge[c], v=graph[q].edge[c];
            if (u<0) graph[p].edge[c]=v;
            else if (v>=0) {
                ++lostEdges;
                pending.emplace_back(u,v);
            }
        }
    }
    assert(lostEdges%5==0);
    cycles-=lostEdges/5;
}

int accepted=0, stalled=0, dropped=0;
bool priority,emitBasis;
void insertRoot(int start,const vector<int>& w) {
    vector<pair<int,int>> s;
    for (int k=0;k<5;++k) for (int j=0;j<int(w.size());++j) {
        int c=start^(j&1), d=w[j];
        if (!s.empty() && s.back().first==c) {
            d=(s.back().second+d)%5;
            s.pop_back();
        }
        if (d) s.emplace_back(c,d);
    }
    int oldRank=freeRank();
    int p=root(0);
    for (auto [c,d]:s) p=moveBy(p,c,d);
    if (p==root(0)) {
        assert(freeRank()==oldRank);
        return;
    }
    if (emitBasis) {
        cout<<start<<" ";
        for (int digit:w) cout<<digit;
        cout<<"\n";
    }
    ++accepted;
    identify(0,p);
    int delta=freeRank()-oldRank;
    if (delta==1) return;
    assert(!priority);
    assert(delta==0 || delta==-1);
    if (delta==0) ++stalled;
    else ++dropped;
    cout<<"exception "<<start<<" ";
    for (int digit:w) cout<<digit;
    cout<<" "<<delta<<"\n";
}

void audit() {
    int live=0, filled=0;
    for (int i=0;i<int(graph.size());++i) if (graph[i].up<0) {
        ++live;
        for (int c:{0,1}) if (graph[i].edge[c]>=0) {
            ++filled;
            int p=i;
            for (int k=1;k<=5;++k) {
                assert(graph[p].edge[c]>=0);
                p=root(graph[p].edge[c]);
                assert((p==i)==(k==5));
            }
        }
    }
    assert(live==points() && filled==5*cycles);
}

int main(int argc,char** argv) {
    emitBasis=argc==2 && string(argv[1])=="basis";
    if (argc>2 || (argc==2 && !emitBasis && string(argv[1])!="lex")) return 2;
    priority=argc==1 || emitBasis;
    fresh();
    for (int m=1;m<=10;++m) {
        int before=freeRank();
        accepted=stalled=dropped=0;
        if (m==10 && priority) {
            for (int i=1;i<=4;++i) for (int j=1;j<=4;++j) {
                int x=(10-2*i)%5;
                insertRoot(0,{i,j,x,j,x,j,x,j,x,2*j%5});
            }
            assert(accepted==16);
        }
        // Digits 1..4. For odd lengths keep the smaller of a word
        // and its inverse. For even lengths keep the one starting in a.
        for (int start=0;start<=(m%2);++start) {
            for (int code=0;code<(1<<(2*m));++code) {
                vector<int> w;
                int inverse=0;
                for (int j=0;j<m;++j) {
                    int d=1+((code>>(2*(m-j-1)))&3);
                    w.push_back(d);
                    inverse|=(4-d)<<(2*j);
                }
                if (m%2 && code>inverse) continue;
                insertRoot(start,w);
            }
        }
        audit();
        assert(freeRank()-before==accepted-stalled-2*dropped);
        (emitBasis?cerr:cout)<<m<<" points="<<points()<<" cycles="<<cycles
            <<" rank="<<freeRank()<<" accepted="<<accepted
            <<" stalled="<<stalled<<" dropped="<<dropped<<endl;
    }
}
