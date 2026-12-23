// codex-8e3d, #724. Natural shifts of the commutator.
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Word=vector<int>;
int v(int i,int e=1) {return 2*((i+10)%5)+(e<0);}
Word inverse(Word w) {
    reverse(w.begin(),w.end());
    for (int &a:w) a^=1;
    return w;
}
Word join(Word x,const Word &y) {
    x.insert(x.end(),y.begin(),y.end());
    return x;
}
vector<Word> relators(const Word &p) {
    Word y[5], z[5];
    vector<Word> rels;
    for(int i=0;i<5;++i) {
        rels.emplace_back(5,v(i));
        for (int a:p) {
            y[i].push_back(v(i+a/2)^(a&1));
            z[i].push_back(v(i-1-a/2)^1^(a&1));
        }
    }
    for(int i=0;i<5;++i) {
        rels.push_back(join(y[i],inverse(z[i])));
        rels.push_back(join({v(i,-1)},join(y[(i+1)%5],inverse(y[i]))));
    }
    for(int step:{1,2}) for(int e=1;e<5;++e) {
        Word w;
        for(int j=0;j<5;++j) w.insert(w.end(),e,v(step*j));
        rels.push_back(w);
    }
    return rels;
}
struct Table {
    struct Node {int parent, edge[10];};
    vector<Node> nodes;
    int find(int a) {
        while(a!=nodes[a].parent) a=nodes[a].parent=nodes[nodes[a].parent].parent;
        return a;
    }
    int step(int a,int x) {return find(nodes[find(a)].edge[x]);}
    vector<pair<int,int>> pending;
    void link(int a,int x,int b) {
        int f=step(a,x);
        if (!f) nodes[a].edge[x]=b;
        else if (f!=b) pending.emplace_back(f,b);
    }
    void merge(int i,int j) {
        pending.emplace_back(i,j);
        while(!pending.empty()) {
            auto [u,v]=pending.back();
            pending.pop_back();
            int a=find(u),b=find(v);
            if(a==b) continue;
            if(a>b) swap(a,b);
            nodes[b].parent=a;
            for(int x=0;x<10;++x) if(int c=find(nodes[b].edge[x])) {
                link(a,x,c);
                link(c,x^1,a);
            }
        }
    }
    int run(const Word &p,int cap) {
        auto rels=relators(p);
        nodes={{},{1,{}}};
        for(int a=1;a<int(nodes.size());++a) if(find(a)==a) {
            for(const Word &w:rels) {
                int b=find(a);
                for(int x:w) {
                    int c=step(b,x);
                    if(!c) {
                        c=int(nodes.size());
                        if(c>cap) return 0;
                        nodes.push_back({c,{}});
                        link(b,x,c);
                        link(c,x^1,b);
                        assert(pending.empty());
                    }
                    b=c;
                }
                merge(a,b);
                if (find(a)!=a) break;
            }
            bool done=true;
            for(int x=0;x<10;++x) done &= step(1,x)==1;
            if(done) return int(nodes.size())-1;
        }
        return 0;
    }
};
int main(){
    Table t;
    for(int k:{2,3}) {
        int maxn=0,cases=0,bad=0;
        int base=(k==2?20:10),total=1;
        for(int i=0;i<k;++i) total*=base;
        for(int id=0;id<total;++id) {
            Word w;
            int value=id;
            for(int j=0;j<k;++j) {
                int a=value%base;
                value/=base;
                w.insert(w.end(),1+a/10,a%10);
            }
            int n=t.run(w,150000);
            ++cases;
            if(!n) ++bad;
            maxn=max(maxn,n);
        }
        assert(!bad);
        cout<<k<<" cases "<<cases<<" failed "<<bad<<" max "<<maxn<<endl;
    }
}
