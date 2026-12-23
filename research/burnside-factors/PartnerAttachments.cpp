// research/burnside-factors/PartnerAttachments.cpp
// codex-2127, #651. Exact based powers in C5*C5 with one y-fixed point.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <limits>
#include <numeric>
#include <string>
#include <utility>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif
using namespace std;
struct Point {
    int up=-1, lo=-1;
    array<int,2> edge{{-1,-1}};
};
using Word=vector<pair<int,int>>;
struct Graph {
    deque<Point> g;
    uint64_t oldmerges=0, stageMerges=0, merges=0, loops=0, extensions=0;
    int cutoff=0, stageCutoff=0;
    bool saturate=true, measure=false;
    array<int64_t,2> fixedCount{{0,1}};
    int64_t lastDefect=0,lastRemoved=0,lastRedundant=0,lastMerge=0,lastTorsionDelta=0;
    explicit Graph(bool forceUnique=true):saturate(forceUnique){ int a=add(); g[a].edge[1]=a; }
    int add() {
        assert(g.size()<400000000);
        int i=int(g.size()); g.emplace_back(); g[i].lo=i; return i;
    }
    int rep(int i) {
        assert(i>=0 && i<int(g.size()));
        return g[i].up<0?i:(g[i].up=rep(g[i].up));
    }
    int move(int i,int c,int e,bool extend) {
        i=rep(i);
        if(g[i].edge[c]<0) {
            if(!extend)return -1;
            int k=i;
            ++extensions;
            for(int j=0;j<4;++j) {
                int a=add(); g[k].edge[c]=a; k=a;
            }
            g[k].edge[c]=i;
        }
        for(int j=0;j<e;++j)i=rep(g[i].edge[c]);
        return i;
    }
    int read(const Word& w,bool extend=true,int i=0) {
        for(auto [c,e]:w) {i=move(i,c,e,extend); if(i<0)return i;}
        return rep(i);
    }
    void fold(int i,int j) {
        vector<pair<int,int>> q{{i,j}};
        int64_t paired=0, redundant=0, joined=0;
        const int64_t before=fixedCount[0]+fixedCount[1];
        if(measure)assert(!saturate && rep(i)!=rep(j));
        auto isFixed=[&](int a,int c){return g[a].edge[c]>=0 && rep(g[a].edge[c])==a;};
        while(!q.empty()) {
            auto [a,b]=q.back(); q.pop_back(); a=rep(a); b=rep(b);
            if(a==b){if(measure)++redundant;continue;}
            if(measure){
                ++joined;
                for(int c=0;c<2;++c)fixedCount[c]-=int(isFixed(a,c))+int(isFixed(b,c));
            }
            ++merges;
            if(g[a].lo<cutoff && g[b].lo<cutoff)++oldmerges;
            if(g[a].lo<stageCutoff && g[b].lo<stageCutoff)++stageMerges;
            if(g[a].up>g[b].up)swap(a,b);
            g[a].up+=g[b].up; g[b].up=a;
            g[a].lo=min(g[a].lo,g[b].lo);
            for(int c=0;c<2;++c) {
                int u=g[a].edge[c], v=g[b].edge[c];
                if(u<0)g[a].edge[c]=v;
                else if(v>=0){q.emplace_back(u,v);if(measure)++paired;}
                if(measure)fixedCount[c]+=int(isFixed(a,c));
            }
            if(saturate && g[a].edge[1]>=0 && rep(g[a].edge[1])==a && a!=rep(0)) {
                ++loops; q.emplace_back(a,0);
            }
        }
        assert(move(0,0,1,true)!=rep(0)); // x moves the distinguished point.
        if(measure){
            assert(joined+redundant==1+paired);
            lastMerge=joined;lastRedundant=redundant;
            lastTorsionDelta=fixedCount[0]+fixedCount[1]-before;
            assert((paired+lastTorsionDelta)%5==0);
            lastRemoved=(paired+lastTorsionDelta)/5;
            lastDefect=redundant-lastRemoved;
            assert(lastRemoved>=0 && lastDefect>=0);
        }
    }
    // Compress only at the end of a whole radius. No arbitrary identifications.
    void compact(){
        vector<int> ids(g.size(),-1);
        deque<Point> h;
        int n=0;
        // Put the distinguished point at index zero.
        ids[rep(0)]=n++;
        h.emplace_back();
        for(int i=0;i<int(g.size());++i) if(g[i].up<0 && ids[i]<0) {
            ids[i]=n++; h.emplace_back();
        }
        for(int i=0;i<int(g.size());++i)if(ids[i]>=0){
            int k=ids[i];h[k].lo=k;
            for(int c=0;c<2;++c)if(g[i].edge[c]>=0) {
                h[k].edge[c]=ids[rep(g[i].edge[c])];
                assert(h[k].edge[c]>=0);
            }
        }
        g.swap(h);
    }
    // Check full permutations on defined ports, and unique y loop.
    int64_t audit(uint64_t expectedY=1){
        int base=rep(0);
        uint64_t missing[2]={}, fixed[2]={}, five[2]={}, live=0;
        for(int i=0;i<int(g.size());++i) if(g[i].up<0){
            ++live;
            for(int c=0;c<2;++c) {
                int k=g[i].edge[c];
                if(k<0){++missing[c];continue;}
                k=rep(k);
                if(k==i){++fixed[c]; if(c==1 && expectedY==1)assert(i==base);continue;}
                for(int s=2;s<=5;++s){
                    assert(g[k].edge[c]>=0);
                    k=rep(g[k].edge[c]); assert((k==i)==(s==5));
                }
                ++five[c];
            }
        }
        assert(fixed[0]==0 && fixed[1]==expectedY && five[0]%5==0 && five[1]%5==0);
        if(measure)assert(int64_t(fixed[0])==fixedCount[0] && int64_t(fixed[1])==fixedCount[1]);
        assert(move(0,0,1,false)>=0 && move(0,0,1,false)!=base);
        const int64_t rank=1+4*int64_t((five[0]+five[1])/5)-int64_t(live);
        cout<<" points="<<live<<" x5="<<five[0]/5<<" y5="<<five[1]/5
            <<" rank="<<rank
            <<" xfixed="<<fixed[0]<<" yfixed="<<fixed[1]<<" freeX="<<missing[0]<<" freeY="<<missing[1];
        return rank;
    }
};
void push(Word& z,pair<int,int> t){
    auto [c,e]=t;
    if(!z.empty() && z.back().first==c){ e=(e+z.back().second)%5; z.pop_back();}
    if(e)z.emplace_back(c,e);
}
Word fifth(const Word& w) {
    Word z; z.reserve(5*w.size());
    for(int k=0;k<5;++k)for(auto t:w)push(z,t);
    return z;
}
int inverseTail(const Word& w){
    int k=0;
    while(2*k+1<int(w.size()) && w[k].first==w[w.size()-1-k].first
        && w[k].second+w[w.size()-1-k].second==5)++k;
    return k;
}
int cyclicLength(Word w){
    while(w.size()>1 && w.front().first==w.back().first){
        int e=(w.front().second+w.back().second)%5;
        w.pop_back();
        if(e)w.front().second=e;else w.erase(w.begin());
    }
    return int(w.size());
}
Word inverse(const Word& w){
    Word v;for(auto i=w.rbegin();i!=w.rend();++i)v.emplace_back(i->first,5-i->second);return v;
}
string name(const Word& w){
    string s;for(auto [c,e]:w)s+=string(1,"xy"[c])+char('0'+e);
    return s;
}
struct Stage {
    uint64_t tested=0, accepted=0, unsafe=0, shortRead=0, maxOld=0, overlap=0, torsion=0;
    string first,last;
    void insert(Graph& g,const Word& w){
        ++tested;
        Word z=fifth(w);
        int p=g.read(z,false);
        if(p==g.rep(0))return;
        ++accepted;
        // Counts of syllables already readable from both ends.
        int a=0,b=0,j=g.rep(0);
        for(auto [c,e]:z){j=g.move(j,c,e,false); if(j<0)break;++a;}
        j=g.rep(0);
        for(auto i=z.rbegin();i!=z.rend();++i){j=g.move(j,i->first,5-i->second,false);if(j<0)break;++b;}
        bool crosses=a+b>=int(z.size());
        if(crosses)++overlap;
        // Exact middle criterion. If no overlap and endpoints coincide,
        // cyclic reduction of the unread middle determines new torsion.
        int l=g.read(Word(z.begin(),z.begin()+a),false);
        int r=g.read(inverse(Word(z.end()-b,z.end())),false);
        int core=0;
        if(!crosses && l==r) {
            core=cyclicLength(Word(z.begin()+a,z.end()-b));
            if(core==1)++torsion;
        }
        g.cutoff=int(g.g.size());uint64_t prev=g.oldmerges, priorLoops=g.loops;
        p=g.read(z);
        g.fold(p,0);
        uint64_t diff=g.oldmerges-prev;
        // Periodic inverse overlaps have length at most m/2-1.
        // Odd roots have two partial end syllables as well as an inverse tail.
        int m=cyclicLength(w);
        assert(m>=2 && m%2==0);
        int tail=int(w.size()%2)?inverseTail(w)+1:0;
        int d=max({0,tail-a,tail-b});
        if(int(z.size())-a-b>=2*d+m){
            ++shortRead;assert(!diff && g.loops==priorLoops);
        }
        // Without saturation, any old-old fold is precisely a readable overlap.
        if(g.loops==priorLoops)assert(bool(diff)==crosses);
        if(!crosses && core!=1)assert(!diff && g.loops==priorLoops);
        if(diff){
            ++unsafe;maxOld=max(diff,maxOld);
            if(first.empty()) first=name(w)+":"+to_string(a)+","+to_string(b)+":"+to_string(diff);
            last=name(w);
        }
    }
};
Word normalize(Word w){
    if(!w.empty() && w.front().first==1){
        auto t=w.front();w.erase(w.begin());push(w,t);
    }
    Word v=inverse(w);
    if(!v.empty() && v.front().first==1){
        auto t=v.front();v.erase(v.begin());push(v,t);
    }
    if(v<w)w=v;
    return w;
}
using Row=map<int,int64_t>;
void bump(Row& a,int j,int64_t k){
    if(k && !(a[j]+=k))a.erase(j);
}
Row chain(Graph& g,const Word& w) {
    Row r;
    int a=g.rep(0);
    for(auto [c,e]:fifth(w)){
        int b=g.move(a,c,e,false);assert(b>=0);
        if(c==0){bump(r,a,1);bump(r,b,-1);}
        a=b;
    }
    assert(a==g.rep(0));return r;
}
void quartets(Graph& g,int radius){
    map<int,Row> rows;
    int zero=0;
    for(int c=0;c<2;++c)for(int a=1;a<=4;++a)for(int b=1;b<=4;++b){
        auto word=[&](int j){
            Word w{{c,a},{c^1,b},{c,a},{c^1,b}};
            push(w,{c,a});push(w,{c^1,(j+1)*b%5});
            for(int i=0;i<2;++i){push(w,{c,a});push(w,{c^1,b});}
            assert(w.size()<=10);
            return w;
        };
        Row last=chain(g,word(4));
        for(int j=1;j<=3;++j){
            Row r=chain(g,word(j));
            for(auto [k,v]:last)bump(r,k,-v);
            if(r.empty())++zero;
            while(!r.empty()){
                int k=r.begin()->first;int64_t v=r.begin()->second;
                auto it=rows.find(k);
                if(it==rows.end()){
                    assert(v==1 || v==-1);
                    if(v==-1)for(auto& [i,u]:r)u=-u;
                    rows.emplace(k,move(r));break;
                }
                for(auto [i,u]:it->second)bump(r,i,-v*u);
            }
        }
    }
    cout<<"quartets radius="<<radius<<" zero="<<zero<<" rank="<<rows.size()<<endl;
}
// Rank of the exact cycle map from the complete previous-radius core.
int oldOrbit(Graph& g,const vector<uint8_t>& mask,int i,int c){
    int a=i,k=i;
    for(int j=0;j<5;++j){
        assert(k>=0 && k<int(mask.size()) && (mask[k]&(1<<c)));
        a=min(a,k);k=g.g[k].edge[c]; // old nonmissing edges are never overwritten
    }
    assert(k==i);return a;
}
// A point (i,t) in the index-five cover carries total y-exponent t.
// For a y orbit with representative min, its lifted orbit index is t+phase,
// where phase is the number of forward steps from i to min.
int oldPhase(Graph& g,int i,int c,int mn){
    if(c==0)return 0;
    for(int k=0;k<5;++k){
        if(i==mn)return k;
        i=g.g[i].edge[c];
        assert(i>=0);
    }
    assert(false);return -1;
}
void orbitCollapses(Graph& g,const vector<uint8_t>& mask,int radius){
    const int n=int(mask.size());
    uint64_t collapsed[2]={},baseY=0;
    for(int i=0;i<n;++i)for(int c=0;c<2;++c)if(mask[i]&(1<<c)){
        int j=g.g[i].edge[c]; // old arrows retained
        if(j==i)continue; // old fixed point
        if(g.rep(j)!=g.rep(i))continue;
        if(oldOrbit(g,mask,i,c)!=i)continue;
        ++collapsed[c];
        if(c==1 && g.rep(i)==g.rep(0))++baseY;
    }
    cout<<"old orbits radius="<<radius<<" collapsedX="<<collapsed[0]
        <<" collapsedY="<<collapsed[1]<<" intoBase="<<baseY<<endl;
    assert(collapsed[0]==0 && collapsed[1]==0); // checked transitions 2..11
}
void kernel(Graph& g,const vector<uint8_t>& mask,bool lift){
    const int n=int(mask.size());
    // Each column is the boundary of a difference of two old incidence
    // edges with the same image. Signs +,-,-,+.
    vector<array<int,4>> cols;
    vector<array<uint8_t,4>> phases;
    const int fixed=n+1; // base y orbit in old graph. Drop in the cover.
    uint64_t sameOrbit=0,baseRows=0;
    unordered_map<int,int> first;
    for(int i=0;i<n;++i){
        int p=g.g[g.rep(i)].lo;
        if(p==i)continue;
        assert(p>=0 && p<i);
        for(int c=0;c<2;++c)if(mask[i]&(1<<c)){
            int j=p;
            if(!(mask[p]&(1<<c))){
                auto [it,added]=first.emplace(2*p+c,i);
                if(added)continue;
                j=it->second;
            }
            int u=n+2*oldOrbit(g,mask,i,c)+c;
            int v=n+2*oldOrbit(g,mask,j,c)+c;
            if(lift){
                int a=oldPhase(g,i,c,(u-n-c)/2),b=oldPhase(g,j,c,(v-n-c)/2);
                if(u==v && a!=b)++sameOrbit;
                if(u==fixed || v==fixed)++baseRows;
                if(u==v && a==b)u=v=-1;
                if(u==fixed)u=-1;
                if(v==fixed)v=-1;
                cols.push_back({i,j,u,v});
                phases.push_back({0,0,uint8_t(a),uint8_t(b)});
            }else cols.push_back({i,j,u==v?-1:u,u==v?-1:v});
        }
    }
    first.clear();first.rehash(0);
    if(lift){
        cout<<"cover columns with same orbit, different phase="<<sameOrbit
            <<" active old base rows="<<baseRows<<endl;
        assert(sameOrbit==0 && baseRows==0);
    }
    // Compress row labels and construct row adjacency.
    vector<pair<int,int>> incidence;
    assert(cols.size()<100000000);
    for(int k=0;k<int(cols.size());++k)for(int j=0;j<4;++j)
        if(cols[k][j]>=0)incidence.emplace_back(cols[k][j],4*k+j);
    sort(incidence.begin(),incidence.end());
    vector<int> offsets,degree;
    for(int i=0;i<int(incidence.size());){
        int j=i;int row=int(offsets.size());offsets.push_back(i);
        while(j<int(incidence.size()) && incidence[j].first==incidence[i].first){
            int z=incidence[j++].second;cols[z/4][z%4]=row;
        }
        degree.push_back(j-i);i=j;
    }
    offsets.push_back(int(incidence.size()));
    vector<int> todo;
    for(int i=0;i<int(degree.size());++i)if(degree[i]==1)todo.push_back(i);
    vector<uint8_t> live(cols.size(),1);
    int peeled=0;
    for(unsigned it=0;it<todo.size();++it){
        int r=todo[it];if(degree[r]!=1)continue;
        int k=-1;
        for(int j=offsets[r];j<offsets[r+1];++j){
            int a=incidence[j].second/4;if(live[a]){assert(k==-1);k=a;}
        }
        assert(k>=0);live[k]=0;++peeled;
        for(int a:cols[k])if(a>=0 && --degree[a]==1)todo.push_back(a);
    }
    cout<<"cycle map: edge differences="<<cols.size()<<" peeled="<<peeled
        <<" core="<<cols.size()-peeled<<endl;
    // The remaining rank over F5. Every peeled pivot was a unit.
    map<int,Row> pivots;
    const int signs[]={1,4,4,1},inv[]={0,1,3,2,4};
    auto add5=[](Row& a,int j,int64_t v) {
        v=(a[j]+v)%5;if(v<0)v+=5;
        if(v)a[j]=v;else a.erase(j);
    };
    if(lift){
        // T=z-1; coefficients are +/- (1+T)^phase. All peeled rows
        // were unit pivots over R=F5[T]/T^5. A repeated row is counted
        // twice in the incidence list (conservative, never a false pivot).
        const int choose[5][5]={{1,0,0,0,0},{1,1,0,0,0},
            {1,2,1,0,0},{1,3,3,1,0},{1,4,6,4,1}};
        vector<int> deficits;
        for(int h=1;h<=5;++h){
            pivots.clear();
            for(int k=0;k<int(cols.size());++k)if(live[k]){
                for(int u=0;u<h;++u){
                    Row a;
                    for(int j=0;j<4;++j)if(cols[k][j]>=0){
                        int e=phases[k][j];
                        for(int v=0;v<=e && u+v<h;++v)
                            add5(a,cols[k][j]*h+u+v,signs[j]*choose[e][v]);
                    }
                    while(!a.empty()){
                        int r=a.begin()->first;int v=int(a.begin()->second);
                        auto it=pivots.find(r);
                        if(it==pivots.end()){
                            for(auto& [j,w]:a)w=w*inv[v]%5;
                            pivots.emplace(r,move(a));break;
                        }
                        for(auto [j,w]:it->second)add5(a,j,-v*w);
                    }
                }
            }
            int d=(int(cols.size())-peeled)*h-int(pivots.size());
            deficits.push_back(d);
            assert(d==152*h);
            cout<<"cover truncation="<<h<<" rank="<<pivots.size()
                <<" kernel="<<d<<endl;
        }
        assert(deficits[0]==152);
        array<int,6> atLeast{};
        int prev=0;
        for(int h=1;h<=5;++h){
            atLeast[h]=deficits[h-1]-prev;prev=deficits[h-1];
            assert(atLeast[h]>=0);
            if(h>1)assert(atLeast[h]<=atLeast[h-1]);
        }
        for(int h=1;h<=5;++h)
            cout<<"cover kernel block size="<<h<<" count="
                <<atLeast[h]-(h<5?atLeast[h+1]:0)<<endl;
        // Try exact integral elimination with monomial unit pivots.
        using Poly=array<int64_t,5>;
        using ZRow=map<int,Poly>;
        const Poly zero{};
        auto plus=[&](ZRow& a,int j,const Poly& v,int sign){
            auto& w=a[j];
            for(int i=0;i<5;++i){
                __int128 h=__int128(w[i])+__int128(sign)*v[i];
                assert(h>numeric_limits<int64_t>::min() && h<=numeric_limits<int64_t>::max());
                w[i]=int64_t(h);
            }
            if(w==zero)a.erase(j);
        };
        auto mul=[&](const Poly& a,const Poly& b){
            Poly c{};
            for(int i=0;i<5;++i)for(int j=0;j<5;++j){
                int k=(i+j)%5;__int128 h=__int128(c[k])+__int128(a[i])*b[j];
                assert(h>numeric_limits<int64_t>::min() && h<=numeric_limits<int64_t>::max());
                c[k]=int64_t(h);
            }
            return c;
        };
        map<int,ZRow> zpiv;
        vector<ZRow> blocked;
        for(int k=0;k<int(cols.size());++k)if(live[k]){
            ZRow a;
            for(int j=0;j<4;++j)if(cols[k][j]>=0){
                Poly v{};v[phases[k][j]]=signs[j]==1?1:-1;plus(a,cols[k][j],v,1);
            }
            while(!a.empty()){
                int r=a.begin()->first;Poly v=a.begin()->second;
                auto it=zpiv.find(r);
                if(it==zpiv.end()){
                    int e=-1;
                    for(int i=0;i<5;++i)if(v[i]){
                        if(e!=-1 || abs(v[i])!=1){e=-2;break;}
                        e=i;
                    }
                    if(e<0){blocked.push_back(move(a));break;}
                    Poly vInv{};vInv[(5-e)%5]=v[e];
                    for(auto& [j,w]:a)w=mul(vInv,w);
                    zpiv.emplace(r,move(a));break;
                }
                for(auto [j,w]:it->second)plus(a,j,mul(v,w),-1);
            }
        }
        cout<<"cover integral ordered monomial pivots="<<zpiv.size()
            <<" unresolved columns="<<blocked.size()<<endl;
        // Reduce unresolved columns at *all* previously pivoted rows, including
        // rows beyond their first non-monomial coefficient.
        for(auto& a:blocked){
            auto it=a.begin();
            while(it!=a.end()){
                int r=it->first;Poly v=it->second;
                auto p=zpiv.find(r);
                if(p==zpiv.end()){++it;continue;}
                for(auto [j,w]:p->second)plus(a,j,mul(v,w),-1);
                it=a.upper_bound(r);
            }
        }
        auto invMonomial=[](const Poly& v){
            Poly w{};int e=-1;
            for(int i=0;i<5;++i)if(v[i]){
                if(e!=-1 || abs(v[i])!=1)return Poly{};
                e=i;
            }
            if(e>=0)w[(5-e)%5]=v[e];
            return w;
        };
        int further=0;
        while(true){
            int col=-1,row=-1;Poly inv{};
            for(int k=0;k<int(blocked.size()) && col<0;++k)
                for(auto [r,v]:blocked[k]){
                    inv=invMonomial(v);
                    if(inv!=zero){col=k;row=r;break;}
                }
            if(col<0)break;
            ZRow p=move(blocked[col]);blocked[col].clear();
            for(auto& [j,w]:p)w=mul(inv,w);
            for(auto& a:blocked){
                auto it=a.find(row);
                if(it==a.end())continue;
                Poly v=it->second;
                for(auto [j,w]:p)plus(a,j,mul(v,w),-1);
            }
            ++further;
        }
        int remaining=0;
        for(const auto& a:blocked)if(!a.empty())++remaining;
        cout<<"cover integral further monomial pivots="<<further
            <<" total="<<zpiv.size()+further<<" remaining nonzero="<<remaining<<endl;
        assert(zpiv.size()==7952 && further==72 && remaining==0);
        assert(zpiv.size()+further==8024);
        return;
    }
    for(int k=0;k<int(cols.size());++k)if(live[k]){
        Row a;
        for(int j=0;j<4;++j)if(cols[k][j]>=0)add5(a,cols[k][j],signs[j]);
        while(!a.empty()){
            int r=a.begin()->first;int v=int(a.begin()->second);
            auto it=pivots.find(r);
            if(it==pivots.end()){
                for(auto& [j,u]:a)u=u*inv[v]%5;
                pivots.emplace(r,move(a));break;
            }
            for(auto [j,u]:it->second)add5(a,j,-v*u);
        }
    }
    cout<<"cycle map: core rank="<<pivots.size()
        <<" kernel mod5="<<cols.size()-peeled-pivots.size()<<endl;
    // Exact characteristic-zero rank by primitive integer columns:
    // eliminate without dividing until a common gcd is removed.
    // These are rational column operations, not an integral splitting proof.
    const size_t fieldRank=pivots.size();
    pivots.clear();
    auto primitive=[](Row& a){
        int64_t d=0;
        for(auto [j,u]:a){
            assert(u!=numeric_limits<int64_t>::min());d=gcd(d,abs(u));
        }
        if(d>1)for(auto& [j,u]:a)u/=d;
    };
    for(int k=0;k<int(cols.size());++k)if(live[k]){
        Row a;
        for(int j=0;j<4;++j)if(cols[k][j]>=0)bump(a,cols[k][j],signs[j]==1?1:-1);
        while(!a.empty()){
            int r=a.begin()->first;int64_t v=a.begin()->second;
            auto it=pivots.find(r);
            if(it==pivots.end()){
                pivots.emplace(r,move(a));break;
            }
            int64_t p=it->second.begin()->second;
            int64_t d=gcd(abs(p),abs(v)), l=p/d, h=v/d;
            auto checked=[](__int128 t){
                assert(t>numeric_limits<int64_t>::min() && t<=numeric_limits<int64_t>::max());
                return int64_t(t);
            };
            for(auto& [j,u]:a)u=checked(__int128(u)*l);
            for(auto [j,u]:it->second){
                int64_t t=checked(__int128(a[j])-__int128(h)*u);
                if(t)a[j]=t;else a.erase(j);
            }
            primitive(a);
        }
    }
    assert(pivots.size()>=fieldRank);
    cout<<"cycle map: rational rank="<<pivots.size()
        <<" integral kernel rank="<<cols.size()-peeled-pivots.size()<<endl;
}
void exceptional(Graph& g,int depth){
    const string source="XyxYXYxyXyxyXYxYXyxyXYxy";
    vector<Word> words;
    for(int swap=0;swap<2;++swap)for(int i=1;i<=4;++i)for(int j=1;j<=4;++j){
        Word w;
        for(char t:source){
            int c=(t=='y'||t=='Y');int e=(c?j:i);
            if(t=='X'||t=='Y')e=5-e;
            w.emplace_back(c^swap,e);
        }
        for(unsigned rot=0;rot<w.size();++rot){
            Word h;
            auto emit=[&](){
                Word v=h;
                for(auto t:w)push(v,t);
                for(auto t:inverse(h))push(v,t);
                words.push_back(normalize(v));
            };
            auto visit=[&](auto&& self,int lr,int c)->void{
                emit();if(!lr)return;
                for(int e=1;e<=4;++e){h.emplace_back(c,e);self(self,lr-1,c^1);h.pop_back();}
            };
            emit();
            for(int c=0;c<2;++c)for(int e=1;e<=4;++e){
                if(!depth)continue;
                h.emplace_back(c,e);visit(visit,depth-1,c^1);h.pop_back();
            }
            rotate(w.begin(),w.begin()+1,w.end());
        }
    }
    sort(words.begin(),words.end());words.erase(unique(words.begin(),words.end()),words.end());
    Stage st;g.stageCutoff=int(g.g.size());auto oldstage=g.stageMerges, oldloops=g.loops;
    for(const auto& w:words)st.insert(g,w);
    cout<<"exceptional tested="<<st.tested<<" added="<<st.accepted
        <<" shortRead="<<st.shortRead<<" unsafe="<<st.unsafe
        <<" overlap="<<st.overlap<<" torsion="<<st.torsion
        <<" maxOld="<<st.maxOld<<" crossLevel="<<g.stageMerges-oldstage
        <<" forcedY="<<g.loops-oldloops;
    g.audit();cout<<" first="<<st.first<<" last="<<st.last<<endl;
    for(const auto& w:words)assert(g.read(fifth(w),false)==g.rep(0));
}
// A fifth-power attachment can introduce a remote y fixed point if
// the earlier subgroup has an arbitrary balanced generator, rather than
// being generated by actual fifth powers. See PartnerCover.md.
void coverControl(){
    Graph g(false);g.move(0,0,1,true);
    auto y_i=[](int i){
        Word w;push(w,{0,i});push(w,{1,1});push(w,{0,(5-i)%5});return w;
    };
    Word w=y_i(2);
    for(auto s:y_i(3))push(w,s);
    Word z=fifth(w),u=z;
    for(auto s:inverse(y_i(1)))push(u,s);
    push(u,{1,1});
    g.fold(g.read(u),0);
    cout<<"balanced control before";g.audit();cout<<endl;
    int x=g.move(0,0,1,false);assert(x!=g.rep(0));
    assert(g.move(x,1,1,true)!=x);
    g.fold(g.read(z),0);
    x=g.move(0,0,1,false);assert(x!=g.rep(0));
    assert(g.move(x,1,1,false)==x);
    cout<<"balanced control after";g.audit(2);cout<<endl;
}
#include "PartnerDependencies.hpp"
#include "PartnerPrune.hpp"
#include "PartnerPeriod.hpp"
#include "PartnerOverlap.hpp"
#include "PartnerLayers.hpp"
int main(int argc,char** argv){
    if(argc>1 && string(argv[1])=="layers"){assert(argc==4);partnerlayers::run(stoi(argv[2]),stoi(argv[3]));return 0;}
    if(argc>1 && string(argv[1])=="overlap"){
        assert(argc==4);
        const string mode=argv[3];
        assert(mode=="length" || mode=="cyclic" || mode=="short-query");
        partneroverlap::run(stoi(argv[2]),mode!="length",mode=="short-query");
        return 0;
    }
    if(argc>1 && string(argv[1])=="period"){assert(argc==3);partnerperiod::run(stoi(argv[2]));return 0;}
    if(argc>1 && string(argv[1])=="prune"){assert(argc==4 || argc==5);partnerprune::run(argv[2],argv[3],argc==5?stoi(argv[4]):0);return 0;}
    if(argc>1 && string(argv[1])=="cover-control"){coverControl();return 0;}
    int n=argc>1?stoi(argv[1]):9;
    bool signedCost=argc>2 && string(argv[2])=="signed";
    bool cover=argc>2 && string(argv[2])=="cover";
    bool list=argc>2 && string(argv[2])=="accepted-list";
    bool dependencies=argc>2 && string(argv[2])=="dependencies";
    bool queries=argc>2 && string(argv[2])=="dependency-queries";
    vector<partnerdep::Code> roots;
    assert(n>=2 && n<=11);
    Graph g;g.move(0,0,1,true);
    Word w;
    for(int m=1;m<=n;++m){
        Stage st;
        vector<uint8_t> oldMask;
        if(!signedCost && !dependencies && !queries && !list && (m==11 || (cover && m>=2))){
            oldMask.resize(g.g.size());
            for(int i=0;i<int(g.g.size());++i){
                assert(g.g[i].up<0);
                for(int c=0;c<2;++c)if(g.g[i].edge[c]>=0)oldMask[i]|=1<<c;
            }
        }
        // It suffices to start with x: rotate an initial y syllable to the end
        // by conjugation by a power of y, then reduce.
        bool replay=false;
        auto visit=[&](auto&& self,int remaining)->void{
            if(remaining==0){
                if(!w.empty()){
                    if(replay)assert(g.read(fifth(w),false)==g.rep(0));
                    else {
                        uint64_t before=st.accepted;st.insert(g,w);
                        if((dependencies || list) && st.accepted!=before)roots.push_back(partnerdep::encode(w));
                    }
                }
                return;
            }
            int c=int(w.size())%2;
            for(int e=1;e<=4;++e){
                int cost=signedCost?min(e,5-e):1;
                if(cost>remaining)continue;
                w.emplace_back(c,e);self(self,remaining-cost);w.pop_back();
            }
        };
        g.stageCutoff=int(g.g.size());auto oldloops=g.loops, oldstage=g.stageMerges;
        visit(visit,m);
        replay=true;visit(visit,m);
        cout<<m<<" tested="<<st.tested<<" added="<<st.accepted
            <<" shortRead="<<st.shortRead<<" unsafe="<<st.unsafe
            <<" overlap="<<st.overlap<<" torsion="<<st.torsion
            <<" maxOld="<<st.maxOld<<" crossLevel="<<g.stageMerges-oldstage<<" forcedY="<<g.loops-oldloops;
        g.audit();
        if(dependencies || queries || list)assert(g.loops==oldloops);
        cout<<" first="<<st.first<<" last="<<st.last<<endl;
        if(!signedCost){
            const uint64_t added[]={0,0,8,24,120,456,2040,7944,32600,129424,523688,2087014};
            const uint64_t overlaps[]={0,0,0,0,0,0,0,344,34,1486,148,6829};
            if(m<=11)assert(st.accepted==added[m] && st.overlap==overlaps[m]);
        }
        if(!signedCost && m>=10)quartets(g,m);
        if(!oldMask.empty()){
            if(cover)orbitCollapses(g,oldMask,m);
            if(m==11)kernel(g,oldMask,cover);
        }
        assert(st.tested>0);
        if(m<n)g.compact();
    }
    if(list){assert(argc==4 && n==11 && roots.size()==2783318);partnerprune::save(roots,argv[3]);}
    if(dependencies){
        if(n==11)assert(roots.size()==2783318);
        partnerdep::run(g,roots);
    }
    if(queries){
        string label,raw;int good=0,bad=0;
        while(cin>>label>>raw){
            Word word;int ey=0;
            assert(raw.size()%2==0);
            for(size_t i=0;i<raw.size();i+=2){
                assert((raw[i]=='x'||raw[i]=='y') && raw[i+1]>='1' && raw[i+1]<='4');
                int c=raw[i]=='y',e=raw[i+1]-'0';
                if(c)ey=(ey+e)%5;
                push(word,{c,e});
            }
            assert(ey==0);
            if(g.read(word,false)==g.rep(0))++good;
            else {++bad;cout<<"missing "<<label<<" "<<raw<<endl;}
        }
        cout<<"membership good="<<good<<" bad="<<bad<<endl;
    }
    if(argc>2 && string(argv[2])=="extra"){
        int depth=argc>3?stoi(argv[3]):2;assert(depth>=0 && depth<=4);
        exceptional(g,depth);
    }
}
