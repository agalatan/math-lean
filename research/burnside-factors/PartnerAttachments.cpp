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
    Graph(){ int a=add(); g[a].edge[1]=a; }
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
        while(!q.empty()) {
            auto [a,b]=q.back(); q.pop_back(); a=rep(a); b=rep(b);
            if(a==b)continue;
            ++merges;
            if(g[a].lo<cutoff && g[b].lo<cutoff)++oldmerges;
            if(g[a].lo<stageCutoff && g[b].lo<stageCutoff)++stageMerges;
            if(g[a].up>g[b].up)swap(a,b);
            g[a].up+=g[b].up; g[b].up=a;
            g[a].lo=min(g[a].lo,g[b].lo);
            for(int c=0;c<2;++c) {
                int u=g[a].edge[c], v=g[b].edge[c];
                if(u<0)g[a].edge[c]=v;
                else if(v>=0)q.emplace_back(u,v);
            }
            if(g[a].edge[1]>=0 && rep(g[a].edge[1])==a && a!=rep(0)) {
                ++loops; q.emplace_back(a,0);
            }
        }
        assert(move(0,0,1,true)!=rep(0)); // x moves the distinguished point.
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
    void audit(){
        int base=rep(0);
        uint64_t missing[2]={}, fixed[2]={}, five[2]={}, live=0;
        for(int i=0;i<int(g.size());++i) if(g[i].up<0){
            ++live;
            for(int c=0;c<2;++c) {
                int k=g[i].edge[c];
                if(k<0){++missing[c];continue;}
                k=rep(k);
                if(k==i){++fixed[c]; if(c==1)assert(i==base);continue;}
                for(int s=2;s<=5;++s){
                    assert(g[k].edge[c]>=0);
                    k=rep(g[k].edge[c]); assert((k==i)==(s==5));
                }
                ++five[c];
            }
        }
        assert(fixed[0]==0 && fixed[1]==1 && five[0]%5==0 && five[1]%5==0);
        assert(move(0,0,1,false)>=0 && move(0,0,1,false)!=base);
        cout<<" points="<<live<<" x5="<<five[0]/5<<" y5="<<five[1]/5
            <<" rank="<<int64_t(1)+4*int64_t((five[0]+five[1])/5)-int64_t(live)
            <<" xfixed="<<fixed[0]<<" freeX="<<missing[0]<<" freeY="<<missing[1];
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
void kernel(Graph& g,const vector<uint8_t>& mask){
    const int n=int(mask.size());
    // Each column is the boundary of a difference of two old incidence
    // edges with the same image. Signs +,-,-,+.
    vector<array<int,4>> cols;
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
            cols.push_back({i,j,u==v?-1:u,u==v?-1:v});
        }
    }
    first.clear();first.rehash(0);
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
int main(int argc,char** argv){
    int n=argc>1?stoi(argv[1]):9;
    bool signedCost=argc>2 && string(argv[2])=="signed";
    assert(n>=2 && n<=11);
    Graph g;g.move(0,0,1,true);
    Word w;
    for(int m=1;m<=n;++m){
        Stage st;
        vector<uint8_t> oldMask;
        if(!signedCost && m==11){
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
                    else st.insert(g,w);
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
        cout<<" first="<<st.first<<" last="<<st.last<<endl;
        if(!signedCost){
            const uint64_t added[]={0,0,8,24,120,456,2040,7944,32600,129424,523688,2087014};
            const uint64_t overlaps[]={0,0,0,0,0,0,0,344,34,1486,148,6829};
            if(m<=11)assert(st.accepted==added[m] && st.overlap==overlaps[m]);
        }
        if(!signedCost && m>=10)quartets(g,m);
        if(!oldMask.empty())kernel(g,oldMask);
        assert(st.tested>0);
        if(m<n)g.compact();
    }
    if(argc>2 && string(argv[2])=="extra"){
        int depth=argc>3?stoi(argv[3]):2;assert(depth>=0 && depth<=4);
        exceptional(g,depth);
    }
}
