// codex-2f29, #167.
// Adapted from research/burnside-5/code/range/Scan.cpp for the #165 lists.
// Every six columns contain a subset I such that H=<E,g_i^-1 g_j : i,j in I>
// either contains y or y^x (-2), or has finite index (positive output).
// This is an upper bound on cosets. A zero is inconclusive.
// Link v loops only. No generator is installed by default.
// Burnside-Range/Scan.cpp
// Adapted for centralizing words, scanning cosets of the generated subgroup
// C=<P,w_1,...,w_n>. The centralizer of P then has finite index if the scan closes.
// Coset propagation adapted from codex-8e3d (#66), research/burnside-5/code/shift/twelve.cpp.
// Compile with c++ -O3 -std=c++17 -o six Six.cpp. Do not define NDEBUG.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <utility>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

using Word = vector<int>;
Word inverse(Word w) {
    reverse(w.begin(), w.end());
    for (int &a : w) a ^= 1;
    return w;
}
Word decode(const string &digits, int left=1, int right=1, int side=0) {
    Word w;
    for (char c : digits) {
        assert('1' <= c && c <= '4');
        int x = (c-'0') * (side ? right : left) % 5;
        w.insert(w.end(), min(x,5-x), 2*side + int(x > 2));
        side ^= 1;
    }
    return w;
}
struct Relators {
    vector<Word> rels, scans[4];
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
    void powers() {
        add({0}, true); add({2}, true);
        for (char a : string("12")) for (char b : string("1234"))
            add(decode(string{a,b}), true);
    }
};

struct Scan {
    // Each positive name denotes a right coset of the base subgroup. Index 0 is
    // reserved for a missing edge. Fresh names can denote old cosets.
    struct Node { int parent, e[4]; };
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
            for (int x=0;x<4;x++) {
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
    int run(const Relators &r,int limit,const vector<Word> &vs) {
        nodes.clear(); nodes.push_back({}); nodes.push_back({1,{}});
        pending.clear(); merges.clear();

        for(const auto &v:vs){
            int t=1;
            for(int x:v){
                if(!step(t,x)){
                    int n=nodes.size();
                    nodes.push_back({n,{}});
                    connect(find(t),x,n); propagate(r);
                }
                t=step(t,x);
            }
            merges.emplace_back(1,t);
            identify();
            propagate(r);
        }
        for (int i=1;i<int(nodes.size());i++) if (i==find(i)) {
            for (int x=0;x<4;x++) if (!step(i,x)) {
                int n=int(nodes.size());
                if(n>limit) {
                    auto fixes=[&](const Word &W){int q=1;for(auto u:W){q=step(q,u);if(!q)return false;}return q==1;};
                    if(fixes({0})||fixes({3,0,2}))return -2;
                    return 0;
                }
                nodes.push_back({n,{}});
                connect(find(i),x,n); propagate(r);
            }
        }
        int count=0;

        for(const auto &v:vs){
            int t=1;
            for(int x:v)t=step(t,x);
            assert(t==1);
        }
        for (int i=1;i<int(nodes.size());i++) if (i==find(i)) {
            count++;
            for(int x=0;x<4;x++) {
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
Word by(const Word &a, const Word &b) {
    auto w=inverse(b);
    w.insert(w.end(),a.begin(),a.end());
    w.insert(w.end(),b.begin(),b.end());
    return w;
}

Word product(initializer_list<Word> v){
    vector<pair<int,int>> out;
    for(Word w:v)for(int z:w){
        int l=z/2,r=z%2==0?1:4;
        if(!out.empty()&&out.back().first==l){r=(r+out.back().second)%5;out.pop_back();}
        if(r)out.emplace_back(l,r);
    }
    Word ret;
    for(auto [i,r]:out)ret.insert(ret.end(),min(r,5-r),2*i+(r>2));
    return ret;
}
Word power(Word a,int t){
    Word p;
    for(int i=0;i<t;i++)p=product({p,a});
    return p;
}
Word com(Word p,Word q){return product({inverse(p),inverse(q),p,q});}
void run(string name,Relators r,Word w,int limit=300000){
    r.add(w,true);
    Scan s;
    int n=s.run(r,limit,{w});
    cout<<name<<" "<<n<<" "<<s.nodes.size()-1<<endl;
}
Word fromstr(string w) {Word q;for(char c:w)q.push_back((int)string("yYxX").find(c));return q;}
int main(){
    int lim=100;
    for(int k: {2,3}){
        vector<string> names=k==2?
        vector<string>{"yxyyxxyxy","XYX","yxyyXXyXXyxy","","yxyyx","yxyy","XYXXYxYXX","XYXYXYYXX","yxyyxyxy","YXYX","yxyyXXyXXyxyX","yxyyxxyXX"}:
        vector<string>{"yxyyxxyxy","XYXYXYxy","yxyyx","XYXYXXyx","yxyyxxyXyx","yxyyxYX","XYXYXYYXyyxy","yxyyXYxx","XYXYXYYX","XYXYXXyyx","yxYx","yxyyxxyxyx","yxyyXyx","yxyyXYxYx"};
        Word a{0},x{2},b=by(a,x),E=com(a,b);
        Relators r;r.powers();


        vector<int> closed;
        for(int mask=0;mask<(1<<names.size());mask++){
            if(__builtin_popcount(mask)<3||__builtin_popcount(mask)>6)continue;
            bool skip=false;
            for(int q:closed)if((mask&q)==q){skip=true;break;}
            if(skip)continue;
            int first=__builtin_ctz(mask);
            vector<Word> vs{E};
            for(int i=first+1;i<(int)names.size();i++)if(mask&(1<<i))vs.push_back(product({inverse(fromstr(names[first])),fromstr(names[i])}));
            Scan s;
            int n=s.run(r,lim,vs);
            if(n)closed.push_back(mask); else assert(__builtin_popcount(mask) < 6);
            cout<<k<<" "<<mask<<" "<<n<<" "<<s.nodes.size()-1<<'\n';
        }
    }
}
