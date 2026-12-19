// codex-2f29, change-of-generators and HLT experiments. Based on twelve.cpp.
// codex-8e3d, #66. Simultaneous forced coset scans on w(c,d), w(d,c).
// Syllable digits 1,...,4 with c first. A failed scan gives no information.
// Adapted from the supplied Ten.mjs. Build c++ -O3 -std=c++17 -o twelve twelve.cpp.
#ifdef NDEBUG
#error Run with assertions enabled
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
    void powers(int extra) {
        add({0}, true); add({2}, true);
        for (char a : string("12")) for (char b : string("1234"))
            add(decode(string{a,b}), true);
        if (extra) for (auto v : {"1114","1141","1144"}) add(decode(v),true);
    }
};
struct Scan {
    // Each positive name denotes a right coset of <c>. Index 0 is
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
    int run(const Relators &r,int limit,int mode) {
        nodes.clear(); nodes.push_back({}); nodes.push_back({1,{}});
        pending.clear(); merges.clear();
        connect(1,0,1); propagate(r);
        for (int i=1;i<int(nodes.size());i++) if (i==find(i)) {
            // Optionally fill gaps of selected relators from the live name i.
            // Every new name has a known spelling. At the final step
            // both ends of a relator path have determined cosets.
            if(mode){
                int num=0;
                for (const auto& w:r.rels){
                    if (mode==1 && num>=4) break;
                    if (mode==2 && num>=6) break;
                    if (mode==3 && num>=2) break;
                    ++num;
                    if (i!=find(i))break;
                    int a=i,b=i,l=0,h=int(w.size())-1,q;
                    while(l<=h && (q=step(a,w[l]))) {a=q; ++l;}
                    while(l<=h && (q=step(b,w[h]^1))) {b=q;--h;}
                    if(mode>=5 && h-l>mode-5)continue;
                    while(l<h){
                        q=step(a,w[l]);
                        if(!q){
                            int n=int(nodes.size());
                            if(n>limit)return 0;
                            nodes.push_back({n,{}});
                            connect(find(a),w[l],n);propagate(r);
                            q=find(n);
                        }
                        a=q;++l;
                    }
                    if(l==h)connect(find(a),w[l],find(b));
                    else if(find(a)!=find(b))merges.emplace_back(a,b);
                    identify();propagate(r);
                }
            }
            for (int x=0;x<4;x++) if (!step(i,x)) {
                int n=int(nodes.size());
                if (n>limit) return 0;
                nodes.push_back({n,{}});
                connect(find(i),x,n); propagate(r);
            }
        }
        int count=0;
        assert(step(1,0)==1);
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

int main(){
    int limit,mode,extra,expected;
    Scan s;
    string w,mark;
    while(cin>>w>>mark>>mode>>extra>>limit>>expected){
        assert(w.size()%12==0 && w.size()>=12 && w.size()<=60);
        assert(expected>0 && expected<=limit);
        assert(0<=mode && mode<=8 && 0<=extra && extra<=1);
        Relators r;
        for(size_t k=0;k<w.size();k+=12)for(int start:{0,1}){
            Word word=decode(w.substr(k,12),1,1,start);
            for(char m:mark){
                Word x={0},y={2};
                if (m=='S')swap(x,y);
                else if(m=='D')x={0,0};
                else if(m=='I')x={1};
                else if(m=='A')x={0,2};
                else if(m=='B')x={0,3};
                else assert(m=='N');
                const Word sub[4]={x,inverse(x),y,inverse(y)};
                Word next;
                for(int a:word)for(int b:sub[a]){
                    if(!next.empty()&&next.back()==(b^1))next.pop_back();
                    else if(next.size()>=2&&next.back()==b&&next[next.size()-2]==b){
                        next.pop_back();next.pop_back();
                        next.push_back(b^1);next.push_back(b^1);
                    }else next.push_back(b);
                }
                while(next.size()>1&&next.front()==(next.back()^1)){
                    next.erase(next.begin());next.pop_back();
                }
                word=next;
            }
            assert(!word.empty());
            r.add(word);
        }
        r.powers(extra);
        int n=s.run(r,limit,mode);
        assert(n==expected);
        cout<<w<<'\n';
    }
}
