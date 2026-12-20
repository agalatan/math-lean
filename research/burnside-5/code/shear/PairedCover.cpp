// codex-8e3d, #141. Independent paired replay after #140, using
// right coset deductions adapted from FixedPair.cpp. See SHIFTCOVER.md.
// Input from pairedInputs.mjs, with even/odd codes for a letter/inverse.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <utility>
#include <cassert>
#include <iostream>
#include <vector>
#include <string>
using namespace std;

using Word = vector<int>;
Word inverse(Word w) {
    reverse(w.begin(), w.end());
    for (int &a : w) a ^= 1;
    return w;
}
// For each possible initial directed edge of a cyclic relator, group
// continuations by their first half. visit follows only known prefixes.
// Checking both directions handles prefixes starting at either endpoint.
// Missing a deduction can only delay closure.
struct Trie {
    struct T {vector<pair<int,int>> child;vector<Word> scans;};
    vector<T> t{1};
    void add(Word w){
        int v=0;
        for(int i=0;i<int(w.size()/2);i++){
          int pos=-1;
          for(auto [x,j]:t[v].child)if(x==w[i])pos=j;
          if(pos==-1){pos=t.size();t[v].child.emplace_back(w[i],pos);t.push_back(T{});}
          v=pos;
        }
        t[v].scans.emplace_back(w.begin()+int(w.size()/2),w.end());
    }
};
struct Relators {
    Trie trie[10];
    vector<Word> rels;
    void add(Word w) {
        int n = int(w.size());
        assert(n>=2);
        rels.push_back(w);
        for (auto v : {w,inverse(w)}) for (int i=0;i<n;i++) {
            trie[v[0]].add(Word(v.begin()+1,v.end()));
            rotate(v.begin(),v.begin()+1,v.end());
        }
    }
};
struct Scan {
    static constexpr int letters=10;
    // Each positive name denotes a right coset of the base subgroup. Index 0 is
    // reserved for a missing edge. Fresh names can denote old cosets.
    struct Node { int parent, e[10]; };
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
    void visit(const Trie &t,int pos,int a,int b) {
         auto &u=t.t[pos];
         for(auto [x,id]:u.child) {
           int nxt=step(b,x);
           if(nxt)visit(t,id,a,nxt);
         }
         for(auto &w:u.scans){scan(find(a),find(b),w); if(!merges.empty())identify();}
    }
    void propagate(const Relators &r) {
        while (!pending.empty()) {
            Edge e=pending.back(); pending.pop_back();
            if(find(e.a)!=e.a || find(e.b)!=e.b)continue;
            visit(r.trie[e.x],0,e.a,e.b);
            visit(r.trie[e.x^1],0,e.b,e.a);
        }
    }
    int run(const Relators &r,int limit,const vector<Word>& sub) {
        nodes.clear(); nodes.reserve(limit+1); nodes.push_back({}); nodes.push_back({1,{}});
        pending.clear(); merges.clear();
        // Each subgroup path has equal endpoints in the actual action.
        for(const auto &w:sub) {
            int a=1;
            for(int x:w){
                if (!step(a,x)){
                  int n=nodes.size();
                  nodes.push_back({n,{}});
                  connect(a,x,n);
                }
                a=step(a,x);
            }
            if(a!=1) {merges.emplace_back(a,1);identify();}
            propagate(r);
        }
        for (int i=1;i<int(nodes.size());i++) if (i==find(i)) {
            for (int ii=0;ii<letters;ii++) {
                int x=(ii%5)*2+(ii/5);
                if(step(i,x))continue;
                int n=int(nodes.size());
                if (n>limit) return -1;
                nodes.push_back({n,{}});
                connect(find(i),x,n); propagate(r);
            }
        }
        int count=0;
        for (auto w:sub) {
            int v=1;for(int x:w)v=step(v,x);
            assert(v==1);
        }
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

Word read_word(){
    const string alphabet="aAbBcCdDeE";
    string t;
    cin>>t;
    assert(cin && !t.empty());
    Word w;
    for(char c:t){
        auto x=alphabet.find(c);
        assert(x!=string::npos);
        w.push_back(int(x));
    }
    return w;
}

int main(int argc,char** argv){
    // codex-8e3d, #158. Short row relators, one at a time.
    if(argc==2 && string(argv[1])=="--cyclic"){
        int n;
        cin>>n;
        assert(cin && n==263);
        vector<Word> shared;
        for(int i=0;i<n;++i)shared.push_back(read_word());
        cin>>n;
        assert(cin && n==1347);
        int small=0,medium=0,large=0,maximum=0;
        for(int i=0;i<n;++i){
            string name;
            cin>>name;
            Relators r;
            for(const auto& w:shared)r.add(w);
            for(int j=0;j<5;++j)r.add(read_word());
            Scan s;
            int live=s.run(r,40000,{Word{0}});
            maximum=max(maximum,int(s.nodes.size())-1);
            if(live==1)++small;
            else if(live==125)++medium;
            else if(live==3125)++large;
            else {cerr<<name<<" "<<live<<endl;return 1;}
        }
        string extra;
        assert(!(cin>>extra));
        cout<<small<<" "<<medium<<" "<<large<<", max names "<<maximum<<endl;
        assert(small==1262 && medium==70 && large==15 && maximum==38744);
        return 0;
    }
    // codex-8e3d, #156. Simple commutator test via the equalizer.
    if((argc==2 || argc==3) && string(argv[1])=="--growth"){
        const bool full=argc==3;
        if(full)assert(string(argv[2])=="--full");
        int count;
        cin>>count;
        assert(cin && count==277);
        Relators r;
        for(int i=0;i<count;++i)r.add(read_word());
        string extra;
        assert(!(cin>>extra));
        vector<pair<int,int>> tests={{0,0},{0,-1}};
        if(full)for(int z:{1,2,-2}){
            tests.emplace_back(-z,0);
            tests.emplace_back(0,z);
        }
        for(auto [i,j]:tests) {
            Scan s;
            Word w{6};
            for(int n=0;n<abs(i);++n)w.push_back(i<0?5:4);
            for(int n=0;n<abs(j);++n)w.push_back(j<0?3:2);
            w.push_back(1);
            const bool closed=i==0 && (j==0 || j==-1);
            const int live=s.run(r,closed?25000:23000000,{Word{2},Word{4},w});
            cout<<i<<" "<<j<<" names "<<s.nodes.size()-1<<", survivors "<<live<<endl;
            assert(live==(closed?125:-1));
            assert(s.nodes.size()-1==(closed?(j==0?5356u:22247u):23000000u));
        }
        return 0;
    }
    // codex-8e3d, #153. Independent row of m under m^(-2)n.
    if(argc==2 && string(argv[1])=="--quarter"){
        for(int j:{2,-2}){
            int n;
            cin>>n;
            assert(cin && n==5);
            vector<Word> sub;
            for(int i=0;i<n;++i)sub.push_back(read_word());
            Relators r;
            cin>>n;
            assert(cin && n==288);
            for(int i=0;i<n;++i)r.add(read_word());
            Scan s;
            int live=s.run(r,18000000,sub);
            cout<<j<<" names "<<s.nodes.size()-1<<", survivors "<<live<<endl;
            assert(s.nodes.size()-1==(j==2?7741474:16898772));
            assert(live==(j==2?125:25));
        }
        string extra;
        assert(!(cin>>extra));
        return 0;
    }
    // codex-8e3d, #150. Cases from shearRows.mjs.
    if(argc==2 && string(argv[1])=="--shear"){
        struct Case {string id;int size,limit,rels,names,live;};
        vector<Case> tests={
            {"triangle",1,100,6,13,12},{"pair",3,100,52,28,25},
            {"D0",2,60000,302,56747,5},{"D-1",2,60000,302,19054,5},
            {"D-2",2,3500000,302,3500000,-1},{"D1",2,3500000,302,3500000,-1},
            {"D2",2,3500000,302,3500000,-1}};
        string name;
        size_t k=0;
        while(cin>>name){
            assert(k<tests.size());
            const auto& t=tests[k++];
            int n,limit;
            cin>>limit>>n;
            assert(cin && name==t.id && n==t.size && limit==t.limit);
            vector<Word> sub;
            for(int i=0;i<n;i++)sub.push_back(read_word());
            Relators r;
            cin>>n;
            assert(cin && n==t.rels);
            for(int i=0;i<n;i++)r.add(read_word());
            Scan s;
            int live=s.run(r,limit,sub);
            cout<<name<<" names "<<s.nodes.size()-1<<", result "<<live<<endl;
            assert(int(s.nodes.size())-1==t.names && live==t.live);
        }
        assert(k==4 || k==tests.size());
        return 0;
    }
    // codex-8e3d, #147. Read the tenRows.mjs --relative case.
    if(argc==2 && string(argv[1])=="--relative"){
        string name,extra;
        int cap,expected,survivors,n;
        cin>>name>>cap>>expected>>survivors>>n;
        assert(cin && name=="relative" && cap==15 && expected==97121 && survivors==125 && n==282);
        Relators r;
        for(int i=0;i<n;i++)r.add(read_word());
        assert(read_word()==Word{0});
        assert(!(cin>>extra));
        Scan s;
        const int live=s.run(r,100000,{Word{0}});
        cout<<name<<" names "<<s.nodes.size()-1<<", survivors "<<live<<endl;
        assert(int(s.nodes.size())-1==expected && live==survivors);
        return 0;
    }
    assert(argc==1);
    for(int test=0;test<2;test++){
        string name;
        int n;
        cin>>name>>n;
        assert(cin && n==3-test && name==(test ? "swapped" : "inverse"));
        vector<Word> sub;
        for(int i=0;i<n;i++)sub.push_back(read_word());
        Relators r;
        cin>>n;
        assert(cin && n==287);
        for(int i=0;i<n;i++)r.add(read_word());
        Scan s;
        const int live=s.run(r,test ? 11000000 : 2000000,sub);
        cout<<name<<" names "<<s.nodes.size()-1<<", survivors "<<live<<endl;
        assert(live==(test ? 125 : 625));
    }
    string extra;
    assert(!(cin>>extra));
}
