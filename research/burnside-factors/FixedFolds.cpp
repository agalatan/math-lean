// research/burnside-factors/FixedFolds.cpp
// codex-2127, #719. Run the exact based syllable folds with simultaneous inversion.
#include "../burnside-infinity/positive/Checks/HWW.hpp"
#include <utility>

// Use the same orbit/slot fold as Persistence.cpp. The row operations
// are included for the interface of OrbitFold.hpp (unused by this audit).
struct Word { int start; string digits; };
template<class F> void walk(const Word& w,F visit) {
    for (int j=0;j<5;++j) for (int k=0;k<int(w.digits.size());++k)
        visit(w.start^(k&1),w.digits[k]-'0');
}
using Row=map<int,int>;
void add(Row& a,int i,int d) { if (!(a[i]+=d)) a.erase(i); }
void subtract(Row& a,const Row& b,int factor) {
    for (auto [i,x]:b) add(a,i,-x*factor);
}
#include "OrbitFold.hpp"
using namespace OrbitFold;

// root(5*c) is the base slot in colour c. Each centre's mirror entry
// stores the reflected image of its slot 0, reversing cyclic direction.
vector<int> mirror;
int reflect(int p) {
    assert(mirror[p/5]>=0);
    return rot(mirror[p/5],5-p%5);
}
int reflectGraph() {
    mirror.assign(graph.size(),-1);
    vector<int> todo;
    auto match=[&](int p,int q) {
        int& e=mirror[p/5];
        if (e<0) {
            e=rot(q,p%5);
            todo.push_back(p/5);
        }
        assert(reflect(p)==q);
    };
    match(root(0),root(0));
    int count=0,fixed=0,shared=0;
    while (!todo.empty()) {
        int i=todo.back(); todo.pop_back();
        ++count;
        for (int k=0;k<5;++k) {
            int p=5*i+k,q=reflect(p);
            bool linked=graph[i].next[k]>=0;
            assert(linked==(graph[q/5].next[q%5]>=0));
            if (linked) match(cross(p,false),cross(q,false));
            if (p==q) { ++fixed; shared+=linked; }
        }
    }
    assert(count==live && shared%2==0);
    return fixed-shared/2;
}

string digits(int code,int n) {
    string s(n,'1');
    for (int i=n-1;i>=0;--i) { s[i]+=code%4; code/=4; }
    return s;
}
void appendLevel(int n) {
    for (int c=0;c<=n%2;++c) for (int i=0;i<(1<<(2*n));++i) {
        string w=digits(i,n);
        if (n%2) {
            string v(w.rbegin(),w.rend());
            for (char& x:v) x='5'-(x-'0');
            if (v<w) continue;
        }
        fold({c,w});
    }
}

// Read mu(t) = t rev(t) t rev(t) t, also collecting all 34 coordinates
// of its image. The least available slot represents each marked point.
pair<int,V> midpoint(int start,const string& t) {
    int p=root(5*start),color=start;
    V g{};
    for (int j=0;j<5;++j) for (int k=0;k<int(t.size());++k) {
        int i=j%2 ? int(t.size())-1-k : k;
        int c=start^(i%2),e=t[i]-'0';
        if (c!=color) p=cross(p,false);
        p=rot(p,e);
        for (int z=0;z<e;++z) append(g,c+1);
        color=c;
    }
    assert(reflect(p)==p);
    if (graph[p/5].next[p%5]>=0) p=min(p,cross(p,false));
    return {p,g};
}

// Five representatives outside the short midpoints, discovered by
// reading paths from the base. Verify their whole orbits directly.
void verifyExtra(const map<int,V>& marks,int fixed) {
    set<int> found;
    for (string w:{"114121243434","1111214434341","1131211434342",
                   "112334323431","112234313433"}) {
        size_t before=found.size();
        for (int c:{0,1}) for (int i=1;i<=4;++i) for (int j=1;j<=4;++j) {
            int p=root(5*c);
            for (int k=0;k<int(w.size());++k) {
                if (k) p=cross(p,false);
                p=rot(p,(w[k]-'0')*(k%2?j:i)%5);
            }
            assert(reflect(p)==p);
            if (graph[p/5].next[p%5]>=0) p=min(p,cross(p,false));
            assert(!marks.count(p));
            found.insert(p);
        }
        assert(found.size()==before+16);
    }
    assert(int(found.size()+marks.size())==fixed);
}

// Four half words on the palindromes X=aba and Y=b^3 a^2 b^3.
// Simultaneous shears are not used. Independent units and exchange
// act on a,b. The four images in each marking must be equal in R.
void verifyQuartets() {
    set<V> images;
    for (int c:{0,1}) for (int i=1;i<=4;++i) for (int j=1;j<=4;++j) {
        set<V> row;
        for (auto [start,k,l]:vector<array<int,3>>{{0,1,4},{1,4,4},{1,2,3},{0,3,3}}) {
            V v{};
            for (int pass=0;pass<5;++pass)
                for (int h=0;h<2;++h) {
                    int t=h^(pass%2),letter=start^t;
                    for (int rep=0;rep<(t?l:k);++rep) {
                        int color=letter;
                        for (char d:string(letter?"323":"111")) {
                            int e=(d-'0')*(color?j:i)%5;
                            for (int z=0;z<e;++z) append(v,1+(color^c));
                            color^=1;
                        }
                    }
                }
            row.insert(v);
        }
        assert(row.size()==1);
        images.insert(*row.begin());
    }
    assert(images.size()==16);
}

int main(int argc,char** argv) {
    int limit=argc==1 ? 9 : atoi(argv[1]);
    if ((limit!=9 && limit!=11) || argc>2) return 2;
    readTable();
    verifyQuartets();
    if (limit==11) graph.reserve(230000000);
    assert(fresh()==0 && cross(0)==5);
    const int ranks[]={0,0,16,64,304,1216,5296,21184,86400,345424,1393296,5569312};
    const int counts[]={0,1,1,17,17,65,65,305,305,1249,1249,5313};
    map<string,int> prev;
    for (int n=1;n<=limit;++n) {
        appendLevel(n);
        audit();
        int fixed=reflectGraph();
        map<int,V> marks;
        map<int,string> rep;
        map<string,int> now;
        set<int> old;
        for (int h=1;2*h-1<=n;++h) for (int c:{0,1})
            for (int code=0;code<(1<<(2*h));++code) {
                string t=digits(code,h),name=to_string(c)+":"+t;
                auto [p,g]=midpoint(c,t);
                if (marks.count(p)) assert(marks.at(p)==g);
                marks[p]=g;
                rep.emplace(p,name);
                now.emplace(name,p);
                if (prev.count(name)) old.insert(p);
            }
        set<int> previous;
        for (const auto& a:prev) previous.insert(a.second);
        assert(old.size()==previous.size());
        prev.swap(now);
        map<V,vector<string>> fibers;
        for (const auto& a:marks) fibers[a.second].push_back(rep.at(a.first));
        cout<<"n="<<n<<" rank="<<freeRank()<<" fixed="<<fixed
            <<" marks="<<marks.size()<<" images="<<fibers.size()<<endl;
        assert(freeRank()==ranks[n] && fixed==counts[n]);
        if (n==11) verifyExtra(marks,fixed);
        else assert(fixed==int(marks.size()));
        assert(int(fibers.size())==(n==11?4865:n>=9?1185:fixed));
        if (n==9 || n==11) {
            for (auto& a:fibers) {
                auto& v=a.second;
                if (v.size()<2) continue;
                sort(v.begin(),v.end(),[](const string& x,const string& y) {
                    return x.size()!=y.size()?x.size()<y.size():x<y;
                });
                cout<<"pair"<<n;
                for (auto& s:v) cout<<' '<<s;
                cout<<'\n';
            }
        }
        vector<int>().swap(mirror);
    }
}
