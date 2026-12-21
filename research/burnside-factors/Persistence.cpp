// research/burnside-factors/Persistence.cpp
// codex-2127 · #389. #398 adds the eleven mode on the same input.
#include "../burnside-infinity/positive/Checks/HWW.hpp"
#include <deque>
#include <utility>

struct Word { int start; string digits; };
template<class F> void walk(const Word& w,F visit) {
    for (int j=0;j<5;++j) for (int k=0;k<int(w.digits.size());++k)
        visit(w.start^(k&1),w.digits[k]-'0');
}

vector<Word> readRoots(bool eleven) {
    vector<Word> words;
    words.reserve(eleven ? 5587600 : 1393296);
    Word w;
    while (cin>>w.start>>w.digits) {
        assert((w.start==0 || w.start==1) && w.digits.size()<=10);
        assert(w.digits.find_first_not_of("1234")==string::npos);
        words.push_back(w);
    }
    assert(cin.eof() && words.size()==1393296);
    if (!eleven) return words;
    // Keep the smaller of each inverse pair. An odd root has no fixed
    // point under inversion since the middle digit would equal 5-d.
    for (int start:{0,1}) for (int code=0;code<(1<<22);++code) {
        string v;
        int rev=0;
        for (int j=0;j<11;++j) {
            int d=1+((code>>(20-2*j))&3);
            v+=char('0'+d);
            rev|=(4-d)<<(2*j);
        }
        if (code<rev) words.push_back({start,v});
    }
    assert(words.size()==5587600);
    return words;
}

// Project rows to incidence coordinates. Each bucket holds the degree
// and xor of row indices. Two permanent dummy incidences disable a
// bucket with any nonunit entry, even after deleting the offending row.
struct Bucket { int degree=0, ids=0; };
constexpr unsigned width=1u<<27;
vector<Word> peel(const vector<Word>& words) {
    vector<Bucket> b(width);
    vector<int> offsets{0},columns,pending;
    columns.reserve(49*words.size());
    vector<int> tags;
    for (int row=0;row<int(words.size());++row) {
        const auto& w=words[row];
        tags.clear();
        Q state{};
        walk(w,[&](int c,int d) {
            if (!c) tags.push_back(2*int(signature(state)%width));
            while (d--) state=step(state,c+1);
            if (!c) tags.push_back(2*int(signature(state)%width)+1);
        });
        assert(state.d==Q{}.d);
        sort(tags.begin(),tags.end());
        for (int i=0;i<int(tags.size());) {
            int p=tags[i]/2,m=0;
            while (i<int(tags.size()) && tags[i]/2==p) m+=tags[i++]%2 ? -1 : 1;
            if (!m) continue;
            b[p].degree+=abs(m)==1 ? 1 : 3;
            b[p].ids^=row;
            columns.push_back(p);
        }
        offsets.push_back(columns.size());
    }
    for (const auto& a:b) if (a.degree==1) pending.push_back(a.ids);
    vector<bool> used(words.size());
    for (size_t j=0;j<pending.size();++j) {
        int row=pending[j];
        if (used[row]) continue;
        used[row]=true;
        for (int i=offsets[row];i<offsets[row+1];++i) {
            auto& a=b[columns[i]];
            assert(a.degree>0);
            a.ids^=row;
            if (--a.degree==1) pending.push_back(a.ids);
        }
    }
    vector<Word> core;
    for (size_t i=0;i<words.size();++i) if (!used[i]) core.push_back(words[i]);
    cout<<"Unit singletons "<<words.size()-core.size()<<", core "<<core.size()<<endl;
    return core;
}

using Row=map<int,int>;
void add(Row& a,int i,int d) {
    assert(abs(d)<=1000000 && abs(a[i])<=1000000);
    if (!(a[i]+=d)) a.erase(i);
}
void subtract(Row& a,const Row& b,int factor) {
    for (auto [i,x]:b) {
        assert(abs(x)<=1000 && abs(factor)<=1000);
        add(a,i,-x*factor);
    }
}

// Use all coordinates at ten. The first 18 already suffice at eleven.
// Keep each dependency in the original ordered list. Only unit pivots
// are admitted, and the final cancellations are checked independently.
vector<Row> eliminate(const vector<Word>& core,bool eleven) {
    map<V,int> labels;
    map<int,pair<Row,Row>> pivots;
    vector<Row> deps;
    for (int i=0;i<int(core.size());++i) {
        V state{};
        Q q{};
        Row r,s{{i,1}};
        auto edge=[&](int sign) {
            if (eleven) copy(q.d.begin(),q.d.end(),state.begin());
            int id=labels.emplace(state,int(labels.size())).first->second;
            add(r,id,sign);
        };
        walk(core[i],[&](int c,int d) {
            if (!c) edge(1);
            while (d--) {
                if (eleven) q=step(q,c+1);
                else append(state,c+1);
            }
            if (!c) edge(-1);
        });
        assert(eleven ? q.d==Q{}.d : state==V{});
        while (!r.empty() && pivots.count(r.rbegin()->first)) {
            auto [p,x]=*r.rbegin();
            const auto& [a,b]=pivots.at(p);
            int factor=x*a.rbegin()->second;
            subtract(r,a,factor);
            subtract(s,b,factor);
        }
        if (r.empty()) {
            assert(s.rbegin()->first==i && s.rbegin()->second==1);
            assert(core[i].digits.size()>=10);
            deps.push_back(s);
        } else {
            auto [p,x]=*r.rbegin();
            assert(abs(x)==1);
            pivots.emplace(p,make_pair(r,s));
        }
    }
    cout<<"Further unit pivots "<<pivots.size()<<", dependencies "<<deps.size()<<endl;
    assert(deps.size()==(eleven ? 27592u : 784u));
    return deps;
}

// Ordinary-group equalities on subwords. Slots 0,1 append a,b and
// slots 2,3 prepend a,b. Every defined action comes with its full cycle.
struct Vertex { int up=-1, step[4]={-1,-1,-1,-1}; };
deque<Vertex> graph(1);
int root(int u) {
    if (graph[u].up<0) return u;
    return graph[u].up=root(graph[u].up);
}
int act(int u,int c,int k) {
    u=root(u);
    if (graph[u].step[c]<0) {
        int i=u;
        for (int j=0;j<4;++j) {
            int v=graph.size();
            graph.emplace_back();
            graph[i].step[c]=v;
            i=v;
        }
        graph[i].step[c]=u;
    }
    while (k--) u=root(graph[u].step[c]);
    return u;
}
void join(int u,int v) {
    vector<pair<int,int>> pending{{u,v}};
    while (!pending.empty()) {
        auto [a,b]=pending.back();
        pending.pop_back();
        a=root(a);
        b=root(b);
        if (a==b) continue;
        if (graph[a].up>graph[b].up) swap(a,b);
        graph[a].up+=graph[b].up;
        graph[b].up=a;
        for (int c=0;c<4;++c) {
            int z=graph[b].step[c];
            if (z<0) continue;
            if (graph[a].step[c]<0) graph[a].step[c]=z;
            else pending.emplace_back(graph[a].step[c],z);
        }
    }
}
vector<int> intervals(const Word& w) {
    vector<pair<int,int>> s;
    walk(w,[&](int c,int d) {s.emplace_back(c,d);});
    int n=s.size(),id[56][56]={};
    for (int j=1;j<=n;++j) for (int l=0;l+j<=n;++l) {
        int r=l+j;
        auto [c,d]=s[r-1];
        auto [e,f]=s[l];
        id[l][r]=act(id[l][r-1],c,d);
        join(id[l][r],act(id[l+1][r],e+2,f));
    }
    join(0,id[0][n]);
    vector<int> edges;
    for (int j=0;j<n;++j) if (!s[j].first) {
        edges.push_back(id[0][j]);
        edges.push_back(id[0][j+1]);
    }
    return edges;
}

// Exact normal forms in D. Letters 1..4 and 6..9 encode the two colors.
using Form=vector<int>;
Form mul(Form p,const Form& q) {
    for (int u:q) {
        if (!p.empty() && p.back()/5==u/5) {
            u=5*(u/5)+(p.back()+u)%5;
            p.pop_back();
        }
        if (u%5) p.push_back(u);
    }
    return p;
}
Form inv(Form p) {
    reverse(p.begin(),p.end());
    for (int& u:p) u+=5-2*(u%5);
    return p;
}
Form power(const Form& p,int n) {
    Form r;
    while (n--) r=mul(r,p);
    return r;
}
Form form(const Word& w) {
    Form p;
    for (int j=0;j<int(w.digits.size());++j)
        p.push_back(5*(w.start^(j&1))+w.digits[j]-'0');
    return p;
}
bool conjugatePower(Form w) {
    // Conjugate the last syllable to the front until cyclically reduced.
    while (w.size()>1 && w.front()/5==w.back()/5) {
        int d=w.back();
        w.pop_back();
        w=mul({d},w);
    }
    return w.size()%5==0 && power(Form(w.begin(),w.begin()+w.size()/5),5)==w;
}
bool rectangle(const vector<Word>& core,const Row& r,bool eleven) {
    if (r.size()!=4) return false;
    vector<Form> terms;
    for (auto [i,c]:r) {
        if (abs(c)!=1) return false;
        Form w=form(core[i]);
        terms.push_back(c==1?w:inv(w));
    }
    // Seek vy, xv, v^-1, (xvy)^-1. Retain the original stronger
    // check (fixed ordering and literal short powers) in the ten run.
    array<int,4> order={0,1,2,3};
    do {
        const auto &p=terms[order[0]], &q=terms[order[1]];
        const auto &c=terms[order[2]], &d=terms[order[3]];
        Form x=mul(q,c), y=mul(c,p);
        if (!mul(mul(x,p),d).empty()) continue;
        if (!eleven) {
            for (const Form& z:{x,y})
                if (z.size()!=10 || power({z[0],z[1]},5)!=z) return false;
            return true;
        }
        if (conjugatePower(x) && conjugatePower(y)) return true;
    } while (eleven && next_permutation(order.begin(),order.end()));
    return false;
}

// Independently exhibit 96 differences killed already at radius 11.
void early(const vector<Word>& core) {
    set<Form> have,selected;
    for (const auto& w:core) have.insert(form(w));
    for (int a=1;a<=4;++a) for (int b=6;b<=9;++b) for (int flip:{0,1}) {
        Form t=flip ? Form{b,a} : Form{a,b};
        Form u=mul(power(t,2),{t[0]});
        Form s=mul(mul(u,{t[1]}),inv(u));
        assert(power(s,5).empty());
        for (int j=1;j<=4;++j) {
            Form sj=power(s,j);
            Form h=mul(mul(sj,t),inv(sj));
            assert(mul(mul(inv(power(t,5)),h),power(t,5)).size()<=11);
            Form w=mul(sj,power(t,5));
            if (flip) w=inv(w);
            assert(have.count(w) && selected.insert(w).second);
        }
    }
    assert(selected.size()==128);
    cout<<"Disjoint quartets at radius 11: "<<selected.size()/4<<endl;
}

#include "OrbitFold.hpp"

int main(int argc,char** argv) {
    bool eleven=argc==2 && string(argv[1])=="eleven";
    if (argc!=1 && !eleven) return 2;
    readTable();
    setup();
    auto words=readRoots(eleven);
    auto core=peel(words);
    assert(core.size()==(eleven ? 64032u : 2960u));
    auto deps=eliminate(core,eleven);
    if (eleven) OrbitFold::transition(words,core,deps);
    vector<vector<int>> edges;
    for (const auto& w:core) edges.push_back(intervals(w));
    int direct=0,other=0;
    for (const Row& r:deps) {
        Row sum;
        for (auto [i,c]:r) {
            const auto& e=edges[i];
            for (size_t j=0;j<e.size();++j) add(sum,root(e[j]),j%2 ? -c : c);
        }
        if (sum.empty()) ++direct;
        else {
            assert(rectangle(core,r,eleven));
            ++other;
        }
    }
    cout<<"Integral cancellations "<<direct<<", mixed differences "<<other<<endl;
    if (eleven) {
        assert(direct==21816 && other==5776);
    } else {
        assert(direct==720 && other==64);
        early(core);
    }
    cout<<"Persistent integral rank "<<words.size()-deps.size()<<endl;
}
