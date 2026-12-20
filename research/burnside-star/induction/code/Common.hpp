#pragma once
// codex-2f29. Folding and class-two incidence over F_5.
// Folding method adapted from research/burnside-5/code/mixed/Pointed.cpp.
// Words act on the right, with a,A,b,B read from left to right.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::string;
using Id = int32_t;
using Edge = std::array<Id, 2>;
using Table = std::vector<Edge>;
#define check(b) require_line((b),__LINE__)
void require_line(bool b,int line) {
    if (!b) throw std::runtime_error("check failed at "+std::to_string(line));
}
Word inv(Word s) {
    std::reverse(s.begin(), s.end());
    for (char& c : s) c ^= 32;
    return s;
}
Word power(Word s, int k) {
    if (k < 0) return power(inv(s), -k);
    Word out;
    while (k--) out += s;
    return out;
}

struct Mark {
    Word t, x, e;
    std::array<Word, 15> gen;
    Mark() {
        auto v = [](int i) {
            return power("Aba", -i) + power("b", -i) + "abA" +
                   power("b", i-1) + power("Aba", i+1);
        };
        t = v(0);
        e = v(4);
        for (int i = 0; i < 5; ++i)
            for (int k = 0; k < 3; ++k)
                gen[3*i+k] = power(t,i) + v(k+1) + power(t,-i);
        x = gen[3];
    }
};

// Make full 5-cycles and propagate every forced vertex identification.
struct Fold {
    struct Node { Id p = -1; Edge next{}; };
    std::vector<Node> nodes{2}; // 0 unused, 1 root
    std::vector<std::pair<Id,Id>> pending;
    Id find(Id i) {
        if (nodes[i].p < 0) return i;
        return nodes[i].p = find(nodes[i].p);
    }
    void merge(Id x, Id y) {
        pending.emplace_back(x,y);
        while (!pending.empty()) {
            auto [u,v] = pending.back();
            pending.pop_back();
            Id a = find(u), b = find(v);
            if (a == b) continue;
            if (nodes[a].p > nodes[b].p) std::swap(a,b);
            nodes[a].p += nodes[b].p;
            nodes[b].p = a;
            for (int t = 0; t < 2; ++t) {
                Id l = nodes[a].next[t], r = nodes[b].next[t];
                if (l && r) pending.emplace_back(l,r);
                else nodes[a].next[t] = l ? l : r;
            }
        }
    }
    Id path(const Word& w) {
        Id x = find(1);
        for (char c : w) {
            int t = (c == 'b' || c == 'B');
            if (!nodes[x].next[t]) {
                Id y = x;
                for (int i = 0; i < 4; ++i) {
                    check(nodes.size() < 1150000000);
                    Id z = static_cast<Id>(nodes.size());
                    nodes.emplace_back();
                    nodes[y].next[t] = z;
                    y = z;
                }
                nodes[y].next[t] = x;
            }
            for (int i = 0; i < (c < 'a' ? 4 : 1); ++i) x = find(nodes[x].next[t]);
        }
        return x;
    }
    void loop(const Word& w) { merge(1,path(w)); }
    std::pair<Table,Id> finish() {
        Id size = 0;
        for (size_t i = 1; i < nodes.size(); ++i)
            if (nodes[i].p < 0) nodes[i].p = -(++size);
        Table out(size+1);
        auto index = [&](Id i) { return -nodes[find(i)].p; };
        for (size_t i = 1; i < nodes.size(); ++i) if (nodes[i].p < 0) {
            Id j = index(i);
            for (int t = 0; t < 2; ++t) {
                Id k = nodes[i].next[t];
                out[j][t] = k ? index(k) : j;
            }
        }
        return {std::move(out), index(1)};
    }
};

#include <fstream>
#include <map>
#include <cstdlib>

using Vec = std::array<int,6>;
using Row = std::map<int,int>;
struct Line { Row r; Vec rhs; };
int mod(int x) { return (x % 5 + 5) % 5; }
void add(Vec& a, const Vec& b, int c) {
    for(int i=0;i<6;i++) a[i]=mod(a[i]+b[i]*c);
}
void plus(Row& r, int j, int c) {
    int x=mod(r[j]+c);
    if(x) r[j]=x;
    else r.erase(j);
}
Vec wedge(const Vec& a, const Vec& b) {
    Vec c{};
    int k=0;
    for(int i=0;i<4;i++) for(int j=i+1;j<4;j++)
        c[k++]=mod(a[i]*b[j]-a[j]*b[i]);
    return c;
}
struct Solve {
    std::map<int,Line> piv;
    Vec reduce(Row r, Vec rhs) {
        while(!r.empty()) {
            auto [k,c]=*r.rbegin();
            auto it=piv.find(k);
            if(it==piv.end()) {
                int a=1;
                while((c*a)%5!=1) a++;
                for(auto& d:r) d.second=mod(d.second*a);
                for(auto& v:rhs) v=mod(v*a);
                piv.emplace(k,Line{std::move(r),rhs});
                return {};
            }
            for(auto [j,y]:it->second.r) plus(r,j,-c*y);
            add(rhs,it->second.rhs,-c);
        }
        return rhs;
    }
    std::map<int,Vec> solution() const {
        std::map<int,Vec> sol;
        for(auto& [k,line]:piv) {
            Vec x=line.rhs;
            for(auto [j,y]:line.r) if(j!=k && sol.count(j)) add(x,sol.at(j),-y);
            sol[k]=x;
        }
        return sol;
    }
};
using Path=std::vector<int>;
struct Test {Path p; Vec first; Vec area;};
// All a arrows can be set to 1 by gauge on 5-cycles.
// A nonconstant b orbit has arrow labels z_i^{-1} z_{i.b}.
// Fixed points for either generator get their own variable.
Path walk(const Table& g,Id o,const Word& w) {
    Id i=o;
    Path p;
    for(char c:w) {
        int t=(c=='b'||c=='B'), sign=c<'a'?-1:1;
        Id j=i;
        for(int k=0;k<(sign==1?1:4);k++) j=g[j][t];
        if(i==j) p.push_back(sign*(3*i+t+1));
        else if(t) {
            p.push_back(-3*i);
            p.push_back(3*j);
        }
        i=j;
    }
    check(i==o);
    return p;
}
Row count(const Path& p) {
    Row r;
    for(int j:p) plus(r,std::abs(j),j>0?1:-1);
    return r;
}
Vec evaluate(const Path& p,const std::map<int,Vec>& first,Vec expected) {
    Vec cur{},area{};
    for(int j:p) {
        auto it=first.find(std::abs(j));
        if(it==first.end()) continue;
        int s=j>0?1:-1;
        add(area,wedge(cur,it->second),s);
        add(cur,it->second,s);
    }
    check(cur==expected);
    return area;
}
int rank(const std::vector<Vec>& rows) {
    Solve solver;
    for(auto& v:rows) {
        Row r;
        for(int i=0;i<6;i++) plus(r,i,v[i]);
        solver.reduce(r,{});
    }
    return int(solver.piv.size());
}
// Independent normal form in C5*C5.
Word normal(const Word& input) {
    Word out;
    for(char c:input) {
        check(c=='a'||c=='b'||c=='B'||c=='A');
        if(!out.empty() && out.back()==(c^32)) out.pop_back();
        else if(out.size()>=2 && out.back()==c && out[out.size()-2]==c) {
            out.back()=char(c^32);
            out[out.size()-2]=char(c^32);
        } else out+=c;
    }
    return out;
}
using Words=std::vector<Word>;

Words ball(int n) {
    Words roots;
    Word w;
    auto visit=[&](auto&& self)->void {
        if(w<inv(w)) roots.push_back(w);
        if(int(w.size())==n) return;
        for(char c:Word("abAB")) {
            if(!w.empty() && w.back()==(c^32)) continue;
            if(w.size()>=2 && w.back()==c && w[w.size()-2]==c) continue;
            w+=c;
            self(self);
            w.pop_back();
        }
    };
    visit(visit);
    return roots;
}
Mark m;
std::array<Word,5> v{m.t,m.gen[0],m.gen[1],m.gen[2],m.e};

#include <set>
struct Stats {
    int t=0,b=0,s=0,proj=0;
    bool neutral=true; bool repeated=false, duplicate=false;
    int special=0;
};
Stats stats(const Row& dep, const Table& g, const std::vector<Test>& eq,
            const std::map<int,Vec>& first, Vec val) {
    std::set<int> edges;
    Row incidence;
    Vec area{}; std::vector<Path> paths;
    for(auto [i,c]:dep){
        check(i>=4);
        const auto& t=eq.at(i);
        add(area,t.area,c);
        Path path;
        for(int j:t.p) {
            check(j%3==0);
            plus(incidence,std::abs(j),j>0?c:-c);
            if(!path.empty() && path.back()==-j) path.pop_back();
            else path.push_back(j);
        }
        size_t k=0;
        while(2*k<path.size() && path[k]==-path[path.size()-k-1]) ++k;
        paths.emplace_back(path.begin()+k,path.end()-k); for(size_t j=k;j<path.size()-k;j++) edges.insert(std::abs(path[j])/3);
    }
    check(incidence.empty() && area==val);
    Stats st;
    st.t=int(dep.size());
    if(paths.size()==1 && paths[0].size()%5==0) {
        auto& p=paths[0];
        st.repeated=std::equal(p.begin(),p.end()-p.size()/5,p.begin()+p.size()/5);
    }
    if(paths.size()==2 && paths[0].size()==paths[1].size()){
        auto q=paths[1];
        for(int k=0;k<2;k++){
           Path both=q;
           both.insert(both.end(),q.begin(),q.end());
           auto& p=paths[0];
           st.duplicate|=std::search(both.begin(),both.end(),p.begin(),p.end())!=both.end();
           std::reverse(q.begin(),q.end());
           for(int& i:q)i=-i;
        }
    }
    if(edges.empty()) {
        check(st.t==1);
        return st;
    }
    auto vertex=[&](int i,int t){
        int n=i;
        for(int j=0;j<4;j++) {
            i=g[i][t]; n=std::min(n,i);
        }
        return 2*n+t;
    };
    std::map<int,int> up;
    std::map<int,Vec> pot;
    auto find=[&](int i,Vec& x,int sign){
        if(!up.count(i)) up[i]=i;
        while(up.at(i)!=i){
            add(x,pot.at(i),sign);
            i=up.at(i);
        }
        return i;
    };
    std::vector<Vec> cycles;
    for(int e:edges){
        Vec y{};
        if(first.count(3*e)) y=first.at(3*e);
        int a=find(vertex(e,1),y,1);
        int b=find(vertex(e,0),y,-1);
        if(a==b) {
            cycles.push_back(y);
            if(mod(y[0]+y[1]+y[2]+y[3])) st.neutral=false;
        } else {
            up[b]=a;
            pot[b]=y;
        }
    }
    st.b=int(cycles.size());
    check(st.b==int(edges.size())-int(up.size())+1);
    st.s=rank(cycles);
    auto xy=cycles;
    for(auto& c:xy) c=Vec{c[0],mod(c[1]-c[3]),0,0,0,0};
    st.proj=rank(xy);
    check(st.s<=st.b-st.t+1);
    if(st.s>=2) for(int i=0;i<5;i++){
        Vec p{},q{};
        auto sp=[&](Vec& x,int j,int k){
            if(j%5==4) for(int d=0;d<4;d++) x[d]=mod(x[d]-k);
            else x[j%5]=mod(x[j%5]+k);
        };
        sp(p,i,1); sp(p,i+3,-1);
        sp(q,i+1,1); sp(q,i+2,-1);
        auto u=cycles;
        u.push_back(p); u.push_back(q);
        if(rank(u)==st.s) st.special++;
    }
    return st;
}
