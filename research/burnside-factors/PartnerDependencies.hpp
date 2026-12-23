// research/burnside-factors/PartnerDependencies.hpp
// codex-2127, #663. Exact lifted generating-list dependencies; included
// after Graph, Word, fifth, name, and inverse in PartnerAttachments.cpp.
#pragma once
namespace partnerdep {
using Code=uint32_t;
using Poly=array<int64_t,5>;
using Sparse=map<int,Poly>;
const Poly zero{};
Code encode(const Word& w){
    Code r=1;
    int k=0;
    for(auto [c,e]:w){
        assert(c==k%2);++k;
        assert(e>=1 && e<=4 && r<(1u<<29));
        r=(r<<2)|Code(e-1);
    }
    return r;
}
Word decode(Code r){
    Word w;
    while(r>1){w.emplace_back(0,int(r&3)+1);r>>=2;}
    assert(r==1);reverse(w.begin(),w.end());
    for(int i=0;i<int(w.size());++i)w[i].first=i%2;
    return w;
}
Poly invMonomial(const Poly& a){
    Poly b{};int j=-1;
    for(int i=0;i<5;++i)if(a[i]){
        if(j!=-1 || abs(a[i])!=1)return Poly{};
        j=i;
    }
    if(j>=0)b[(5-j)%5]=a[j];
    return b;
}
int64_t checked(__int128 v){
    assert(v>numeric_limits<int64_t>::min() && v<=numeric_limits<int64_t>::max());
    return int64_t(v);
}
void plus(Sparse& a,int j,const Poly& v,int sign=1){
    auto& w=a[j];
    for(int i=0;i<5;++i)w[i]=checked(__int128(w[i])+__int128(sign)*v[i]);
    if(w==zero)a.erase(j);
}
Poly mul(const Poly& a,const Poly& b){
    Poly c{};
    for(int i=0;i<5;++i)for(int j=0;j<5;++j){
        int k=(i+j)%5;c[k]=checked(__int128(c[k])+__int128(a[i])*b[j]);
    }
    return c;
}
void scale(Sparse& a,const Poly& v){
    for(auto& [j,w]:a)w=mul(v,w);
}
void submul(Sparse& a,const Sparse& b,const Poly& v){
    for(auto [j,w]:b)plus(a,j,mul(v,w),-1);
}
// All points in this chain have an x edge. Because the loop has zero
// boundary at each point, these coordinates suffice, including on the lift.
using Chain=vector<pair<int,Poly>>;
uint32_t mix(uint32_t x){
    x^=x>>16;x*=0x7feb352dU;x^=x>>15;x*=0x846ca68bU;x^=x>>16;
    return x;
}
Chain cycle(Graph& g,Code r,uint32_t mask=0){
    vector<pair<int,int>> terms;
    int a=g.rep(0),phase=0;
    for(auto [c,e]:fifth(decode(r))){
        int b=g.move(a,c,e,false);assert(b>=0);
        if(c==0){
            int u=mask?int(mix(uint32_t(a))&mask):a;
            int v=mask?int(mix(uint32_t(b))&mask):b;
            terms.emplace_back(u,phase+1);terms.emplace_back(v,-phase-1);
        }else phase=(phase+e)%5;
        a=b;
    }
    assert(a==g.rep(0) && phase==0);
    sort(terms.begin(),terms.end());
    Chain result;
    for(int i=0;i<int(terms.size());){
        int j=i;Poly v{};
        while(j<int(terms.size()) && terms[j].first==terms[i].first){
            int k=terms[j++].second;v[abs(k)-1]+=(k>0?1:-1);
        }
        if(v!=zero)result.emplace_back(terms[i].first,v);
        i=j;
    }
    return result;
}
struct Column {Sparse a,rel;};
void elim(Column& a,const Column& p,const Poly& v){
    submul(a.a,p.a,v);submul(a.rel,p.rel,v);
}
void normalizeCol(Column& a,const Poly& v){
    scale(a.a,v);scale(a.rel,v);
}
void printRel(const Sparse& rel,const vector<Code>& roots){
    cout<<"dependency";
    for(auto [id,v]:rel){
        cout<<" "<<name(decode(roots[id]))<<":";
        for(int i=0;i<5;++i){if(i)cout<<",";cout<<v[i];}
    }
    cout<<endl;
}
void validateRel(Graph& g,const Sparse& rel,const vector<Code>& roots){
    Sparse a;
    for(auto [id,v]:rel)
        for(auto [j,w]:cycle(g,roots[id]))plus(a,j,mul(v,w));
    assert(a.empty() && !rel.empty());
}
void run(Graph& g,const vector<Code>& roots){
    const int d=int(roots.size());
    assert(d>0);
    // A bucket is the sum of the actual x-edge rows with that label.
    // Collisions can only lose potential singleton pivots, not make
    // any pivot invalid. The final core uses the full point IDs.
    uint32_t buckets=1;
    while(buckets<(1u<<26) && buckets<g.g.size())buckets*=2;
    const uint32_t mask=buckets-1;assert(mask);
    vector<uint32_t> degree(buckets,0),owners(buckets,0);
    for(int i=0;i<d;++i)for(auto [j,v]:cycle(g,roots[i],mask)){
        (void)v;++degree[j];owners[j]^=uint32_t(i);
    }
    cout<<"list incidence initialized roots="<<d<<" buckets="<<buckets<<endl;
    vector<uint8_t> live(d,1),pending(d,0);
    deque<int> q;
    auto queue=[&](int i){
        assert(i>=0 && i<d && live[i]);
        if(!pending[i]){pending[i]=1;q.push_back(i);}
    };
    for(int j=0;j<int(degree.size());++j)if(degree[j]==1)queue(int(owners[j]));
    int peeled=0;
    while(!q.empty()){
        int i=q.front();q.pop_front();pending[i]=0;
        if(!live[i])continue;
        auto w=cycle(g,roots[i],mask);
        bool unit=false;
        for(auto [j,v]:w)if(degree[j]==1 && invMonomial(v)!=zero){unit=true;break;}
        if(!unit)continue;
        live[i]=0;++peeled;
        for(auto [j,v]:w){
            (void)v;assert(degree[j]>0);
            owners[j]^=uint32_t(i);
            if(--degree[j]==1)queue(int(owners[j]));
        }
    }
    degree.clear();degree.shrink_to_fit();owners.clear();owners.shrink_to_fit();
    cout<<"list unit singleton pivots="<<peeled<<" remaining="<<d-peeled<<endl;
    map<int,Column> piv;
    vector<Column> deferred;
    vector<Sparse> rels;
    for(int i=0;i<d;++i)if(live[i]){
        Column c;
        for(auto [j,v]:cycle(g,roots[i]))c.a.emplace(j,v);
        c.rel[i]={1,0,0,0,0};
        while(!c.a.empty()){
            int r=c.a.begin()->first;Poly v=c.a.begin()->second;
            auto p=piv.find(r);
            if(p==piv.end()){
                Poly inv=invMonomial(v);
                if(inv==zero){deferred.push_back(move(c));c=Column{};break;}
                normalizeCol(c,inv);
                piv.emplace(r,move(c));c=Column{};break;
            }
            elim(c,p->second,v);
        }
        if(c.a.empty() && !c.rel.empty())rels.push_back(move(c.rel));
    }
    cout<<"list ordered pivots="<<piv.size()<<" deferred="<<deferred.size()
        <<" zero cols="<<rels.size()<<endl;
    for(auto& c:deferred){
        auto it=c.a.begin();
        while(it!=c.a.end()){
            int r=it->first;Poly v=it->second;
            auto p=piv.find(r);
            if(p==piv.end()){++it;continue;}
            elim(c,p->second,v);it=c.a.upper_bound(r);
        }
    }
    int further=0;
    while(true){
        int col=-1,row=-1;Poly inv{};
        for(int k=0;k<int(deferred.size()) && col<0;++k)
            for(auto [r,v]:deferred[k].a){
                inv=invMonomial(v);
                if(inv!=zero){col=k;row=r;break;}
            }
        if(col<0)break;
        Column p=move(deferred[col]);deferred[col]=Column{};
        normalizeCol(p,inv);
        for(auto& c:deferred){
            auto it=c.a.find(row);
            if(it!=c.a.end()){Poly v=it->second;elim(c,p,v);}
        }
        ++further;
    }
    int unresolved=0;
    for(auto& c:deferred){
        if(!c.a.empty()){++unresolved;continue;}
        if(!c.rel.empty())rels.push_back(move(c.rel));
    }
    cout<<"list further pivots="<<further<<" unresolved="<<unresolved
        <<" rank="<<peeled+piv.size()+further<<" dependencies="<<rels.size()<<endl;
    map<int,int> sizes,terms;
    for(const auto& rel:rels){
        validateRel(g,rel,roots);++sizes[int(rel.size())];
        int n=0;for(auto [id,v]:rel){(void)id;for(auto a:v)n+=int(abs(a));}
        ++terms[n];printRel(rel,roots);
    }
    for(auto [k,v]:sizes)cout<<"list dependency support="<<k<<" count="<<v<<endl;
    for(auto [k,v]:terms)cout<<"list dependency monomial mass="<<k<<" count="<<v<<endl;
    assert(unresolved==0 && peeled+piv.size()+further+rels.size()==size_t(d));
    if(d==2783318){
        assert(peeled==2781813 && piv.size()==1046 && further==37);
        assert(rels.size()==422 && sizes.size()==2 && terms.size()==2);
        assert(sizes[2]==107 && sizes[3]==315 && terms[2]==107 && terms[3]==315);
    }
}
} // namespace partnerdep
