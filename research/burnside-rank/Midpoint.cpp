// codex-2f29. Exact finite-stage obstruction for the W of #727.
// Include path: research/burnside-infinity/positive/Checks for HWW.hpp.
#include "HWW.hpp"
#include <unordered_map>
#include <utility>
namespace {
using Str=vector<int>; // syllable 2*(d-1)+color with color 0=a, 1=b
Str cat(Str w,const Str& u){w.insert(w.end(),u.begin(),u.end());return w;}
Str normal(const Str& s){
    Str w;
    for(int c:s){
        if(!w.empty()&&w.back()%2==c%2){
            int d=(w.back()/2+c/2+2)%5;
            w.pop_back();
            if(!d) continue;
            c=2*(d-1)+c%2;
        }
        w.push_back(c);
    }
    return w;
}
Str inv(Str w){reverse(w.begin(),w.end());for(auto& x:w)x^=6;return w;}
string show(const Str& s){
    string out;
    for(int c:s)out+=(c%2?"b":"a")+to_string(c/2+1);
    return out;
}
Str parse(string s){
    assert(s.size()%2==0);
    Str w;
    for(size_t i=0;i<s.size();i+=2){
        assert((s[i]=='a'||s[i]=='b')&&'1'<=s[i+1]&&s[i+1]<='4');
        w.push_back(2*(s[i+1]-'1')+(s[i]=='b'));
    }
    return w;
}
V full(V state,const Str& w){
    for(int c:w)for(int j=0;j<c/2+1;++j)append(state,c%2+1);
    return state;
}
Q shortEval(Q state,const Str& w){
    for(int c:w)for(int j=0;j<c/2+1;++j)state=step(state,c%2+1);
    return state;
}
Str mu(const Str& w){
    Str r=cat(w,Str(w.rbegin(),w.rend()));
    return normal(cat(cat(r,r),w));
}
const Str X={0,1,0},Y={5,2,5};
const Str A=mu(cat(X,inv(Y))),C=mu(cat(inv(Y),inv(X))),H=normal(cat(A,inv(C)));

// Tables of all reduced left segments, with full checks on every positive hit.
// No random choices. Hash collisions retain every candidate.
struct Table {
    int radius,k;
    unordered_multimap<U,uint32_t> dict;
    explicit Table(int n): radius(n),k((n+1)/2) {
        assert(2<=n&&n<=28);
        dict.reserve(((1ULL<<(2*k+3))-2)/3);
        dict.emplace(signature(Q{}),1);
        for(int i=0;i<2;++i)insert(k,i,2+i,Q{});
    }
    void insert(int m,int c,uint32_t code,Q v){
        for(int i=0;i<4;i++){
            v=step(v,c+1);
            uint32_t next=code*4+i;
            dict.emplace(signature(v),next);
            if(m>1)insert(m-1,c^1,next,v);
        }
    }
    static Str expand(uint32_t code){
        if(code==1)return {};
        Str p;
        while(code>=4){p.push_back(2*(code%4));code/=4;}
        reverse(p.begin(),p.end());
        assert(code==2||code==3);
        int color=code%2;
        for(auto& c:p){c+=color;color^=1;}
        return p;
    }
};
struct Scan {
    const Table& table;
    Str g,neg;
    V target;
    Q aim;
    set<Str> hits;
    explicit Scan(const Table& table,Str mark):table(table),g(normal(mark)),neg(inv(g)),
        target(full({},g)),aim(shortEval({},g)){
        assert(target!=V{});
        assert(equal(aim.d.begin(),aim.d.end(),target.begin()));
    }
    void lookup(const Str& t,const Str& tail,int j,Q q){
        auto [l,r]=table.dict.equal_range(signature(q));
        for(auto it=l;it!=r;++it){
            Str p=Table::expand(it->second);
            if(!tail.empty()&&int(p.size())!=table.k)continue;
            p=cat(p,inv(tail));
            if(p.size()<t.size()||int(p.size()+t.size())>table.radius)continue;
            Str w=cat(p,t);
            if(w!=normal(w)||w.empty())continue;
            // j=0 would require p = g, with or without a continuation t.
            // Exclude EVERY preimage of length at most radius here.
            if(!j){assert(full({},p)!=target);continue;}
            if(t.empty()&&w.size()%2)continue; // same-color seam
            V v={};
            for(int i=0;i<j;++i)v=full(v,w);
            if(full(v,p)==target)hits.insert(min(w,inv(w)));
        }
    }
    void suffix(const Str& t,Str& tail,int j,int remaining,int c,Q q){
        for(int i=0;i<4;i++){
            q=step(q,1+c);
            tail.push_back(2*i+c);
            lookup(t,tail,j,q);
            if(remaining>1)suffix(t,tail,j,remaining-1,c^1,q);
            tail.pop_back();
        }
    }
    void solve(const Str& t){
        Q mid=shortEval(shortEval(aim,t),g);
        Q dest[4]={aim,shortEval(shortEval(mid,t),g),mid,
                   shortEval(shortEval(shortEval({},inv(t)),neg),inv(t))};
        for(int j=0;j<4;++j){
            if(j==0&&!t.empty())continue; // p = g handled separately
            Str tail;
            lookup(t,tail,j,dest[j]);
            int rem=table.radius-table.k-int(t.size());
            if(!rem)continue;
            if(t.empty())for(int c=0;c<2;++c)suffix(t,tail,j,rem,c,dest[j]);
            else suffix(t,tail,j,rem,1-t[0]%2,dest[j]);
        }
    }
    void build(Str& t,int c){
        for(int i=0;i<4;++i){
            t.push_back(2*i+c);
            solve(t);
            if(int(t.size())<table.radius/2)build(t,c^1);
            t.pop_back();
        }
    }
    void run(){
        Str t;
        // For w=pt a visit after w^j p satisfies
        // (tp)^(j+1) = t g. The j=0 search also excludes j=4,
        // which would imply t^(-1)=g. Inversion lets us insist |p|>=|t|.
        solve(t);build(t,0);build(t,1);
    }
};
int weight(const Str& w,V target,int copies){
    int d=0;
    V v={};
    for(int i=0;i<copies;i++)for(int c:w){
        if(c%2==0&&v==target)++d;
        for(int r=0;r<=c/2;r++)append(v,c%2+1);
        if(c%2==0&&v==target)--d;
    }
    assert(v==V{});
    return d;
}
} // namespace
int main(int argc,char**argv){
    readTable();setup();
    assert(argc>=2);
    int radius=atoi(argv[1]);
    Table tbl(radius);
    assert(full({},A)==full({},C));
    if(argc==2){
        // The extra four edges repair the first loss of the central edge.
        map<Str,int> sums;
        int total=0;
        for(string v:{"","a2b3a2","a3b2a3","b1a1b1","b4a4b4"}){
            Scan search(tbl,cat(A,parse(v)));
            search.run();
            int h=weight(H,search.target,1);
            total+=h;
            cout<<"edge "<<(v.empty()?"base":v)<<" H "<<h
                <<" hits "<<search.hits.size()<<endl;
            for(const auto& w:search.hits){
                int z=weight(w,search.target,5);
                if(z){
                    cout<<"  "<<w.size()<<" "<<show(w)<<" "<<z<<endl;
                    sums[w]+=z;
                }
            }
        }
        assert(total==1);
        int failures=0;
        for(auto& row:sums)if(row.second){
            ++failures;
            cout<<"failure "<<show(row.first)<<" "<<row.second<<endl;
        }
        cout<<"H "<<total<<" unbalanced fifths "<<failures<<endl;
        if(radius==16){
            assert(!failures&&sums.size()==4);
            for(auto& row:sums)assert(row.first.size()==15);
        }
        if(radius==17){
            assert(!failures&&sums.size()==6);
            int first=0,second=0;
            for(auto& row:sums){
                first+=row.first.size()==15;
                second+=row.first.size()==17;
            }
            assert(first==4&&second==2);
        }
        return failures?1:0;
    }
    for(int i=2;i<argc;i++){
        Str g=A;
        if(i<argc){
            string arg=argv[i];
            auto pos=arg.find(':');
            Str w=parse(arg.substr(0,pos));
            if(pos!=string::npos){
                int k=stoi(arg.substr(pos+1));
                assert(!w.empty()&&0<=k&&k<=5*int(w.size()));
                g={};
                while(k-->0)g.push_back(w[g.size()%w.size()]);
            } else g=w;
        }
        Scan search(tbl,g);
        search.run();
        cout<<"mark "<<show(g)<<" H "<<weight(H,search.target,1)<<" hits "<<search.hits.size()<<endl;
        for(const auto& w:search.hits){
            int z=weight(w,search.target,5);
            if(z)cout<<w.size()<<" "<<show(w)<<" "<<z<<endl;
        }
    }
}
