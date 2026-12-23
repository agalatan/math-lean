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
// The quotient's tail (digits 6..18) is normal and elementary abelian.
// For fixed v, q v = (head(q) v) (tail(q)^v). Tabulate the four
// blocks separately. To get tail(q)^v subtract v from tail(q) v
// in the tail digits, which is valid since the heads coincide.
struct Action {
    array<array<Q,3125>,4> cache;
    explicit Action(const Str& v){
        Q a=shortEval({},v);
        for(int b=0;b<4;b++){
            int p=b?blocks[b][0]:1,e=blocks[b][1];
            int z=1;
            for(int j=p;j<=e;j++)z*=5;
            for(int key=0;key<z;key++){
                Q q;
                int u=key;
                for(int j=e;j>=p;j--){q.d[j]=u%5;u/=5;}
                q=shortEval(q,v);
                if(b){
                    for(int j=1;j<=5;j++)assert(q.d[j]==a.d[j]);
                    for(int j=6;j<=18;j++)q.d[j]=(q.d[j]+5-a.d[j])%5;
                }
                cache[b][key]=q;
            }
        }
    }
    Q apply(const Q& v)const{
        Q a=cache[0][pack(v,1,5)];
        const Q& b=cache[1][pack(v,6,10)];
        const Q& c=cache[2][pack(v,11,14)];
        const Q& d=cache[3][pack(v,15,18)];
        for(int j=6;j<=18;j++)a.d[j]=(a.d[j]+b.d[j]+c.d[j]+d.d[j])%5;
        return a;
    }
};
struct Scan {
    const Table& table;
    Str g,neg;
    Action right,left;
    V target;
    Q aim;
    set<Str> hits;
    explicit Scan(const Table& table,Str mark):table(table),g(normal(mark)),neg(inv(g)),right(g),left(neg),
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
    void solve(const Str& t,Q q){
        Q mid=right.apply(q);
        int rem=table.radius-table.k-int(t.size());
        for(int j=0;j<4;++j){
            if(j==0&&!t.empty())continue;
            // At equal lengths inversion swaps j=3 and j=1.
            // At j=2 it swaps the first color of t.
            if(2*(int)t.size()==table.radius && (j==3 || (j==2 && t.front()%2)))continue;
            Q dest=aim;
            if(j==1)dest=right.apply(shortEval(mid,t));
            if(j==2)dest=mid;
            if(j==3){
                Str negt=inv(t);
                dest=shortEval(left.apply(shortEval({},negt)),negt);
            }
            Str tail;
            lookup(t,tail,j,dest);
            if(!rem)continue;
            if(t.empty())for(int c=0;c<2;++c)suffix(t,tail,j,rem,c,dest);
            else suffix(t,tail,j,rem,1-t[0]%2,dest);
        }
    }
    void build(Str& t,int c,Q q){
        for(int i=0;i<4;++i){
            t.push_back(2*i+c);
            q=step(q,1+c);
            solve(t,q);
            if(int(t.size())<table.radius/2)build(t,c^1,q);
            t.pop_back();
        }
    }
    void run(){
        Str t;
        // For w=pt a visit after w^j p satisfies
        // (tp)^(j+1) = t g. The j=0 search also excludes j=4,
        // which would imply t^(-1)=g. Inversion lets us insist |p|>=|t|.
        solve(t,aim);build(t,0,aim);build(t,1,aim);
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
    if(argc==2||string(argv[2])=="--nine"||string(argv[2])=="--seventeen"){
        // The extra four edges repair the first loss of the central edge.
        map<Str,int> sums;
        int total=0;
        vector<pair<string,Str>> marks;
        for(string v:{"","a2b3a2","a3b2a3","b1a1b1","b4a4b4"})
            marks.push_back({v,cat(A,parse(v))});
        if(argc>2)for(string v:{"a1b1a1b2a3b2a1b1a1b2a3b2a4b4a4b3a2b3",
                                "b2a3b2a4b4a4b2a3b2a4b4a4b3a2b3a1b1a1"}){
            Str w=parse(v);
            const int first=(radius>=20 ? 37 : 39);
            for(int offset:{first,90-first}){
                Str p;
                for(int i=0;i<offset;++i)p.push_back(w[i%w.size()]);
                marks.push_back({show(w)+":"+to_string(offset),p});
                reverse(w.begin(),w.end());
            }
        }
        if(argc>2&&string(argv[2])=="--seventeen"){
            vector<pair<string,int>> cuts={
                {"a1b1a1b2a1b3a3b3a3b3a3b3a3b2a3b2a1b1a1",46},
                {"a1b1a1b2a2b3a4b3a4b3a4b3a4b2a3b2a1b1a1",46},
                {"a1b1a1b2a3b2a1b3a1b3a1b3a1b3a4b2a1b1a1",49},
                {"b2a3b2a4b3a1b4a1b4a1b4a1b4a4b4a4b2a3b2",46}
            };
            for(const auto& cut:cuts){
                Str w=parse(cut.first);
                assert(w.size()==19);
                for(int offset:{cut.second,95-cut.second}){
                    Str p;
                    for(int i=0;i<offset;++i)p.push_back(w[i%w.size()]);
                    marks.push_back({show(w)+":"+to_string(offset),p});
                    reverse(w.begin(),w.end());
                }
            }
        }
        // Under s, a marked turn goes to a marked turn of the same
        // colors. Reuse an exhaustive turn list for its reflected partner.
        map<V,set<Str>> reflected;
        for(const auto& item:marks){
            string v=item.first;
            V target=full({},item.second);
            set<Str> hits;
            auto it=reflected.find(target);
            if(it!=reflected.end())hits=it->second;
            else{
                Scan search(tbl,item.second);
                search.run();
                hits=search.hits;
                Str sg=item.second;
                for(int& c:sg)c^=6;
                auto& reflectedHits=reflected[full({},sg)];
                for(Str w:hits){
                    for(int& c:w)c^=6;
                    reflectedHits.insert(min(w,inv(w)));
                }
            }
            int h=weight(H,target,1);
            total+=h;
            cout<<"edge "<<(v.empty()?"base":v)<<" H "<<h
                <<" hits "<<hits.size()<<endl;
            for(const auto& w:hits){
                int z=weight(w,target,5);
                cout<<"  "<<w.size()<<" "<<show(w)<<" "<<z<<endl;
                sums[w]+=z;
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
        if(radius==18&&argc>2){
            assert(!failures&&sums.size()==14);
            map<int,int> lengths;
            for(auto& row:sums)++lengths[int(row.first.size())];
            assert(lengths[15]==4&&lengths[17]==2&&lengths[18]==8);
        }
        if(radius==19&&marks.size()==17){
            assert(!failures&&sums.size()==44);
            map<int,int> lengths;
            for(auto& row:sums)++lengths[int(row.first.size())];
            assert(lengths[15]==4&&lengths[17]==2&&lengths[18]==8&&lengths[19]==30);
        }
        if(radius==20&&marks.size()==17){
            assert(!failures&&sums.size()==64);
            map<int,int> lengths;
            for(auto& row:sums)++lengths[int(row.first.size())];
            assert(lengths[15]==4&&lengths[17]==2&&lengths[18]==8);
            assert(lengths[19]==30&&lengths[20]==20);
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
