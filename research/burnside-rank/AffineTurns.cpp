// codex-2f29. Exact affine extension for the comparison of #727.
// Include path: research/burnside-infinity/positive/Checks for HWW.hpp.
#include "HWW.hpp"
#include <atomic>
#include <thread>
#include <fstream>
#include <mutex>
#include <chrono>
// Fast right multiplication by a generator in all 34 HWW coordinates.
namespace {
struct Collection {
    static constexpr int ends[8]={5,10,14,18,22,26,30,34};
    V data[2][8][3125];
    void init(){
        for(int g=1;g<=2;g++)for(int b=0;b<8;b++){
            int p=b?ends[b-1]+1:2,e=ends[b],n=(e-p==4?3125:625);
            for(int key=0;key<n;key++){
                V v={};int u=key;
                for(int i=e;i>=p;i--){v[i]=u%5;u/=5;}
                append(v,g);
                if(b>0){
                    v[g]=(v[g]+4)%5;
                    for(int i=1;i<p;i++)assert(!v[i]);
                }
                data[g-1][b][key]=v;
            }
        }
        unsigned seed=17;
        for(int i=0;i<200;i++){
            V v={};
            for(int j=1;j<=34;j++){seed=seed*1664525u+1013904223u;v[j]=(seed>>12)%5;}
            for(int g:{1,2}){
                V a=v,b=v;
                append(a,g);apply(b,g);
                assert(a==b);
            }
        }
    }
    void apply(V& v,int g)const{
        auto& table=data[g-1];
        auto block=[&](int i)->const V&{
            int from=i?ends[i-1]+1:2;
            int k=0;
            for(int j=from;j<=ends[i];j++)k=5*k+v[j];
            return table[i][k];
        };
        V h=block(0);
        h[1]+=v[1];
        const V& b=block(1);
        // Only crossings of the first transformed tail block
        // through the tail of the head produce commutator digits.
        for(int i=6;i<=10;i++)if(b[i]){
            for(int j=i+1;j<=18;j++)if(h[j]){
                int z=int(h[j])*int(b[i]);
                for(int k:rel[j][i])h[k]=(h[k]+z)%5;
            }
        }
        for(int i=1;i<8;i++){
            const V& v1=block(i);
            for(int j=ends[i-1]+1;j<=34;j++)h[j]+=v1[j];
        }
        for(int j=1;j<=34;j++)v[j]=h[j]%5;
    }
};
Collection collector;
}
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
[[maybe_unused]] string show(const Str& s){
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
    for(int c:w)for(int j=0;j<c/2+1;++j)collector.apply(state,c%2+1);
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

using Vec=uint8_t __attribute__((vector_size(16)));
struct State {Vec t{}; unsigned h=0;};
State toState(Q q){
    State s;
    s.h=pack(q,1,5);
    for(int k=0;k<13;++k)s.t[k]=q.d[k+6];
    return s;
}
Q headQ(int h){
    Q q;
    for(int i=5;i>=1;--i){q.d[i]=h%5;h/=5;}
    return q;
}
Q product(Q q,Q r){
    V t={};copy(q.d.begin(),q.d.end(),t.begin());
    for(int i=1;i<=18;++i)for(int j=0;j<r.d[i];++j)append(t,i);
    copy_n(t.begin(),19,q.d.begin());
    return q;
}
// Conjugation of a tail by any head fixes digits 15..18 as a
// subgroup, and depends on the other tail digits linearly.
// Cache the deviation from identity on three blocks of 3, 2, 4.
struct Linear {
    Vec lo[125]{},mid[25]{},hi[625]{};
    void set(const Vec* basis){
        for(int i=1;i<125;i++)lo[i]=((lo[i-(i%5?1:(i%25?5:25))]+basis[(i%5?2:(i%25?1:0))])%5);
        for(int i=1;i<25;i++)mid[i]=((mid[i-(i%5?1:5)]+basis[(i%5?4:3)])%5);
        for(int i=1;i<625;i++)hi[i]=((hi[i-(i%5?1:(i%25?5:(i%125?25:125)))]+basis[(i%5?8:(i%25?7:(i%125?6:5)))])%5);
    }
    Vec operator()(Vec v)const{
        int a=v[0]*25+v[1]*5+v[2],b=v[3]*5+v[4],c=v[5]*125+v[6]*25+v[7]*5+v[8];
        return lo[a]+mid[b]+hi[c];
    }
};
struct Right {
    State head[3125];
    Linear delta;
    explicit Right(Str w){
        for(int i=0;i<3125;i++)head[i]=toState(shortEval(headQ(i),w));
        Vec basis[13];
        for(int i=0;i<13;i++){
            Q a;a.d[6+i]=1;
            State p=toState(shortEval(a,w));
            assert(p.h==head[0].h);
            basis[i]=(p.t+10-head[0].t-toState(a).t)%5;
            if(i>=9)for(int k=0;k<13;k++)assert(!basis[i][k]);
        }
        delta.set(basis);
    }
    State operator()(State s)const{
        State b=head[s.h];
        b.t=(b.t+s.t+delta(s.t))%5;
        return b;
    }
};
struct Pair {
    Vec second,third;
};
struct Powers {
    State two[3125],three[3125];
    Pair lo[3125][125],mid[125][25],hi[25][625];
    void setup(){
        // Equal heads give a linear affine action on the abelian tail.
        // tail(A h)-tail(h)=A^h for an input tail A written before h.
        Linear action[5];
        for(int i=0;i<5;i++){
            Q h;h.d[i+1]=1;
            Vec basis[13];
            for(int j=0;j<13;j++){
                Q a;a.d[6+j]=1;
                State p=toState(product(a,h));
                basis[j]=(p.t+5-toState(a).t)%5;
                // Validate the smaller head index on the two upper blocks.
                if(j>=9||(j>=5&&i>=2)||(j>=3&&i>=3))
                   for(int k=0;k<13;k++)assert(!basis[j][k]);
            }
            action[i].set(basis);
        }
        for(int h=0;h<3125;h++){
            Q head=headQ(h),sqr=product(head,head);
            two[h]=toState(sqr);
            three[h]=toState(product(sqr,head));
            auto apply=[&](Vec v){
                for(int i=0;i<5;i++)for(int j=0;j<head.d[i+1];j++)v=(v+action[i](v))%5;
                return v;
            };
            Vec a[9],b[9];
            for(int i=0;i<9;i++){
                Vec e{};e[i]=1;
                Vec v=apply(e),w=apply(v);
                a[i]=(v+5-e)%5;
                b[i]=(v+w+10-e-e)%5;
            }
            Linear l,m;l.set(a);m.set(b);
            for(int i=0;i<125;i++)lo[h][i]={l.lo[i],m.lo[i]};
            if(h%25==0)for(int i=0;i<25;i++)mid[h/25][i]={l.mid[i],m.mid[i]};
            if(h%125==0)for(int i=0;i<625;i++)hi[h/125][i]={l.hi[i],m.hi[i]};
        }
    }
    pair<State,State> operator()(State s)const{
        Vec v=s.t;
        int a=v[0]*25+v[1]*5+v[2],b=v[3]*5+v[4],c=v[5]*125+v[6]*25+v[7]*5+v[8];
        Pair p=lo[s.h][a],q=mid[s.h/25][b],r=hi[s.h/125][c];
        State x=two[s.h],y=three[s.h];
        x.t=(x.t+v+v+p.second+q.second+r.second)%5;
        y.t=(y.t+v+v+v+p.third+q.third+r.third)%5;
        return {x,y};
    }
};
Powers powers;
Right* moves[2];
U sig(State s){
    U a,b;
    __builtin_memcpy(&a,&s.t,8);
    __builtin_memcpy(&b,(const char*)&s.t+8,8);
    b+=(U(s.h)<<43);
    U z=a*0x9e3779b97f4a7c15ULL+b*0xb79abbf0a70131ccULL;
    z^=z>>30;
    z*=0xbf58476d1ce4e5b9ULL;
    return z^(z>>29);
}
struct Table{
    int radius,k,bits;
    U mask,low;
    vector<U> buckets;
    Table(int n,int width):radius(n),k(width),bits(2*k+2),
        mask((1ULL<<bits)-1),low(mask),buckets(mask+1,0){
        assert(2<=n&&n<=26&&k<=14&&k>=(n+1)/2);
        add({},1);
        for(int i=0;i<2;++i)insert(k,i,2+i,{});
    }
    void add(State s,unsigned code){
        U z=sig(s),p=z&mask;
        while(buckets[p])p=(p+1)&mask;
        buckets[p]=(z&~low)|code;
    }
    void insert(int m,int c,unsigned code,State v){
        for(int i=0;i<4;i++){
            v=(*moves[c])(v);
            unsigned next=code*4+i;
            add(v,next);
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
struct Scan{
    const Table& table;
    V target;
    Right by;
    State aim;
    set<Str> hits,shorts;
    struct Query{U z;unsigned t,tail;int j;};
    static constexpr int batch=64;
    Query queued[batch];int count=0;
    explicit Scan(const Table& table,const Str& g):table(table),target(full({},g)),
        by(g),aim(toState(shortEval({},g))){
        assert(target!=V{});
    }
    void extend(Str& w){
        if(w.size()==size_t(table.radius))return;
        int c=1-w.back()%2;
        for(int i=0;i<4;i++){
            w.push_back(2*i+c);
            hits.insert(min(w,inv(w)));
            extend(w);
            w.pop_back();
        }
    }
    void accept(const Query& x,unsigned code){
        if(x.tail!=1&&(code>>(2*table.k))<2)return;
        Str t=Table::expand(x.t),p=Table::expand(code);
        if(x.tail!=1)p=cat(p,inv(Table::expand(x.tail)));
        if(p.size()<t.size()||int(p.size()+t.size())>table.radius) return;
        Str w=cat(p,t);
        if(w!=normal(w)||w.empty())return;
        if(!x.j){
            if(full({},p)==target){
                shorts.insert(w);
                if(w.size()%2==0)hits.insert(min(w,inv(w)));
                extend(w);
            }
            return;
        }
        if(t.empty()&&w.size()%2)return;
        V v={};
        for(int i=0;i<x.j;++i)v=full(v,w);
        if(full(v,p)==target)hits.insert(min(w,inv(w)));
    }
    void flush(){
        for(int i=0;i<count;i++){
            U z=queued[i].z,index=z&table.mask;
            for(U val;(val=table.buckets[index]);index=(index+1)&table.mask)
                if(((val^z)&~table.low)==0)accept(queued[i],unsigned(val&table.low));
        }
        count=0;
    }
    void lookup(unsigned t,unsigned tail,int j,State s){
        U z=sig(s);
        __builtin_prefetch(&table.buckets[z&table.mask],0,0);
        queued[count++]={z,t,tail,j};
        if(count==batch)flush();
    }
    void suffix(unsigned t,unsigned tail,int j,int remaining,int c,State s){
        for(int i=0;i<4;i++){
            s=(*moves[c])(s);
            unsigned v=tail*4+i;
            lookup(t,v,j,s);
            if(remaining>1)suffix(t,v,j,remaining-1,c^1,s);
        }
    }
    void solve(unsigned t,int len,State q){
        // q=g t. The three possible preimages are q^2 g, q g, q^3 g.
        auto [x,y]=powers(q);
        int rem=table.radius-table.k-len;
        for(int j=len?1:0;j<=3;j++){
            if(2*len==table.radius&&(j==3||(j==2&&(t>>(2*len))%2)))continue;
            State p=j?by(j==1?x:(j==2?q:y)):aim;
            lookup(t,1,j,p);
            if(rem<=0)continue;
            if(len==0)for(int c=0;c<2;++c)suffix(t,2+c,j,rem,c,p);
            else{
                int c=1-(t>>(2*len))%2;
                suffix(t,2+c,j,rem,c,p);
            }
        }
    }
    void build(unsigned t,int len,int c,State q){
        for(int i=0;i<4;i++){
            q=(*moves[c])(q);
            unsigned v=t*4+i;
            solve(v,len,q);
            if(len<table.radius/2)build(v,len+1,c^1,q);
        }
    }
    void run(){
        solve(1,0,aim);build(2,1,0,aim);build(3,1,1,aim);flush();
    }
};
Str spell(string spec) {
    if(spec=="base")return A;
    auto sep=spec.find(':');
    if(sep==string::npos){
        if(spec[0]=='+')spec.erase(spec.begin());
        return cat(A,parse(spec));
    }
    Str w=parse(spec.substr(0,sep)),p;
    int k=stoi(spec.substr(sep+1));
    assert(!w.empty()&&k>0&&k<5*int(w.size()));
    for(int i=0;i<k;++i)p.push_back(w[i%w.size()]);
    return p;
}
Str reflect(Str w){
    for(auto& c:w)c^=6;
    return w;
}
Str canonical(Str w){
    Str u=reflect(w);
    return min(min(w,inv(w)),min(u,inv(u)));
}
Str repeat(const Str& w,int copies=5){
    Str t;
    for(int j=0;j<copies;j++)t=cat(t,w);
    return normal(t);
}
using Matrix=array<int,5>;
V g;
map<V,int> indicator[2];
int lookup(const map<V,int>& d, const V& v){
    auto i=d.find(v);
    return i==d.end()?0:i->second;
}
void setupEdges(){
    g=full({},A); assert(g==full({},C)&&g!=V{});
    for(int c=0;c<2;++c)for(int e=1;e<=4;++e){
        V u=full(g,{2*(e-1)+c});
        int ref=c?(e==1||e==2):(e==2||e==4);
        int bit=2*c+min(e,5-e);
        assert(indicator[c].emplace(u,ref|(1<<bit)).second);
    }
}
struct Voltage {
    map<V,int> labels;
    int offset=0;
    void add(const Str& p,int v){
        V q=full({},p),r=full({},reflect(p));
        assert(q!=V{}&&r!=V{});
        assert(labels.emplace(q,v).second);
        if(r!=q)assert(labels.emplace(r,v).second);
    }
    pair<int,Matrix> read(const Str& w)const{
        int d=0;
        Matrix z={};
        V p={};
        for(int x:w){
            int c=x%2;
            V r=full(p,{x});
            if(!c)d+=lookup(labels,p);
            int toggle=lookup(indicator[c],p)^lookup(indicator[c],r);
            if(toggle){
                int e=(d-offset-(c?0:lookup(labels,g)))%5;
                if(e<0)e+=5;
                for(int k=0;k<5;k++)if((toggle>>k)&1)
                    z[k]^=(e==4?15:1<<e);
            }
            if(!c)d-=lookup(labels,r);
            p=r;
        }
        return {d,z};
    }
    void check(){
        offset=read(A).first;
        assert(offset==0);
        assert(read(H).first==1&&read(H).second[0]==0);
        assert(read(cat(A,inv(reflect(A))))==make_pair(0,Matrix{1}));
        assert(read(cat(C,inv(reflect(C))))==make_pair(0,Matrix{15}));
    }
};
struct Edge {
    int first, sign;
    string code;
    Str p;
    set<Str> expected;
};
map<V,int> labels;
vector<int> image(const Str& w,int copies){
    V q={};
    vector<int> out;
    auto emit=[&](int x){
        if(!out.empty()&&out.back()==-x)out.pop_back();
        else out.push_back(x);
    };
    for(int i=0;i<copies;i++)for(auto c:w){
        if(c%2==0&&labels.count(q))emit(labels.at(q));
        q=full(q,{c});
        if(c%2==0&&labels.count(q))emit(-labels.at(q));
    }
    assert(q==V{});
    return out;
}
void verify(const vector<Edge>& edges,int radius,const Voltage& old, Voltage& next){
    set<Str> words,orbits;
    labels.clear();
    auto update=[](Str w,int i,int j,int swap){
        for(int& c:w)c=2*(((c/2+1)*(c%2?j:i))%5-1)+((c%2)^swap);
        return w;
    };
    for(const Edge& edge:edges)if(edge.first<=radius){
        next.add(edge.p,edge.sign);
        for(const auto& w:edge.expected)if(int(w.size())<=radius){
            words.insert(w);
            Str r=reflect(w);
            words.insert(min(r,inv(r)));
            orbits.insert(canonical(w));
        }
        int id=0;
        for(int swap=0;swap<2;swap++)for(int i=1;i<=2;++i)for(int j=1;j<=4;j++){
            ++id;
            Str w=update(edge.p,i,j,swap);
            V q=full({},w),r=full({},reflect(w));
            int x=edge.sign*(swap?-id:id);
            assert(q!=V{}&&labels.emplace(q,x).second);
            if(q!=r)assert(labels.emplace(r,x).second);
        }
    }
    next.check();
    assert(image(H,1)==vector<int>{1});
    if(radius>20){
        assert(next.offset==old.offset);
        assert(lookup(next.labels,g)==lookup(old.labels,g));
    }
    int defects=0;
    for(const Str& w:words){
        assert(image(w,5).empty());
        auto path=repeat(w);
        auto [d,v]=next.read(path);
        assert(d==0);
        assert(next.read(reflect(path)).second==v);
        if(radius>20){
            auto [prev,u]=old.read(path);
            if(prev)++defects;
            if(int(w.size())<radius)assert(!prev&&u==v);
        }
    }
    if(radius==22){
        // A single new root already maps to the first free generator.
        Str w=parse("a1b1a1b2a3b2a2b3a1b1a4b1a4b1a4b1a4b4a2b3a3b1a1");
        assert(w.size()==23&&normal(w)==w);
        assert(image(w,5)==vector<int>{1});
        assert(next.read(repeat(w))==make_pair(1,Matrix{1,0,1,0,1}));
    }
    cout<<"radius "<<radius<<" support "<<next.labels.size()<<" labels "<<labels.size()
        <<" roots "<<words.size()<<" orbits "<<orbits.size()<<" repaired "<<defects<<endl;
}
} // namespace
int main(int argc,char**argv){
    // By default replay the archived rows. Supply --exhaust for a fresh search.
    assert(argc==3||argc==4);
    int radius=stoi(argv[1]);
    assert(radius>=20&&radius<=26);
    ifstream input(argv[2]);
    assert(input.is_open());
    if(argc==4)assert(string(argv[3])=="--exhaust");
    vector<Edge> edges;
    int first;
    while(input>>first){
        Edge e{};
        int count;
        assert(20<=first&&first<=radius);
        assert(input>>e.code>>count);
        e.first=first;
        e.sign=e.code[0]=='-'?-1:1;
        if(e.sign<0)e.code.erase(e.code.begin());
        assert(!e.code.empty());
        e.p=spell(e.code);
        assert(count>0);
        for(int j=0;j<count;++j){
            string u;
            assert(input>>u);
            Str w=parse(u);
            assert(!w.empty()&&normal(w)==w&&w<inv(w)&&int(w.size())<=radius);
            if(first>20)assert(int(w.size())>=first);
            assert(e.expected.insert(w).second);
        }
        edges.push_back(e);
    }
    assert(input.eof()&&!edges.empty());
    auto start=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    readTable();collector.init();setup();powers.setup();
    Right a({0}),b({1});
    moves[0]=&a;moves[1]=&b;
    unsigned seed=17;
    auto check=[&](State s,Q q){
        State r=toState(q);
        assert(s.h==r.h);
        for(int i=0;i<16;i++)assert(s.t[i]==r.t[i]);
    };
    for(int i=0;i<80;i++){
        Q q;
        for(int j=1;j<=18;j++){seed=seed*1664525u+1013904223u;q.d[j]=(seed>>12)%5;}
        auto [x,y]=powers(toState(q));
        Q sq=product(q,q);
        check(x,sq);check(y,product(sq,q));
        check(a(toState(q)),step(q,1));check(b(toState(q)),step(q,2));
    }
    setupEdges();
    Voltage previous;
    for(int n=20;n<=radius;++n){
        Voltage next;
        verify(edges,n,previous,next);
        previous=next;
    }
    if(argc==3)return 0;
    int k=(radius+1)/2+1;
    Table tbl(radius,k);
    cerr<<"ready "<<elapsed()<<"s"<<endl;
    mutex logs;
    atomic<size_t> cursor{0};
    int count=getenv("WORKERS")?atoi(getenv("WORKERS")):1;
    count=max(1,min(count,int(edges.size())));
    vector<thread> threads;
    for(int t=0;t<count;t++)threads.emplace_back([&]{
        while(true){
            auto idx=cursor.fetch_add(1);
            if(idx>=edges.size())break;
            const auto& e=edges[idx];
            Scan st(tbl,e.p);
            st.run();
            // The closed-path cutoff needs the minimum distance of every active point.
            if(radius==22){
                if(e.code=="base")assert(st.shorts.size()==4);
                for(const auto& w:st.shorts)assert(w.size()>=22);
            }
            lock_guard<mutex> lock(logs);
            cerr<<"done "<<e.code<<" shorts "<<st.shorts.size()<<" hits "<<st.hits.size()
                <<" time "<<elapsed()<<"s"<<endl;
            assert(st.hits==e.expected);
        }
    });
    for(auto& t:threads)t.join();
    cout<<"verified full incidence lists for "<<edges.size()<<" representatives"<<endl;
}
