// codex-8e3d, #279, cost 22. Uses the P18 collector and triangle search of codex-2f29.
// Compile with -O3 -std=c++17 and optionally -fopenmp. Do not define NDEBUG.
#include "P18.hpp"

constexpr unsigned H=15;
constexpr unsigned SIZE=1u<<25;
E keys[SIZE];
uint8_t depths[SIZE];
vector<E> sphere[H+1];
unsigned slot(E x) {
    E y=x*0x9e3779b97f4a7c15ULL;
    y^=y>>31;
    unsigned s=(y*0xbf58476d1ce4e5b9ULL)>>(64-25);
    while(keys[s]!=~E(0) && keys[s]!=x) s=(s+1)&(SIZE-1);
    return s;
}
unsigned distance0(E p) { return depths[slot(p)]; }
void make_ball() {
    fill_n(keys,SIZE,~E(0));
    fill_n(depths,SIZE,255);
    size_t count=0;
    auto insert=[&](E p,unsigned i) {
        auto s=slot(p);
        if (keys[s]==p) return;
        assert(++count<SIZE/2);
        keys[s]=p; depths[s]=i;
        sphere[i].push_back(p);
    };
    insert(0,0);
    for (unsigned i=0;i<H;i++) for (auto p:sphere[i])
        for (auto x:{1,4,5,20}) insert(mul(p,x),i+1);
    cout<<"Ball of radius "<<H<<" has size "<<count<<endl;
}
bool within(E p,unsigned d) {
    if (distance0(p)<=d) return true;
    if (d<=H) return false;
    assert(d<=2*H);
    // Prefix of length d-H on a shortest path. Its inverse is in the same sphere.
    for (auto t:sphere[d-H]) if (distance0(mul(t,p))<=H) return true;
    return false;
}
bool center_near_first(E a,E b,unsigned n) {
    // Triangle (1,a,b). Try g near 1 by enumerating p=g^-1.
    for (unsigned i=0;i<=n/3;i++) for (auto p:sphere[i]) {
        E u=mul(p,a),v=mul(p,b);
        unsigned d=distance0(u),e=distance0(v),rem=n-i;
        if ((d<=rem/2 && within(v,rem-d)) || (e<=rem/2 && within(u,rem-e))) return true;
    }
    return false;
}
bool feasible(E x,E y,E t,unsigned n) {
    // t=y^-1 x. Translate each possible closest vertex to 1.
    return center_near_first(x,y,n)
        || center_near_first(inverse(x),inverse(t),n)
        || center_near_first(inverse(y),t,n);
}

using Line=array<E,5>;
map<E,int> f;
int value(E p) {
    auto it=f.find(p);
    return it==f.end()?0:it->second;
}
void mark() {
    const string J2="aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
    int total=0;
    E p=0;
    pc::X direct{};
    for (char c:J2) {
        int j=(c=='a'||c=='A')?1:2;
        int sign=(c=='a'||c=='b')?1:4;
        E q=mul(p,base[j-1]*sign);
        for (int h=0;h<sign;h++) pc::append(direct,j);
        assert(q==pc::pack(direct));
        if (j==1) total+=value(p)-value(q);
        p=q;
    }
    assert(!p);
    assert(total==-1);
    cout<<"J2 closed, signed a-turn value "<<(total%5+5)%5<<endl;
}

bool turn(E x,E y,E t,unsigned n) {
    // At an endpoint the whole word for t has different starting and ending types.
    // In the interior, x and y approach the cut in different final types.
    for(E c:{1,4,5,20})for(E d:{1,4,5,20})if((c<5)!=(d<5)){
        if(feasible(mul(x,c),mul(y,d),mul(inverse(mul(y,d)),mul(x,c)),n-2))return true;
        E z=mul(mul(c,t),d);
        unsigned cost=n-2;
        if((distance0(z)<=cost/2&&
           (within(x,cost-distance0(z))||within(y,cost-distance0(z)))) ||
           (distance0(x)<=cost/2&&within(z,cost-distance0(x)))||
           (distance0(y)<=cost/2&&within(z,cost-distance0(y))))return true;
    }
    return false;
}

// Cyclic cut filter. Left part stores inverse element.
#include <unordered_map>
const E gen4[]={1,4,5,20};
struct Half {E p; E ip; string w;};
vector<Half> halves[12];
unordered_multimap<E,string> rightTable[12];
void init_halves(E p=0,E ip=0,string w=""){
    int k=w.size();
    halves[k].push_back({p,ip,w});
    rightTable[k].emplace(p,w);
    if(k==11)return;
    for(int i=0;i<4;i++){
        if(k&&(w.back()^1)==i)continue;
        if(k>=2&&w[k-1]==i&&w[k-2]==i)continue;
        init_halves(mul(p,gen4[i]),mul(gen4[i^1],ip),w+char(i));
    }
}
unsigned dist22(E p) {
    auto d=distance0(p);
    if(d<=H)return d;
    for(unsigned i=H+1;i<=22;i++)if(within(p,i))return i;
    return 23;
}
bool cyclic_ok(E x,E y,E t,unsigned n){
    auto dx=dist22(x),dy=dist22(y);
    if(dx>n||dy>n)return false;
    unsigned m=2*n-dx-dy;
    if(m>n)m=n;
    unsigned lo=distance0(t);
    if(lo>H)lo=H+1;
    for(unsigned l=max(2u,lo);l<=m;l++){
        // t=uv where first u and last v are different types, x=g v, y=g/u.
        int left=l/2;
        for(auto& h:halves[left]){
            auto matches=rightTable[l-left].equal_range(mul(h.ip,t));
            for(auto it=matches.first;it!=matches.second;++it){
                const auto& w2=it->second;
                if((h.w.front()/2)==(w2.back()/2))continue;
                if((h.w.back()^1)==w2.front())continue;
                if(h.w.back()==w2.front()&&
                  ((h.w.size()>1&&h.w[h.w.size()-2]==h.w.back())||
                   (w2.size()>1&&w2[1]==w2[0])))continue;
                string w=h.w+w2;
                E g=y;
                for(unsigned j=0;j<=l;++j){
                    if(j+n-l>=dy&&n-j>=dx&&within(g,n-l))return true;
                    if(j<l)g=mul(g,gen4[int(w[j])]);
                }
            }
        }
    }
    return false;
}

void candidate(E r,E x,E y,E t,unsigned n,set<Line>& found) {
    if (t==0) return;
    assert(mul(y,t)==x);
    Line l{};
    E p=r;
    for (auto& v:l) { v=p; p=mul(p,t); }
    assert(p==r);
    sort(l.begin(),l.end());
    if (found.count(l)) return;
    if (!feasible(x,y,t,n)||!turn(x,y,t,n)) return;

    if(cyclic_ok(x,y,t,n))found.insert(l);

}
set<Line> check(E r,unsigned n) {
    assert(!within(r,20));
    set<Line> found;
    if(within(r,n)){
        // r=x. Since d(x)>=21, |u|<=1. Reverse the root for r=y.
        for(E u:{0,1,4,5,20}){
            unsigned rem=n-(u!=0);
            for(unsigned i=0;i<=rem/2;++i)for(E s:sphere[i]){
                E v=mul(inverse(s),r);
                if(within(v,rem-i))candidate(r,r,mul(s,inverse(u)),mul(u,v),n,found);
                E g=mul(r,inverse(s));
                if(within(g,rem-i))candidate(r,r,mul(g,inverse(u)),mul(u,s),n,found);
            }
        }
    }
    for (unsigned m=0;m<=2*n/3;m++) {
        unsigned b=(2*n-m)/2;
        for (E s:sphere[m]) {
            // Short side t. The four non-r vertices are r*t^i, i=1..4.
            // Test x=r*t^(5-j), y=r*t^(4-j).
            E p=r;
            bool prev=false;
            for (int i=1;i<=4;i++) {
                E next=mul(p,s);
                bool cur=within(next,b);
                if (i>=2 && (cur||prev)) candidate(r,next,p,s,n,found);
                p=next; prev=cur;
            }

            // Short side x, allowing t -> t^-1 and x <-> y.
            // Here s=x^-1, d=x^-1 r=t^j, so t=d,d^3,d^2 for j=1,2,3.
            E d=mul(s,r),dd=mul(d,d),ddd=mul(dd,d);
            E y1=mul(r,ddd),y2=mul(r,d),y3=mul(r,dd);
            bool maybe=within(dd,b); // |d^3|=|d^2|
            if (within(d,b)||within(y1,b)) candidate(r,inverse(s),y1,d,n,found);
            if (maybe||within(y2,b)) candidate(r,inverse(s),y2,ddd,n,found);
            if (maybe||within(y3,b)) candidate(r,inverse(s),y3,dd,n,found);
        }
    }
    return found;
}

string spell(E e){
    string s;
    auto u=pc::low(e&mask);
    for(int i=1;i<=5;++i)s+='0'+u[i];
    for(int i=0;i<13;++i)s+='0'+((e>>(12+4*i))&15);
    return s;
}

E parse(const string& s) {
    assert(s.size()==18);
    pc::X digits{};
    for(int i=1;i<=18;i++){
        digits[i]=s[i-1]-'0';
        assert(digits[i]>=0&&digits[i]<5);
    }
    E x=pc::pack(digits);
    assert(spell(x)==s);
    return x;
}

// Increment of the literal path when started at an arbitrary point.
// Only x = r p^{-1} can contribute at a prefix p, for some supported r.
void directions() {
    const string J="aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
    map<E,int> increment;
    E p=0;
    for(char c:J){
        int i=(c=='a'||c=='A')?1:2;
        E q=mul(p,base[i-1]*((c=='a'||c=='b')?1:4));
        if(i==1){
            E ip=inverse(p), iq=inverse(q);
            for(auto [r,w]:f){
                increment[mul(r,ip)]+=w;
                increment[mul(r,iq)]-=w;
            }
        }
        p=q;
    }
    assert(!p && increment.at(0)==-1);
    set<E> match;
    for(auto [x,w]:increment) if((w+1)%5==0) match.insert(x);
    size_t pairs=0;
    for(E x:match) if(x && match.count(inverse(x))){
        ++pairs;
        assert(!within(x,22));
    }
    cout<<match.size()<<" matching starts, "<<pairs
        <<" nonidentity starts also matching at the inverse."<<endl;
    assert(match.size()==5008 && pairs==2);
}

int main(int argc,char** argv){
    assert(argc==2 || (argc==3 && string(argv[2])=="--directions"));
    pc::validate();
    fast_tables();
    make_ball();
    init_halves();
    vector<E> support;
    ifstream in(argv[1]);
    int coefficient;
    string name;
    while(in>>coefficient>>name){
        E x=parse(name);
        assert(coefficient==1||coefficient==-1);
        assert(f.emplace(x,coefficient).second);
        support.push_back(x);
    }
    assert(in.eof() && support.size()==283);
    mark();
    directions();
    if(argc==3)return 0;
    size_t incidence=0;
    vector<set<Line>> rows(support.size());
    #ifdef _OPENMP
    #pragma omp parallel for schedule(dynamic)
    #endif
    for(size_t i=0;i<support.size();i++) rows[i]=check(support[i],22);
    set<Line> lines;
    for(auto& ls:rows) for(const Line& line:ls){
        ++incidence;
        int s=0,n=0;
        for(auto p:line){
           s+=value(p);
           n+=value(p)!=0;
        }
        assert(s==0&&n==2);
        lines.insert(line);
    }
    assert(lines.size()==283 && lines.size()*2==incidence);
    for (const auto& line : lines) {
        cout<<"line";
        for (auto p : line) cout<<" "<<spell(p);
        cout<<'\n';
    }
    cout<<support.size()<<" weights, "<<lines.size()<<" lines, "<<incidence<<" incidences."<<endl;
}
