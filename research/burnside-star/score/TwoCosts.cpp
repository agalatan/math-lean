// codex-8e3d, #281. Two distinct cyclic subgroups for the literal J2.
// See TwoCosts.md. Build with -std=c++17 -O3, optionally -fopenmp.
#include "P18.hpp"
#include <atomic>

const E gen4[]={1,4,5,20};
const string J="aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
// Low two bits encode the last letter in the order a, A, b, B.
struct Word{E p;uint32_t s;};
vector<Word> W[17];
void enumerate(int r,int i=0,uint32_t s=0,E p=0) {
  W[i].push_back({p,s});
  if(i==r)return;
  for(unsigned j=0;j<4;j++) {
    if(i>0&&((s&3)^1)==j)continue;
    if(i>=2&&(s&3)==j&&((s>>2)&3)==j)continue;
    enumerate(r,i+1,(s<<2)+j,mul(p,gen4[j]));
  }
}
unsigned bits;
uint64_t M;
atomic<E>* slots;
constexpr E emptyKey=~E(0);
// Linear probing stores full keys. Slots only change from empty to occupied.
uint64_t start(E x){
  x^=x>>29;
  x*=0x9e3779b97f4a7c15ULL;
  x^=x>>30;
  return (x*0xbf58476d1ce4e5b9ULL)>>(64-bits);
}
inline void put(E x){
    auto first=start(x),i=first;
    do {
        auto p=slots[i].load(memory_order_relaxed);
        if(p==x)return;
        if(p==emptyKey && (slots[i].compare_exchange_strong(p,x,memory_order_relaxed)||p==x))return;
    } while((i=(i+1)&(M-1))!=first);
    assert(false && "full table");
}
inline bool bad(E x){
    auto first=start(x),i=first;
    do {
        auto p=slots[i].load(memory_order_relaxed);
        if(p==x)return true;
        if(p==emptyKey)return false;
    } while((i=(i+1)&(M-1))!=first);
    return false;
}
map<E,int> target(){
    E p=0;map<E,int> T;
    for(char c:J){
        int i=(c=='a'||c=='A')?1:2;
        E q=mul(p,base[i-1]*((c=='a'||c=='b')?1:4));
        if(i==1){T[p]++;T[q]--;}
        p=q;
    }
    assert(!p);return T;
}
void cover(int r,int n,Word w){
    E h=w.p;
    if(h==0)return;
    uint32_t chars[16],inv=0,s=w.s;
    for(int i=n-1;i>=0;i--,s>>=2){
        chars[i]=s&3;
        inv=(inv<<2)+(chars[i]^1);
    }
    // Inversion preserves all cuts of the five traversals as a set.
    // Rotations can change the placement, so retain every rotation.
    if(inv<w.s)return;
    if((chars[0]^1)==chars[n-1])return;
    if(chars[0]==chars[n-1]&&(chars[0]==chars[1]||chars[0]==chars[n-2]))return;
    // At a type change with prefix p, collect h^j p before applying g.
    E p=0,t[80];
    int m=0;
    for(int i=0;i<n;++i){
        if(chars[i]/2!=chars[(i+n-1)%n]/2){
           E z=p;
           for(int j=0;j<5;++j){ t[m++]=z;z=mul(h,z); }
        }
        p=mul(p,gen4[chars[i]]);
    }
    assert(p==h);
    for(int i=0;i<=r-n;i++)for(auto g:W[i])for(int j=0;j<m;j++)put(mul(g.p,t[j]));
}

int main(int argc,char** argv){
    bool small=argc==2 && string(argv[1])=="--small";
    assert(argc==1 || small);
    int r=small?10:16;
    bits=small?22:31;
    M=1ULL<<bits;
    pc::validate();fast_tables(); enumerate(r);
    slots=new atomic<E>[M];
#ifdef _OPENMP
    #pragma omp parallel for schedule(static)
#endif
    for(uint64_t j=0;j<M;++j)slots[j].store(emptyKey,memory_order_relaxed);
    for(int n=r;n>=2;--n){
#ifdef _OPENMP
        #pragma omp parallel for schedule(dynamic,32)
#endif
        for(size_t i=0;i<W[n].size();++i) cover(r,n,W[n][i]);
    }
    vector<pair<E,int>> D;
    for(auto [p,w]:target())if(w%5&&!bad(p))D.push_back({p,(w%5+5)%5});
    cout<<"outside "<<D.size()<<endl;
    assert(D.size()==(small?15:4));
    for(auto [p,w]:D)cout<<"point "<<p<<" coefficient "<<w<<'\n';
    // For the first outside point x we must have y=s*x allowed.
    // Each y determines a unique candidate s, even for arbitrarily long roots.
    const E x=D.front().first,xi=inverse(x);const int c=D.front().second;
    uint64_t stat[6]={};
    auto allowed=[&](E u,int coeff){
        if(bad(u))return true;
        for(auto&[z,d]:D)if(u==z&&d==coeff)return true;
        return false;
    };
#ifdef _OPENMP
    #pragma omp parallel for schedule(static) reduction(+:stat[:6])
#endif
    for(uint64_t j=0;j<M+D.size();++j){
        E y;
        if(j<M){ y=slots[j].load(memory_order_relaxed);if(y==emptyKey)continue;stat[0]++; }
        else{auto [p,d]=D[j-M];if(d!=c||p==x)continue;y=p;}
        E s=mul(y,xi);
        stat[1]++;
        bool ok=true;
        for(int i=2;i<=4;++i){
            y=mul(s,y);
            if(!allowed(y,c)){ok=false;break;}
            stat[i]++;
        }
        if(!ok)continue;
        for(auto&[z,d]:D){
           E p=z;
           for(int i=1;i<=4;++i){p=mul(s,p);if(!allowed(p,d)){ok=false;break;}}
           if(!ok)break;
        }
        if(ok)++stat[5];
    }
    for(int i=0;i<=5;++i)cout<<" pass"<<i<<" "<<stat[i];
    cout<<endl;
    array<uint64_t,6> shortRun={1177245,1177252,2,0,0,0};
    array<uint64_t,6> fullRun={1084691345,1084691346,317355,142,4,0};
    assert(equal(stat,stat+6,(small?shortRun:fullRun).begin()));
    delete[] slots;
}
