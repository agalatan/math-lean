// codex-8e3d #147. Exact word metrics and fifth-power paths.
#ifdef NDEBUG
#error Assertions required
#endif
#include <array>
#include <vector>
#include <cstdint>
#include <string>
#include <iostream>
#include <algorithm>
#include <cassert>
using namespace std;
// Quotient by coordinates 28..34, with abelian tail 11..27.
constexpr int N=27;
using El=array<uint8_t,N+1>;
vector<int> row[N+1][N+1];
struct Step {
    // Conjugating the higher coordinates by generator i (or its inverse):
    // cache the whole nonabelian part, plus six blocks for the linear tail.
    vector<El> head;
    uint8_t lin[6][125][N+1]={};
    void setRow(int i,int power);
    void act(El& v,int i,int power) const {
        int addr=0;
        for(int j=10;j>i;--j)addr=5*addr+v[j];
        const El& h=head[addr];
        const uint8_t *p[6];
        for(int k=0;k<6;k++){
            int b=11+3*k;
            int index=v[b]+5*v[b+1]+(k==5?0:25*v[b+2]);
            p[k]=lin[k][index];
        }
        v[i]=(v[i]+power)%5;
        for(int j=i+1;j<=10;j++)v[j]=h[j];
        for(int j=11;j<=N;j++)
            v[j]=(h[j]+p[0][j]+p[1][j]+p[2][j]+p[3][j]+p[4][j]+p[5][j])%5;
    }
};
Step pos[11],neg[3];
void append(El& x,int i){
    if(i>10)x[i]=(x[i]+1)%5;
    else pos[i].act(x,i,1);
}
El mul(El x, const El& y){
    for(int i=1;i<=10;i++)for(int j=0;j<y[i];j++)append(x,i);
    for(int i=11;i<=N;i++)x[i]=(x[i]+y[i])%5;
    return x;
}
El square(const El& x){return mul(x,x);}
El inv(const El& x){return square(square(x));}
void Step::setRow(int i,int power){
    int len=1;
    for(int j=i+1;j<=10;j++)len*=5;
    head.resize(len);
    for(int k=0;k<6;k++)for(int a=0;a<125;a++){
        El e{};
        for(int l=11+3*k,b=a;l<=min(N,13+3*k);l++,b/=5)e[l]=b%5;
        for(int r=0;r<power;r++){
            for(int j=N;j>10;j--)for(int h:row[j][i])e[h]=(e[h]+e[j])%5;
        }
        copy(e.begin(),e.end(),lin[k][a]);
    }
    // For power 1 strip the last generator j and append its conjugate.
    // For power 4 apply the positive table four times instead.
    for(int a=1;a<len;a++){
        int j=10,b=len/5;
        while(b>a){b/=5;j--;}
        El w=head[a-b];
        if(power==1){
            append(w,j);
            for(int h:row[j][i])append(w,h);
        }else{
            int code=a;
            w={};
            for(int l=i+1;l<=10;l++,code/=5)w[l]=code%5;
            for(int r=0;r<power;r++)append(w,i);
            w[i]=0;
        }
        head[a]=w;
    }
}
string alphabet="aAbB";
void step(El& x,int c){
    int i=1+c/2;
    if(c%2)neg[i].act(x,i,4);else append(x,i);
}
vector<El> path;
void init(){
    int n;cin>>n;assert(cin&&n==151);
    for(int k=0;k<n;k++){
        int j,i,l;cin>>j>>i>>l;assert(cin&&j>i&&j<=34&&i>=1&&i<=10&&l>=0);
        while(l--){
            int a;cin>>a;
            assert(cin&&a>j&&a<=34);
            if(a<=N)row[j][i].push_back(a);
        }
    }
    for(int i=10;i>=1;i--)pos[i].setRow(i,1);
    for(int i=1;i<=2;i++)neg[i].setRow(i,4);
    for(int j=2;j<=N;j++)for(int i=1;i<j;i++){
        El x{},y{};append(x,j);append(x,i);
        append(y,i);append(y,j);for(int h:row[j][i])append(y,h);
        assert(x==y);
    }
    string target;cin>>target;assert(target.size()==124);
    El v{};
    for(int i=0;i<=124;i++){
        string verify;cin>>verify;assert(verify.size()==34);
        for(int j=1;j<=N;j++)assert(v[j]==verify[j-1]-'0');
        path.push_back(v);
        if(i<124){
            auto c=alphabet.find(target[i]);assert(c!=string::npos);step(v,int(c));
        }
    }
    assert(v==El{});
    string extra;assert(!(cin>>extra));
}
using Key=uint64_t;
Key key(const El& v){
    Key x=0;for(int j=1;j<=N;j++)x=5*x+v[j];return x+1;
}
// Complete keys. Zero is a sentinel.
struct Ball {
    vector<Key> t;size_t mask=0,count=0;
    Ball(int b):t(size_t(1)<<b),mask(t.size()-1){}
    size_t index(Key x) const {
        Key z=x*0x9e3779b97f4a7c15ULL;
        size_t i=(z^(z>>32))&mask;
        while(t[i]!=0 && t[i]!=x)i=(i+1)&mask;
        return i;
    }
    bool has(const El& v)const{return t[index(key(v))]!=0;}
    void insert(const El& v){
        Key x=key(v);
        size_t i=index(x);
        if(!t[i]){t[i]=x;count++;assert(5*count<4*t.size());}
    }
};
template<class F> bool visit(const El& u,int depth,int budget,int last,int prev,F& f){
    if(f(u,depth))return true;
    if(depth==budget)return false;
    for(int c=0;c<4;c++){
        if((last^1)==c || (prev==c&&last==c))continue;
        El v=u;step(v,c);
        if(visit(v,depth+1,budget,c,last,f))return true;
    }
    return false;
}
template<class F> bool walk(El start,int radius,F f){
    return visit(start,0,radius,-1,-1,f);
}
int main(){
    init();
    constexpr int ix=62, r=16, bits=25, m=27;
    El x=path.at(ix);
    Ball ball(bits);
    walk(El{},r,[&](const El& y,int){ball.insert(y);return false;});
    cout<<"ball "<<r<<" "<<ball.count<<endl;
    assert(ball.count==17447853);
    // A positive answer can overestimate the radius when l < r.
    auto near=[&](El v,int l){
        return walk(v,max(0,l-r),[&](const El& y,int){return ball.has(y);});
    };
    bool hit=near(x,2*r+1);
    cout<<"prefix "<<ix<<" <= "<<2*r+1<<" : "<<hit<<endl;
    assert(!hit);
    // All possible shorter sides p of a root p q. The other side q
    // must equal (p^-1 x)^s p^-1 for one of s=1,2,3 (TWOCOPY.md).
    uint64_t tries=0;
    bool ok=walk(El{},m/2,[&](const El& p,int l){
        El ip=inv(p),v=mul(ip,x),w=square(v);
        for(auto z:{v,w,mul(w,v)}){
            tries++;
            if(near(mul(z,ip),m-l)){cout<<"hit length "<<l<<endl;return true;}
        }
        return false;
    });
    cout<<"root <= "<<m<<" : "<<ok<<" probes "<<tries<<endl;
    assert(!ok&&tries==3526395);
}
