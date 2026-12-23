// Star retained-subgroup test. Uses the full log basis of Transport.inc.
namespace mg {
constexpr int n=12;
#include <Magnus.hpp>
}
void mergers(Space& b,Space& a, const vector<int>& all){
    static_assert(N==mg::N);
    for(int i=1;i<N;i++)mg::len[i]=31-__builtin_clz(i);
    mg::len[0]=100;
    mg::A.a[2]=1;mg::B.a[3]=1;
    auto A=mg::A,B=mg::B;
    auto L=ad(A,B),C=ad(inv(A),B);
    mg::E v[4];
    for(int i=0;i<4;i++)v[i]=pw(C,-i)*pw(B,-i)*L*pw(B,i-1)*pw(C,i+1);
    auto logunit=[](const mg::E& h){
        assert(h.wt()>=5 && !h.a[0]);
        auto sq=dotp(h,h);Row r(N);
        for(int i=32;i<N;i++)r[i]=(h.a[i]+2*sq.a[i])%5;
        return r;
    };
    Row target(N);
    const string t="0000022030100";
    for(size_t j=0;j<all.size();j++){
        auto r=b.reduce(a.piv[all[j]]);
        int c=(t[j]-'0'+5-target[all[j]])%5;
        for(int u=32;u<N;u++)target[u]=(target[u]+c*r[u])%5;
    }
    for(size_t j=0;j<all.size();j++)assert(target[all[j]]==t[j]-'0');
    for(int k=1;k<=3;k++){
        mg::Group g;
        for(int j=1;j<=3;j++)if(j!=k)for(int i=0;i<5;i++)g.add(ad(pw(v[0],i),v[j]));
        g.close();
        assert(!g.bad);
        Space p=b;
        for(auto& h:g.b)if(h.wt()>=5)p.reduce(logunit(h),true);
        assert(p.reduce(a.piv[all.back()])==Row(N));
        Space extended=p;
        for(int i:all)extended.reduce(a.piv[i],true);
        assert(extended.keys.size()==p.keys.size()+12);
        for(int e:{1,-1})for(int j=0;j<5;j++)for(int i=0;i<5;i++){
            auto h=inv(ad(pw(v[0],j),pw(v[k],e)))*ad(pw(v[0],i),pw(v[k],e));
            while(h.wt()<5){
                int pivot=g.pivot[h.f()];assert(pivot>=0);
                h=h*g.bi[pivot];
            }
            auto r=logunit(h);
            int c=(10+e*(i-j)*(k==1?0:k==2?1:-1))%5;
            for(int u=32;u<N;u++)r[u]=(r[u]+(5-c)*target[u])%5;
            assert(p.reduce(r)==Row(N));
        }
    }
}
