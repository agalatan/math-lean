// codex-2f29. Signed length in the five level-two marks, not the ambient pair.
// Build with P18.hpp and HWW.hpp from the repository, assertions enabled.
#include "P18.hpp"
#include "HWW.hpp"

using I=uint32_t;
const int halfSize=8;
const int slots=1<<22;
struct Entry { E v; I prev,word; };
vector<Entry> rec;
I buckets[slots];
I bucket(E v) {
    v ^= v>>29;
    v *= 0x9e3779b97f4a7c15ULL;
    return v>>(64-22);
}
string inv(string s){reverse(s.begin(),s.end());for(char& c:s)c^=32;return s;}
V prod(V v,const V& w) {
    for(int i=1;i<=34;i++) for(unsigned j=0;j<w[i];j++) append(v,i);
    return v;
}
E shortPart(const V& v) {
    pc::X t{};copy_n(v.begin(),19,t.begin());return pc::pack(t);
}
V vals[10];
E mark[10];
void build(){
    readTable();pc::validate();fast_tables();
    for(int i=1;i<=18;i++)for(int j=1;j<i;j++){
        vector<int> rhs;
        for(int k:rel[i][j]) if(k<=18)rhs.push_back(k);
        assert(rhs==pc::c[i][j]);
    }
    vector<string> p={"xy","xyx","xyyx"},q=p;
    for(int j=0;j<2;j++){
        auto a=p,b=q;
        for(int i=0;i<3;i++){
            p[i]=a[i]+b[(i+1)%3]+a[(i+2)%3];
            q[i]=b[(i+2)%3]+a[(i+1)%3]+b[i];
        }
    }
    vector<string> words={p[1]+inv(p[0]),p[2]+inv(p[0]),p[0]+q[0],p[0]+q[1],p[0]+q[2]};
    for(int i=0;i<10;i++){
        string w=words[i/2];if(i%2)w=inv(w);
        V v{};E f=0;
        for(char c:w){
            int j=tolower(c)=='x'?1:2;
            for(int k=0;k<(isupper(c)?4:1);k++){
                append(v,j);f=mul(f,j==1?1:5);
            }
        }
        vals[i]=v; mark[i]=f;
        assert(shortPart(v)==f);
        if(i%2)assert(prod(vals[i-1],v)==V{});
    }
}
string spelling(E w){
    string s;
    while(w!=1){s+=char(w%10);w/=10;}
    reverse(s.begin(),s.end());return s;
}
uint64_t probes=0,exactHits=0,charged=0,byDepth[35]{},last[18]{};
int best[18]{};
string firstAt[35];
void verify(I first,E second){
    string a=spelling(first),b=spelling(second);
    for(auto it=b.rbegin();it!=b.rend();++it)a+=char(*it^1);
    int ex[5]={};
    for(unsigned char c:a)ex[c/2]+=c%2?-1:1;
    if(ex[1]%5==0)return;
    ++charged;
    const int weight[]={2,1,2,2,1};
    for(int j=0;j<5;j++)assert((ex[j]-weight[j]*ex[1])%5==0);
    V v{};
    for(unsigned char c:a)v=prod(v,vals[c]);
    assert(!shortPart(v));
    int k=19;while(k<=34&&!v[k])k++;
    if(k-1>best[a.size()]){best[a.size()]=k-1;last[a.size()]=0;}
    if(k-1==best[a.size()])last[a.size()]++;
    for(int h=18;h<k;h++){
        ++byDepth[h];
        if(firstAt[h].empty())for(unsigned char c:a)firstAt[h]+="aAbBcCdDeE"[c];
    }
}

// Split the cyclic spelling after eight letters (or at the end if shorter).
// The first piece starts with b, the second is read backwards and inverted.
template<bool left>
void scan(int n,int last,int run,E v,E w) {
    I slot=bucket(v);
    if constexpr(left){
        assert(w<=UINT32_MAX);
        rec.push_back({v,buckets[slot],I(w)});
        buckets[slot]=I(rec.size()-1);
    }else{
        ++probes;
        for(I i=buckets[slot];i;i=rec[i].prev)if(rec[i].v==v){
            if(w!=1 && rec[i].word<100000000)continue;
            exactHits++;verify(rec[i].word,w);
        }
    }
    if(!n)return;
    for(int c=0;c<10;c++){
        if(last>=0 && (last^1)==c)continue;
        if(run==2&&last==c)continue;
        if(!left && last<0 && c==2)continue;
        scan<left>(n-1,c,c==last?run+1:1,mul(v,mark[c]),10*w+c);
    }
}
int main(){
    build();
    rec.reserve(5300000);
    rec.push_back({0,0,0});
    scan<true>(halfSize-1,2,1,mark[2],12);
    cout<<"prefixes "<<rec.size()-1<<endl;
    scan<false>(halfSize+1,-1,0,0,1);
    cout<<"probes "<<probes<<" matches "<<exactHits<<" with charge "<<charged<<endl;
    for(int i=18;i<=34;i++) cout<<i<<" "<<byDepth[i]<<" "<<(firstAt[i].empty()?"-":firstAt[i])<<endl;
    for(int i=1;i<=17;i++)if(best[i])cout<<"length "<<i<<" deepest "<<best[i]<<" count "<<last[i]<<endl;
    assert(!byDepth[34]);
}
