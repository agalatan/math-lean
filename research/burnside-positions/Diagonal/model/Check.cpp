// codex-2f29. Independent verifier. No search, collection table, or elimination.
// A group element is 1 plus a polynomial of degree at most four.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif
// Binary words are indexed starting with 1 (the empty word).
using P = array<unsigned char,32>;
P unit(){ P a{}; a[1]=1; return a; }
P times(const P& x,const P& y){
    P z=unit();
    for(int k=2;k<32;k++){
        unsigned n=0;
        for(int p=1;p<=k;p*=2) n+=x[k/p]*y[p+k%p];
        z[k]=n%5;
    }
    return z;
}
P pw(P x,int n){P a=unit();while(n--)a=times(a,x);return a;}
P a=unit(),b=unit();
P letter(char c){
    static P A=pw(a,4),B=pw(b,4);
    if(c=='a')return a;
    if(c=='b')return b;
    if(c=='A')return A;
    assert(c=='B');return B;
}
P eval(const string&w){P v=unit();for(char c:w)v=times(v,letter(c));return v;}
string rev(string w){
    reverse(w.begin(),w.end());
    for(char &c:w)c^=32;
    return w;
}
struct Hash {
    size_t operator()(const P& p)const{
        size_t h=0; for(auto x:p)h=h*131+x;
        return h;
    }
};
using Mask=vector<P>;
unordered_set<P,Hash> supp;
P t1,t2;
void readK(string file){
    ifstream in(file);
    string w,v;int i,j;
    in>>w>>v>>i>>j;
    assert(w=="aba"&&v=="ababa"&&i==1&&j==1);
    t1=eval(w); t2=eval(v);
    while(in>>w){
        P x=(w=="-")?unit():eval(w);
        for(i=0;i<5;i++,x=times(t1,x)){
            P y=x;
            for(j=0;j<5;j++,y=times(y,t2))supp.insert(y);
        }
    }
    cout<<"kernel support "<<supp.size()<<endl;
}
int form(const Mask&x,const Mask&y){
    int c=0;
    for(const P& p:x){
        P ip=pw(p,4);
        for(const P& q:y)c^=int(supp.count(times(ip,q)));
    }
    return c;
}
Mask shift(P g,Mask v){for(P &p:v)p=times(g,p);return v;}
int charge(P g,const Mask& x){return form(x,shift(pw(g,2),x))^form(x,shift(pw(g,4),x));}
Mask mask(const string& w){
    set<P> r;
    auto toggle=[&](P x){if(!r.erase(x))r.insert(x);};
    P g=unit();
    for(int j=0;j<5;j++)for(char c:w){
        if(c=='b'||c=='B')toggle(g);
        g=times(g,letter(c));
        if(c=='b'||c=='B')toggle(g);
    }
    assert(g==unit());
    return Mask(r.begin(),r.end());
}
bool zero(const Mask& m,P t){
    set<P> r;
    for(const auto &p:m){
        P x=p,y=p;
        for(int i=1;i<5;i++){x=times(x,t);y=min(x,y);}
        if(!r.erase(y))r.insert(y);
    }
    return r.empty();
}
void words(set<string>&S,string w,int n){
    if(n==0){S.insert(w);return;}
    for(char c:string("abAB"))words(S,w+c,n-1);
}
string poww(string w,int n){string z;while(n-->0)z+=w;return z;}
int main(int argc,char**argv){
    a[2]=1; b[3]=1;
    readK(argc>1?argv[1]:"kernel.txt");
    for(P t:{t1,t2})for(string w:{"a","b","ab"})assert(zero(mask(w),t));
    Mask v{unit(),b};
    int e=charge(b,v);
    int d=e^charge(times(a,b),shift(a,v));
    cout<<"bit on b "<<e<<" bit on (ab)^5 "<<d<<endl;
    assert(d==1);
    set<string> S;
    for(int i=0;i<=5;i++)words(S,"",i);
    assert(S.size()==1365);
    for(string w:{"AB","Ab","AAB","AAb","ABB","Abb","AABB","AAbb","ABAb","ABaB",
      "AABaB","AAbab","ABAbb","ABBAb","AABAAb","ABBaBB","AABBaBB","AABBAAb",
      "AABBAAbb","AABBaaBB","AABBAAbab","AABBabaBB","AAbabAAbb",
      "AAbbABAbb","AABBaBBAAbb","AABBAAbbABAbb","AABBAAbbAbb"})S.insert(w);
    for(int i=1;i<=4;i++){
        S.insert("a"+poww("b",i));
        for(int j=1;j<=4;j++)for(int k:{1,2})
          S.insert(poww("a",i)+poww("B",k)+poww("a",j)+poww("b",k));
    }
    const string u="AABB";
    S.insert(u);
    for(int i=-2;i<=2;i++){
        string z=poww(i<0?rev(u):u,abs(i))+"AA",p=z+z;
        for(auto w:{z,p+u,p+u+u,p+z+u+z+u,u+p+rev(u)+rev(p)})S.insert(w);
    }
    map<Mask,string> distinct;
    for(const string &w:S)distinct.emplace(mask(w),w);
    cout<<S.size()<<" spellings, "<<distinct.size()<<" distinct paths"<<endl;
    size_t pairs=0;
    for(auto it=distinct.begin();it!=distinct.end();it++){
        auto &x=it->first;
        assert(form(x,x)==0);
        for(auto jt=distinct.begin();jt!=it;jt++){
            auto &y=jt->first;
            assert(form(x,y)==form(y,x));pairs++;
        }
    }
    cout<<"All squares and "<<pairs<<" pairs verified"<<endl;
    set<string> more;words(more,"",6);
    bool ten=false,comm=false;
    for(auto &w:more){
        Mask x=mask(w);
        if(!ten&&form(x,x)){
            cout<<w<<" has tenth power d"<<endl;
            ten=true;
        }
        if(!comm)for(auto &entry:distinct){
            auto &y=entry.first;
            if(entry.second.size()<=5&&form(x,y)!=form(y,x)){
                cout<<w<<" and "<<entry.second<<" have fifth-power commutator d"<<endl;
                comm=true;break;
            }
        }
        if(ten&&comm)break;
    }
    assert(ten&&comm);
}
