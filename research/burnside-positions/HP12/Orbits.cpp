// codex-2f29. Truncated noncommutative algebra over F_5.
// Word code is binary 1 followed by bits 0 for x and 1 for y.
#include <iostream>
#include <vector>
#include <array>
#include <cassert>
#include <algorithm>
#include <string>
#include <fstream>
using namespace std;
using I=int;
using B=unsigned char;
constexpr I D=13,M=1<<(D+1);
using Poly=vector<pair<I,I>>;
I deg(I n){return 31-__builtin_clz(n);}
I cat(I i,I j){return ((i-1)<<deg(j))+j;}
struct Space{
    array<B,M> ok{};
    vector<Poly> basis=vector<Poly>(M);
    int nr=0;
    Space(){
        ok[1]=1;
        for(int i=2;i<M;++i)
            ok[i]=ok[i/2] && (i<32 || ((i%32)!=0 && (i%32)!=31));
    }
    Poly read(const string& s){
        array<int,M> a{},b{};
        a[1]=1;
        for(char c:s){
            bool inv=c=='X'||c=='Y';
            int g=(c=='x'||c=='X')?2:3;
            b=a;
            for(int i=1;i<M/2;++i)if(a[i]){
                int j=i;
                for(int l=1;l<=(inv?4:1);++l){
                    j=j*2+g-2;
                    if(j>=M||!ok[j])break;
                    b[j]=(b[j]+((l&1)&&inv?4:1)*a[i])%5;
                }
            }
            a=b;
        }
        Poly p;
        for(int i=2;i<M;++i)if(a[i])p.emplace_back(i,a[i]);
        return p;
    }
    Poly times(const Poly&a,const Poly&b){
        array<int,M> t{};
        for(auto [i,u]:a)for(auto [j,v]:b){
            int k=cat(i,j);
            if(k>=M)break;
            if(ok[k]) t[k]+=u*v;
        }
        Poly p;
        for(int i=1;i<M;++i)if(t[i]%5)p.emplace_back(i,t[i]%5);
        return p;
    }
    Poly power5(const string& s){
        Poly a=read(s),b=times(a,a);
        return times(times(b,b),a);
    }
    Poly reduce(const Poly& a,bool clean){
        if(a.empty())return {};
        static const int inv[5]={0,1,3,2,4};
        array<int,M> t{};
        for(auto [i,u]:a)t[i]=u;
        Poly p;
        int mult=1;
        for(int i=a[0].first;i<M;++i){
            int f=t[i]%5;
            if(!f)continue;
            if(!basis[i].empty()&&(clean||p.empty())){
                for(auto [j,u]:basis[i])t[j]+=(5-f)*u;
            }else{
                if(p.empty()&&!clean)mult=inv[f];
                p.emplace_back(i,f*mult%5);
            }
        }
        return p;
    }
    void add(const Poly& a){
        Poly p=reduce(a,false);
        if(p.empty())return;
        int i=p.front().first;
        ++nr;
        assert(basis[i].empty()&&p.front().second==1);
        basis[i]=std::move(p);
        if(i>=M/2)return;
        for(int d:{2,3})for(bool left:{false,true}){
            Poly v;
            for(auto [j,u]:basis[i]){
                if(j>=M/2)break;
                int k=left?cat(d,j):cat(j,d);
                if(ok[k])v.emplace_back(k,u);
            }
            add(v);
        }
    }
    // A separating linear functional killing the whole ideal.
    void certificate(int j,string path){
        vector<int> w(M,0);
        assert(basis[j].empty());
        w[j]=1;
        for(int i=j-1;i>=1;--i)if(!basis[i].empty()){
            int x=0;
            for(auto [l,u]:basis[i])x+=w[l]*u;
            w[i]=(5-x%5)%5;
        }
        ofstream f(path);
        for(int i=1;i<M;++i)if(w[i])f<<i<<" "<<w[i]<<"\n";
    }
    Poly bracket(const Poly&a,const Poly&b){
        auto v=times(a,b),w=times(b,a);
        array<int,M> t{};
        for(auto [i,u]:v)t[i]=u;
        for(auto [i,u]:w)t[i]=(t[i]+5-u)%5;
        Poly p;
        for(int i=1;i<M;++i)if(t[i])p.emplace_back(i,t[i]);
        return p;
    }
};
// All a^5 with a in span([X,Y]) + J^3, J the positive-degree ideal.
void deep(Space& a){
    vector<Poly> atoms{Poly{{5,1},{6,4}}};
    for(int i=8;i<64;i++)atoms.push_back(Poly{{i,1}});
    for(int k=0;k<=3;k++){
        vector<int> t(5-k,0);
        auto go=[&](auto& self,int j,int w)->void{
            if(t.size()==5){
                array<int,M> s{};
                do{
                    Poly p=atoms[t[0]];
                    for(int i=1;i<5;i++)p=a.times(p,atoms[t[i]]);
                    for(auto [i,u]:p)s[i]+=u;
                }while(next_permutation(t.begin(),t.end()));
                Poly p;
                for(int i=1;i<M;i++)if(s[i]%5)p.emplace_back(i,s[i]%5);
                a.add(p);
                return;
            }
            for(int i=j;i<(int)atoms.size();++i){
                int ww=w+deg(atoms[i][0].first)-2;
                if(ww>3)break;
                t.push_back(i);self(self,i,ww);t.pop_back();
            }
        };
        go(go,1,0);
    }
}
string act(const string& s,int j){
    string v;
    for(char c:s){
        if(j==3)v+= c=='x'?"xx":c=='X'?"XX":string(1,c);
        if(j==0)v+= c=='x'?'y':c=='y'?'x':c=='X'?'Y':'X';
        if(j==1)v+= c=='x'?'X':c=='X'?'x':c;
        if(j==2)v+= c=='x'?"xy":c=='X'?"YX":string(1,c);
    }
    string u;
    for(char c:v){
        if(!u.empty()&&(u.back()^32)==c)u.pop_back();
        else u+=c;
    }
    while(!u.empty()&&(u.front()^32)==u.back())u=u.substr(1,u.size()-2);
    return u;
}

// Short defining lists. An image or extra relation is tested by elimination,
// without inserting it before the test.
vector<string> ordinary={"x","y","XY","Xy","XXY","XXy","XYY","Xyy","XXYY","XXyy",
                         "XYXy","XYxY","YXYXY","YXYXYY","YxYxY","XYXYXX"};
vector<string> squared={"x","y","XY","Xy","XXY","XXy","XYY","Xyy","XXYY","XXyy",
                         "XYXy","XYxY","YXYXY","YXYXYY","XXYXXy","XXYxxY","YXXYXXY","YXXYXXYY"};
void check(Space& a,string word){
    assert(a.reduce(a.power5(word),true).empty());
}
void short_laws(Space& a,string s=""){
    if(!s.empty())check(a,s);
    if(s.size()<4)for(char c:string("xXyY"))
        if(s.empty() || (s.back()^32)!=c)short_laws(a,s+c);
}
void model(string name,int ops,vector<string> rels){
    Space a;
    deep(a);
    for(auto& s:rels)a.add(a.power5(s));
    cout<<name<<" dimension="<<count(a.ok.begin(),a.ok.end(),1)-a.nr<<endl;
    short_laws(a);
    for(auto& s:rels)for(int j=0;j<ops;j++)check(a,act(s,j));
    cout<<"all words of length <=4 and "<<rels.size()*ops<<" generator images pass"<<endl;
    Poly x{{2,1}}, y{{3,1}}, z=y;
    for(char t:string("xyyxyxyyxxx"))z=a.bracket(z,t=='x'?x:y);
    auto U=a.bracket(z,x),V=a.bracket(z,y);
    auto q=[&](Poly p,string id){
        auto v=a.reduce(p,true);
        cout<<id<<" survives="<<(!v.empty())<<endl;
        if(!v.empty())a.certificate(v.front().first,name+"-"+id+".txt");
        return !v.empty();
    };
    bool bx=q(U,"zx"),by=q(V,"zy");
    assert(bx==(ops==3)&&by);
    string w="xxyxY";
    bool bw=q(a.power5(w),"extra");
    assert(bw);
    a.add(a.power5(w));
    cout<<"after imposing extra fifth alone: "<<a.reduce(U,true).size()<<" "
       <<a.reduce(V,true).size()<<" normal form terms"<<endl;
    rels.push_back(w);
    for(int i=0;i<(int)rels.size();++i){
        auto s=rels[i];
        for(int j=0;j<ops;j++){
            auto t=act(s,j);
            int r=a.nr;
            a.add(a.power5(t));
            if(a.nr!=r)rels.push_back(t);
        }
    }
    cout<<"after extra fifth and orbit: dimension="<<count(a.ok.begin(),a.ok.end(),1)-a.nr
        <<" zx="<<a.reduce(U,true).size()<<" zy="<<a.reduce(V,true).size()<<endl;
    assert(a.reduce(U,true).empty() && a.reduce(V,true).empty());
}
int main(){
    model("Nielsen",3,ordinary);
    model("Squared",4,squared);
}
