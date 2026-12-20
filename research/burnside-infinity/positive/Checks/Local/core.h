// codex-2f29. Exact finite actions for bounded fifth-power tests. C++17.
// ./action M [max_vertices_in_millions]. x,t act on the right, X,T are their inverses.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Run with assertions enabled
#endif
using namespace std;
using Id=uint32_t;
using Word=vector<int>;
using Clock=chrono::steady_clock;
const string letters="xXtT";
Word inverse(Word a){reverse(a.begin(),a.end());for(int& x:a)x^=1;return a;}
Word operator+(Word a,const Word& b){a.insert(a.end(),b.begin(),b.end());return a;}
Word power(const Word& a,int n){Word r;while(n-->0)r=r+a;return r;}
Word cj(const Word& a,const Word& b){return inverse(b)+a+b;}
Word cm(const Word& a,const Word& b){return inverse(a)+cj(a,b);}
struct Node{Id parent,to[2];};
struct Graph{
 static constexpr size_t bits=19,mask=(1<<bits)-1;
 vector<Node*> pool;
 Id count=0,live=0,cap;
 uint64_t closures=0, stepmerge=0, deep=0; Id fence=0; Word active;
 bool noise=false;
 void log(Id u,Id v){ if(!noise)return; for(int z:active)cerr<<letters[z];cerr<<" old="<<u<<" new="<<v<<"\n"; }
 vector<pair<Id,Id>> pending;
 Graph(Id c):cap(c){make(); make();live=1;}
 Node& operator[](Id i){return pool[i>>bits][i&mask];}
 Id make(){
    if(count==cap){cerr<<"vertex cap reached, no result at this radius"<<endl;exit(2);}
    if(!(count&mask))pool.push_back(new Node[1<<bits]);
    Id n=count++; (*this)[n]={n,{0,0}};live++;return n;
 }
 Id root(Id a){
    while((*this)[a].parent!=a){Id p=(*this)[a].parent;a=(*this)[a].parent=(*this)[p].parent;}
    return a;
 }
 Id go(Id a,int j){Id b=(*this)[a].to[j];return b?root(b):0;}
 Id step(Id a,int sym,bool extend){
    int j=sym>>1;Id b=go(a,j);
    if(!b && extend){
       Id p=a;
       for(int i=1;i<5;i++){Id q=make();(*this)[p].to[j]=q;p=q;}
       (*this)[p].to[j]=a;b=go(a,j);
    }
    if(b && (sym&1))for(int i=0;i<3;i++){b=go(b,j);assert(b);}
    return b;
 }
 void merge(Id a,Id b){
    pending.emplace_back(a,b);
    while(!pending.empty()){
       auto [u,v]=pending.back();pending.pop_back();u=root(u);v=root(v);
       if(u==v)continue;
       if(u>v)swap(u,v);
       if(v<fence){stepmerge++; if(!deep || v<deep){ deep=v;log(u,v);} } (*this)[v].parent=u;live--;
       for(int j=0;j<2;j++){
          Id p=go(u,j),q=go(v,j);
          if(q&&!p)(*this)[u].to[j]=q;
          if(p&&q&&p!=q)pending.emplace_back(p,q);
       }
    }
 }
 void trace(const Word& w){Id p=1;for(int x:w)p=step(p,x,true);}
 void impose(const Word& w,int copies){
    int n=w.size(),i=0,k=n*copies;Id a=1,b=1;
    while(i<k){Id c=step(a,w[i%n],false);if(!c)break;a=c;i++;}
    if(i==k){if(a!=1){closures++;merge(a,1);}return;}
    while(k>i){Id c=step(b,w[(k-1)%n]^1,false);if(!c)break;b=c;--k;}
    while(i<k){a=step(a,w[i%n],true);i++;}
    merge(a,b);
 }
 void finish(){
   Id total=0;
   for(Id i=1;i<count;i++)if(root(i)==i){
     total++;
     for(int j=0;j<2;j++){Id v=go(i,j); (*this)[i].to[j]=v?v:i;}
   }
   assert(total==live);
   for(Id i=1;i<count;i++)if(root(i)==i)for(int j=0;j<2;j++){
      Id v=i;for(int k=0;k<5;k++)v=(*this)[v].to[j];assert(v==i);
   }
 }
 Id read(Id p,const Word& w)const{
   for(int i:w){int n=(i&1)?4:1;while(n-->0)p=pool[p>>bits][p&mask].to[i>>1];}
   return p;
 }
};
template<class F> void enumerate(Word& w,int len,int gen,const F& f){
  if(len==0){f(w);return;}
  for(int m=0;m<2;m++){
    w.push_back(2*gen+m);enumerate(w,len-1,gen^1,f);
    if(len>=2){w.push_back(2*gen+m);enumerate(w,len-2,gen^1,f);w.pop_back();}
    w.pop_back();
  }
}
template<class F> void sphere(int n,const F& f){
  Word w;for(int g:{0,1})enumerate(w,n,g,f);
}
