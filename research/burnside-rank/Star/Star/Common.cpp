// Cover test for Common.md, adapted from Law/Stage.cpp and OrbitFold.hpp by codex-2127.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <cassert>
#include <utility>
#include <cstdlib>
#include <vector>
#include <array>
#include <iostream>
#include <string>
#include <algorithm>
using namespace std;
struct L {int c,d;};
using W=vector<L>;
void append(W& v,int c,int d) {
 if(!v.empty() && v.back().c==c){d=(v.back().d+d)%5;v.pop_back();}
 if(d)v.push_back({c,d});
}
W times(W a,const W&b){for(auto z:b)append(a,z.c,z.d);return a;}
W inv(const W&a){W b;for(auto i=a.rbegin();i!=a.rend();i++)b.push_back({i->c,5-i->d});return b;}
W power(const W&a,int k){if(k<0)return power(inv(a),-k);W b;while(k--)b=times(std::move(b),a);return b;}

W flip(W w){for(auto&a:w)if(a.c==1)a.d=5-a.d;return w;}
array<W,5> v;
W marker(int sign){
 W x{{0,1}}, y{{1,1}};
 W C=times(times(inv(x),y),x), L=times(times(x,y),inv(x));
 for(int i=0;i<5;i++){
    W w=times(power(C,1-i),power(y,-i));
    v[i]=times(times(times(w,L),power(y,i-1)),power(C,i));
 }
 for(int i=0;i<5;i++)assert(times(flip(v[i]),v[(6-i)%5]).empty());

 W a=times(v[0],v[1]), b=v[3];
 W f=times(power(a,2),v[0]),g=times(times(power(a,-2),v[2]),power(b,3));
 array<W,4> marks{a,b,f,g};
 auto readMark=[&](string w,bool reflect=false){
   W out;
   string keys="abfgABFG";
   for(char c:w){
     size_t j=keys.find(c);assert(j<8);
     W z=marks[j%4];
     if((j>=4) != (reflect&&j%4<2))z=inv(z);
     out=times(std::move(out),z);
   }
   return out;
 };
 string w="FafFafaGagFAfFAfGAgA";
 auto mid=[](const W&u,const W&v){return times(power(times(u,inv(v)),2),u);};
 W plus=times(readMark("FGfg"),inv(mid(readMark(w),readMark(w,true))));
 W minus=mid(readMark("Fbf"),inv(readMark("AbAbbGAgbbAbA")));
 W t=times(plus,minus);
 assert(plus.size()==1021&&minus.size()==373&&t.size()==1393);
 return sign==0?t:(sign==1?plus:minus);
}
struct Node {int up=-1;array<int,5> links{-1,-1,-1,-1,-1};};
vector<Node> graph;
int fresh(){assert(graph.size()<250000000);graph.emplace_back();return int(graph.size()-1)*5;}
int rot(int p,int d){return p-p%5+(p%5+d)%5;}
int root(int p){
 int& u=graph[p/5].up;
 if(u<0)return p;
 u=root(u);return rot(u,p%5);
}
int cross(int p,bool extend){
 int q=graph[p/5].links[p%5];
 if(q<0){
   assert(extend);q=fresh();
   graph[p/5].links[p%5]=q;graph[q/5].links[0]=p;
 }
 return root(q);
}
void glue(int p,int q){
 vector<pair<int,int>> todo{{p,q}};
 while(!todo.empty()){
    auto e=todo.back();todo.pop_back();p=root(e.first);q=root(e.second);
    if(p==q)continue;
    assert(p/5!=q/5);
    if(graph[p/5].up>graph[q/5].up)swap(p,q);
    auto& a=graph[p/5];auto& b=graph[q/5];
    int d=(5+p%5-q%5)%5;
    a.up+=b.up;b.up=p-p%5+d;
    for(int k=0;k<5;k++){
       int& v=a.links[(k+d)%5];int w=b.links[k];
       if(v<0)v=w;else if(w>=0)todo.emplace_back(v,w);
    }
 }
}
array<array<int,2>,5> base;
void audit(){
 for(int i=0;i<int(graph.size());i++)if(graph[i].up<0){
    for(int k=0;k<5;k++)if(graph[i].links[k]>=0)
       assert(cross(cross(5*i+k,false),false)==5*i+k);
 }
 for(int i=0;i<5;i++){
    assert(cross(root(base[i][0]),false)==root(base[i][1]));
    for(int j=0;j<i;j++)assert(root(base[i][0])!=root(base[j][0]));
 }
}
void readPath(const W&w,int count,int i,int j,bool extend){
 int c=0,p=root(base[i][c]);
 while(count--)for(auto a:w){
   if(a.c!=c)p=cross(p,extend);
   c=a.c;p=rot(p,a.d);
 }
 int q=root(base[j][c]);
 if(extend)glue(p,q);
 else assert(p==q);
}
void laws(int n,bool extend){
 for(int len=1;len<=n;len++){
   W w(len);
   for(int a=0;a<(1<<(2*len));a++){
      for(int c=0;c<2;c++){
         for(int k=0;k<len;k++)w[k]={c^(k&1),1+((a>>(2*k))&3)};
         for(int i=0;i<5;i++)readPath(w,5,i,i,extend);
      }
   }
 }
}

void marks(const vector<int>&triple,const W&t,int sign,bool extend){
 for(int j:triple)readPath(v[j],1,0,0,extend);
 for(int i=0;i<5;i++){
   readPath(t,1,i,(i+1)%5,extend);
   if(sign)readPath(flip(t),1,i,(i+(sign==1?1:4))%5,extend);
 }
}
int main(int argc,char**argv){
 assert(argc==2);
 int n=atoi(argv[1]);assert(n>0&&n<=9);

 if(n==8)graph.reserve(15500000);
 for(int sign=0;sign<3;sign++)for(auto triple:{vector<int>{2,3,4},vector<int>{0,3,1}}){
   W t=marker(sign);graph.clear();
   for(auto &b:base){b[0]=fresh();b[1]=cross(b[0],true);}
   laws(n,true);marks(triple,t,sign,true);audit();
   laws(n,false);marks(triple,t,sign,false);
   cout<<"radius "<<n<<" marker "<<t.size()<<" triple ";
   for(int j:triple)cout<<j;
   cout<<" allocated cycles "<<graph.size()<<" verified all five starting points"<<endl;
 }
}
