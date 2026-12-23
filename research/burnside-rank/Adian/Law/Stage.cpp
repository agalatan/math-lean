// Cover test for Three.md, adapted from OrbitFold.hpp by codex-2127.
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
W act(const W&w,int g){
 W z=w;
 for(auto&u:z){
    int d=(g&2)&&!u.c ? 5-u.d:u.d;
    u.d=(d*(1<<(g/4)))%5;u.c^=(g&1);
 }
 return z;
}
W mid(const W&w,const W&v){return times(power(times(w,inv(v)),2),w);}
W marker(int sign){
 W p;
 for(char c:string("xYxyXYXXyXXYXXyXYxyxY"))
    append(p,c=='y'||c=='Y',c=='x'||c=='y'?1:4);
 assert(p.size()==18);
 W w=mid(p,act(p,8));assert(w.size()==86);
 for(int j:{1,2,4}){
    W u=act(w,j);
    w=mid(w,(sign&j)?inv(u):u);
 }
 return w;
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
void marks(int sign,const W&t,bool extend){
 for(int g=0;g<16;g++){
    int h=g&sign,delta=1;
    for(int j:{1,2,4})if(h&j)delta=5-delta;
    W w=act(t,g);
    for(int i=0;i<5;i++)readPath(w,1,i,(i+delta)%5,extend);
 }
}
int main(int argc,char**argv){
 assert(argc==3);
 int n=atoi(argv[1]);assert(n>0&&n<=9);
 int sign=atoi(argv[2]);assert(0<=sign&&sign<8);
 W t=marker(sign);
 assert(t.size()<=10750);
 if(n==8)graph.reserve(15500000);
 for(auto &b:base){b[0]=fresh();b[1]=cross(b[0],true);}
 laws(n,true);marks(sign,t,true);audit();
 laws(n,false);marks(sign,t,false);
 cout<<"radius "<<n<<" sign "<<sign<<" marker "<<t.size()<<" allocated cycles "<<graph.size()<<" verified all five starting points"<<endl;
}
