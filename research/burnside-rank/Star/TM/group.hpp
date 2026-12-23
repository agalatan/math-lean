#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <string>
#include <set>
#include <map>
#include <unordered_map>
#include <sstream>
#include <cassert>
#include <cstdint>
#include <cstdio>
using namespace std;
// Group ids g = 16 swap + 4*(image multiplicity of x - 1) + multiplicity of y - 1.
int mult[32][32],autInv[32];
int coeff(int g,int c=0){return 1+((g>>(c?0:2))&3);}
int by(int a,int b,int s){assert(0<a&&a<5&&0<b&&b<5&&0<=s&&s<=1);return 16*s+4*(a-1)+b-1;}
int recip(int a){return a*a*a%5;}
int act(int g,int c,int k){return k*coeff(g,c)%5;}
int prod(int g,int h){return mult[g][h];}
void setup(){
 for(int g=0;g<32;g++){
   for(int h=0;h<32;h++){
      int a=act(g,h>>4,coeff(h)), b=act(g,1-(h>>4),coeff(h,1));
      mult[g][h]=by(a,b,(g^h)>>4);
      if(!mult[g][h])autInv[g]=h;
   }
 }
 for(int g=0;g<32;g++){
   assert(!prod(g,autInv[g])&&!prod(autInv[g],g));
   for(int h=0;h<32;h++)for(int k=0;k<32;k++)
     assert(prod(g,prod(h,k))==prod(prod(g,h),k));
 }
}
// All monochromatic orbits use coordinates given by the total exponent
// of their color. Each stored orbit represents its entire Aut family.
// Vertex 32*i+g denotes g acting on orbit i whose own color is x.
using Ref=int64_t;
Ref aut(int g,Ref u){return (u&~31)+prod(g,u&31);}
int color(Ref v){return (v>>4)&1;}
// Color is implicit in a stored pointer. A parent has color x
// and a port neighbor has color y.
int pack(Ref v){assert(v>=0&&v<(1LL<<32));return ((v>>5)<<4)+(v&15);}
Ref unpack(int p,int c){assert(p>=0);return ((Ref(p)>>4)<<5)+16*c+(p&15);}
// The vast majority of vertices have only two neighbors. Their port
// keys are recovered from the transverse coordinate of each neighbor.
// Larger degrees use a separate five-slot table.
struct Vertex {
 int up=-1,one=-1,two=-1;
 unsigned short stab=1;
 unsigned char side=0,deg=0;
 Ref port(int k)const;
 void set(int k,Ref v);
};
static_assert(sizeof(Vertex)==16);
vector<array<int,5>> hubs;
vector<Vertex> vv;
Ref fresh(int side){
 assert(vv.size()<(1u<<27));
 int id=vv.size(); vv.emplace_back();vv[id].side=side;
 return Ref(id)<<5;
}
int side(Ref u){return act(u&31,1,vv[u>>5].side);}
Ref Vertex::port(int k)const{
 if(one<-1){int r=hubs[-2-one][k];return r<0?-1:unpack(r,1);}
 if(one>=0&&::side(unpack(one,1))==k)return unpack(one,1);
 if(two>=0&&::side(unpack(two,1))==k)return unpack(two,1);
 return -1;
}
void Vertex::set(int k,Ref v){
 assert(port(k)<0&&color(v)&&::side(v)==k);
 int q=pack(v);
 if(one==-1){one=q;return;}
 if(one>=0&&two==-1){two=q;return;}
 if(one>=0){
   array<int,5> d={-1,-1,-1,-1,-1};
   d[::side(unpack(one,1))]=one;
   d[::side(unpack(two,1))]=two;
   one=-2-int(hubs.size());hubs.push_back(d);
 }
 hubs[-2-one][k]=q;
}
Ref root(Ref u){
 int &a=vv[u>>5].up;
 if(a<0)return u;
 Ref v=root(unpack(a,0));a=pack(v);return aut(u&31,v);
}
Ref canonical(Ref u){
 u=root(u);Ref ans=u;
 for(int s=vv[u>>5].stab;s;s&=s-1)
   ans=min(ans,(u&~31)+prod(u&31,__builtin_ctz(s)));
 return ans;
}
vector<pair<Ref,Ref>> pending;
void link(Ref u,int p,Ref v){
 assert(u%32==0&&vv[u>>5].up<0&&color(v));
 Vertex &a=vv[u>>5];
 assert(side(v)==p);
 for(int set=a.stab;set;set&=set-1){
   int g=__builtin_ctz(set);
   int k=act(g,0,p);Ref e=a.port(k);
   Ref z=aut(g,v);
   if(e<0)a.set(k,z);else if(e!=z)pending.emplace_back(e,z);
 }
}
void stabilize(Ref u,int g){
 Vertex &a=vv[u>>5];
 assert(u%32==0&&g<16&&a.up<0&&a.side==act(g,1,a.side));
 if(a.stab>>g&1)return;
 int added=0,t=g;
 while(!(a.stab>>t&1)){
   for(int h=a.stab;h;h&=h-1)added|=1<<prod(__builtin_ctz(h),t);
   t=prod(g,t);
 }
 a.stab|=added;
 for(int k=0;k<5;k++)if(a.port(k)>=0)link(u,k,a.port(k));
}
void identify(Ref u,Ref v){
 pending.emplace_back(u,v);
 while(!pending.empty()){
    auto e=pending.back();pending.pop_back();u=root(e.first);v=root(e.second);
    if(u==v)continue;
    assert(color(u)==color(v)&&side(u)==side(v));
    if(vv[u>>5].up<vv[v>>5].up)swap(u,v);
    int h=prod(autInv[u%32],v%32);
    u&=~31;v&=~31;
    if(u==v){stabilize(u,h);continue;}
    Vertex &a=vv[u>>5],&b=vv[v>>5];
    b.up+=a.up;a.up=pack(v+h);
    for(int q=a.stab-1;q;q&=q-1)stabilize(v,__builtin_ctz(q));
    for(int k=0;k<5;k++)if(a.port(k)>=0)
      link(v,act(autInv[h],0,k),aut(autInv[h],a.port(k)));
 }
}
Ref cross(Ref u,int p,bool extend=false){
 int g=u%32;int k=act(autInv[g],color(u),p);
 Ref r=vv[u>>5].port(k);
 if(r>=0)return aut(g,root(r));
 if(!extend)return -1;
 // New other-color orbit, with the old coordinate as its side.
 Ref v=fresh(k)+16;
 Ref old=u&~31;
 int q=vv[old>>5].side;
 link(old,k,v);
 link(v&~31,q,old+16);
 identify(v,v);
 return root(aut(g,v));
}
void init(){
 setup();assert(fresh(0)==0);
 for(int g=1;g<16;g++)stabilize(0,g);
 link(0,0,16);identify(0,0);
}
using W=vector<int>;
void fold(const W&w,bool check=false){
 int ends[2]={};Ref u=root(0);
 for(int j=0;j<5;j++)for(int k=0;k<int(w.size());k++){
    int c=k&1;
    if(color(u)!=c)u=cross(u,ends[1-c],!check);
    assert(u>=0&&color(u)==c&&side(u)==ends[1-c]);
    ends[c]=(ends[c]+w[k])%5;
 }
 if(check)assert(canonical(u)==canonical(16*color(u)));else identify(u,16*color(u));
}
void inputs(int n,bool check=false){
 for(int i=0;i<1<<(2*max(n-2,0));i++){
   W w(n,1);
   for(int j=2;j<n;j++)w[j]=1+((i>>(2*(j-2)))&3);
   if(!check&&n>=2){
     W v(n);for(int j=0;j<n;j++)v[j]=w[n-1-j]*recip(w[n-1-(j&1)])%5;
     if(v<w) continue;
   }
   fold(w,check);
 }
}
int multiplicity(const Vertex&a){return 32/__builtin_popcount(a.stab);}
int audit(){
 int64_t vertices=0,ports=0;
 int n=0,br=0;
 for(int i=0;i<int(vv.size());i++)if(vv[i].up<0){
   auto &a=vv[i];
   n++;int m=multiplicity(a);vertices+=m;int d=0;
   for(int k=0;k<5;k++)if(a.port(k)>=0){
     d++;ports+=m;
     Ref u=Ref(i)*32;
     Ref v=cross(u,k);
     assert(color(v)&&side(v)==k);
     assert(cross(v,a.side)>=0&&canonical(cross(v,a.side))==u);
     for(int s=a.stab-1;s;s&=s-1){
       int g=__builtin_ctz(s);
       assert(canonical(cross(u,act(g,0,k)))==canonical(aut(g,v)));
     }
   }
   assert(d>=1);a.deg=d;br+=(d>2);
 }
 cout<<" raw "<<vv.size()<<" compressed "<<n<<" branch "<<br<<" rank "<<(1+ports/2-vertices)<<endl;
 assert(!(ports%2)); return 1+ports/2-vertices;
}
