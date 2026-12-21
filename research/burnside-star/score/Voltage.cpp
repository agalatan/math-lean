// codex-2f29. Exact score-one witnesses in C5*C5.
// Read together with Voltage.md. Two-slot compression and inverse-pair
// enumeration adapted from codex-2127's FreeRadius.cpp.
#ifdef NDEBUG
#error Run with assertions enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <sys/resource.h>
using namespace std;
using P=uint64_t;
using U=uint32_t;
using V=uint32_t;
constexpr P missing=(P(1)<<60)-1;
constexpr int bits=24;
constexpr V mask=(V(1)<<bits)-1;
// Four generators, then the six wedge coordinates in lexicographic order.
using Digits=array<int,10>;
V pack(Digits d){
  V n=0;
  for(int i=9;i>=0;i--)n=5*n+(d[i]+25)%5;
  return n;
}
Digits unpack(V n){
  Digits d;
  for(int &k:d){k=n%5;n/=5;}
  return d;
}
V inv(V u){
  if(!u)return 0;
  auto a=unpack(u);
  for(int& i:a)i=-i;
  return pack(a);
}
V product(V u,V v){
  if(!u||!v)return u+v;
  auto a=unpack(u),b=unpack(v);
  int k=4;
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)
    a[k++]+=a[i]*b[j]-a[j]*b[i];
  for(int i=0;i<10;i++)a[i]+=b[i];
  return pack(a);
}
P pos(U n,int j=0,V v=0){return ((P(n)*5+j)<<bits)|v;}
U id(P p){return (p>>bits)/5;}
int slot(P p){return int((p>>bits)%5);}
V val(P p){return p&mask;}
P rot(P p,int k){return pos(id(p),(slot(p)+k)%5,val(p));}
P shift(V a,P t){
  return a==0?t:(t&~P(mask))|product(a,val(t));
}
P from(P p,P q){return shift(inv(val(p)),q);}
// first high nibble = second slot (zero if absent), 5 for overflow,
// 6 for a merged center whose slot zero now maps to first's low bits.
struct Node{P first=missing,second=missing;};
vector<Node> nodes;
vector<bool> color;
vector<array<P,4>> more;
P findp(P x){
  U n=id(x);
  P& e=nodes[n].first;
  if((e>>60)!=6)return x;
  P t=findp(e&missing);
  e=(P(6)<<60)|t;
  return shift(val(x),rot(t,slot(x)));
}
P raw(P x){
  auto& r=nodes[id(x)];
  int j=slot(x),k=r.first>>60;
  assert(k<6);
  if(!j)return r.first&missing;
  if(k==5)return more[r.second][j-1];
  return j==k?r.second:missing;
}
P across(P x){
  P p=raw(x);
  return p==missing?missing:findp(shift(val(x),p));
}
void put(P x,P y){
  assert(raw(x)==missing);
  auto& r=nodes[id(x)];
  int j=slot(x),k=r.first>>60;
  P a=from(x,y);
  if(!j){r.first=(P(k)<<60)|a;return;}
  if(!k){r.first|=P(j)<<60;r.second=a;return;}
  if(k!=5){
    array<P,4> f; f.fill(missing); f[k-1]=r.second;
    r.first=(P(5)<<60)|(r.first&missing);
    r.second=more.size();more.push_back(f);
  }
  more[r.second][j-1]=a;
}
void pairup(P x,P y){put(x,y);put(y,x);}
vector<pair<P,P>> todo;
size_t joins=0;
void glue(P x,P y){
  todo.emplace_back(x,y);
  while(!todo.empty()){
    auto [p,q]=todo.back();todo.pop_back();
    p=findp(p);q=findp(q);
    if(p==q)continue;
    if(id(p)>id(q))swap(p,q);
    assert(id(p)!=id(q)&&color[id(p)]==color[id(q)]);
    for(int j=0;j<5;j++){
      P u=rot(p,j),v=rot(q,j);
      P a=raw(u),b=raw(v);
      if(b==missing)continue;
      if(a==missing)put(u,shift(val(v),b));
      else todo.emplace_back(shift(val(u),a),shift(val(v),b));
    }
    nodes[id(q)].first=(P(6)<<60)|from(q,rot(p,5-slot(q)));
    joins++;
  }
}
int kind(char c){return c=='b'||c=='B';}
void run(string const& w,int repeats,V goal,bool verify){
  int step[120],len=0,first=0;
  while(repeats--)for(char c:w){
    int d=c=='a'||c=='b'?1:4;
    if(!len)first=kind(c);
    else if((first^(len&1))!=kind(c))d=(step[--len]+d)%5;
    if(d){assert(len<120);step[len++]=d;}
  }
  if(!len){assert(!goal);return;}
  int i=0,j=len-1;
  P l=pos(first),r=pos(first^(j&1),0,goal);
  for(;i<=j;i++){
    l=rot(l,step[i]);
    P t=across(l);
    if(t==missing)break;
    l=t;
  }
  if(verify){
    assert(i==len&&l==across(r));
    return;
  }
  if(i==len){glue(l,across(r));return;}
  for(;i<j;j--){
    r=rot(r,5-step[j]);
    P t=across(r);
    if(t==missing)break;
    r=t;
  }
  if(i==j){glue(l,r);return;}
  for(++i;i<j;++i){
    assert(nodes.size()<UINT32_MAX);
    P t=pos(nodes.size());
    nodes.emplace_back();color.push_back(first^(i&1));
    pairup(l,t);
    l=rot(t,step[i]);
  }
  if(raw(r)!=missing)glue(l,across(r));
  else pairup(l,r);
}

size_t loops=0;
void roots(string &w,int left,bool doubled,bool check){
  if(!left){
    for(int i=0,k=w.size()-1;i<=k;i++,k--){
      char c=w[k]^32;
      if(w[i]>c)return;
      if(w[i]<c){run(w,5,0,check);loops++;return;}
    }
    assert(false);
  }
  for(char c:string("abAB")){
    bool same=!w.empty()&&kind(c)==kind(w.back());
    if(same&&(doubled||c!=w.back()))continue;
    w+=c;
    roots(w,left-1,same,check);
    w.pop_back();
  }
}
void status(int i){
  rusage u{};
  getrusage(RUSAGE_SELF,&u);
  cerr<<i<<" roots="<<loops<<" nodes="<<nodes.size()<<" joins="<<joins
      <<" extra="<<more.size()<<" rss="<<u.ru_maxrss<<"\n";
}
void test(int n,bool check){
  V marks[5]={1,5,25,125,0};
  V prod=0,rev=0;
  for(int i=0;i<4;i++)prod=product(prod,marks[i]);
  marks[4]=inv(prod);
  for(int i=4;i>=0;i--)rev=product(rev,marks[i]);
  assert(rev&&product(prod,marks[4])==0);
  for(int i=0;i<5;i++){
    string w;
    for(int j=0;j<i;j++)w+="ABa";
    w+=string(i,'B')+"abA"+string(i,'b')+"B";
    for(int j=0;j<=i;j++)w+="Aba";
    run(w,1,marks[i],check);
  }
  string w;
  loops=0;
  size_t prev=1,cur=2,total=0;
  for(int i=1;i<=n;i++){
    roots(w,i,false,check);
    total+=cur;
    assert(loops==total);
    size_t next=2*(prev+cur);prev=cur;cur=next;
    status(i);
  }
}
int main(int argc,char**argv){
  assert(argc==2);
  int n=atoi(argv[1]);assert(n>0&&n<=18);
  static_assert(((P(UINT32_MAX)*5+4)<<bits)<missing);
  if(n>=15)nodes.reserve(n==15?160000000:n==16?460000000:n==17?1500000000U:4000000000U);
  nodes.resize(2);color={false,true};pairup(pos(0),pos(1));
  test(n,false);
  assert(across(pos(0))==pos(1)&&across(pos(1))==pos(0));
  size_t live=0;
  for(size_t i=0;i<nodes.size();i++)if(findp(pos(i))==pos(i)){
    live++;
    for(int j=0;j<5;j++){
      P x=pos(i,j),y=across(x);
      if(y==missing)continue;
      assert(color[i]!=color[id(y)]&&across(y)==x);
    }
  }
  assert(live+joins==nodes.size());
  cerr<<"Reciprocal graph verified, live="<<live<<"\n";
  test(n,true);
  cerr<<"Verified all class-two labels.\n";
}
