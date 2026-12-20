// Fixed J2, two signed roots through eight, then overlaps longer than two periods.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <iostream>
#include <chrono>
#include <string>
#include <vector>
#include <cassert>
#include <algorithm>
#include <cstdint>
using namespace std;
using B=unsigned __int128;
using I=uint64_t;
struct W{B a,b;int n;};
struct M{int i,p,k;};
const string J="aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
string inv(string s){reverse(s.begin(),s.end());for(char& x:s)x^=32;return s;}
string rot(const string& s,int i){return s.substr(i)+s.substr(0,i);}
string cyclic(const string& s){
 string t;t.reserve(s.size());
 for(char x:s) if(!t.empty()&&t.back()==(x^32))t.pop_back();else t.push_back(x);
 size_t j=0;while(2*j<t.size()&&t[j]==(t[t.size()-j-1]^32))++j;
 return t.substr(j,t.size()-2*j);
}
W encode(const string&s){B a=0,b=0;for(int i=int(s.size())-1;i>=0;--i){a=(a<<1)|(s[i]&1);b=(b<<1)|((s[i]>>5)&1);}return {a,b,int(s.size())};}
string spell(W w){string s;for(int i=0;i<w.n;++i)s+="BAba"[int((w.a>>i)&1)+2*int((w.b>>i)&1)];return s;}
string fifth(const string&s){return s+s+s+s+s;}
int bottom(B z){return I(z)?__builtin_ctzll(I(z)):64+__builtin_ctzll(I(z>>64));}
B low(int n){return (B(1)<<n)-1;}
I rev(I x){
#ifdef __clang__
 return __builtin_bitreverse64(x);
#else
 x=__builtin_bswap64(x);
 for(I d:{1,2,4}){I mask=~I(0)/((I(1)<<d)+1);x=((x&mask)<<d)|((x>>d)&mask);}
 return x;
#endif
}

struct Prepared {W w; I ia,ib; string root;};
vector<Prepared> lefts,rights;
string reduce(const string&s){string t;for(char x:s)if(!t.empty()&&t.back()==(x^32))t.pop_back();else t.push_back(x);return t;}
void collect(string u,int n){
 if(n){for(char c:string("abAB"))if(u.empty()||c!=(u.back()^32))collect(u+c,n-1);return;}
 W l=encode(reduce(fifth(u))),r=encode(reduce(fifth(u)+J));
 lefts.push_back({l,rev(I(l.a))>>(64-l.n),rev(I(l.b))>>(64-l.n),u});
 rights.push_back({r,I(rev(I(r.a>>(r.n>64?r.n-64:0)))>>(r.n<64?64-r.n:0)),I(rev(I(r.b>>(r.n>64?r.n-64:0)))>>(r.n<64?64-r.n:0)),u});
}
W join(const Prepared& L,const Prepared& R){
 auto x=L.w,y=R.w;
 int m=x.n,n=y.n;
 assert(m<=40&&n<=82);
 I limit=I(1)<<min(m,n);
 int i=__builtin_ctzll((L.ia^I(y.a))|(~L.ib^I(y.b))|limit);
 int j=__builtin_ctzll((R.ia^I(x.a))|(~R.ib^I(x.b))|(limit>>i));
 int a=m-i-j,b=n-i-j;
 B A=((x.a>>j)&low(a))|(((y.a>>i)&low(b))<<a);
 B D=((x.b>>j)&low(a))|(((y.b>>i)&low(b))<<a);
 int len=a+b;
 if((!a||!b)&&len>=2){
   int d=len/2;
   I bad=(I(A)^(rev(A>>(len-d))>>(64-d)))|(~I(D)^(rev(D>>(len-d))>>(64-d)));
   int k=__builtin_ctzll(bad|(I(1)<<d));
   len-=2*k;A=(A>>k)&low(len);D=(D>>k)&low(len);
 }
 return {A,D,len};
}
string root,initial;
I total=0,nodes[8],edges[8],ties[8],growth[8],full[8],width[8];
int best=200;
M path[256];
void improve(W w,int depth){
 best=w.n;
 string s=initial;
 cout<<"best "<<best<<" root "<<root<<" start "<<s<<endl;
 for(int j=0;j<depth;j++){
   auto mv=path[j];
   auto t=rot(s,mv.i),p=fifth(t.substr(0,mv.p));
   assert(2*mv.p<mv.k && t.substr(0,mv.k)==p.substr(0,mv.k));
   s=cyclic(inv(p.substr(mv.k))+t.substr(mv.k));
   cout<<"rotate "<<mv.i<<" root "<<t.substr(0,mv.p)<<" overlap "<<mv.k<<" to "<<s<<endl;
 }
 assert(spell(w)==s);
}

struct State {W w; int parent; M mv; int next;};
constexpr int limit=96;
constexpr int cap=124;
constexpr int SX=8192;
struct Tag{I a,b,c,d;unsigned generation;};
Tag table[SX];
State pending[SX];
int last,heads[128],minimum;
I expanded,arcs,rising,neutral,bounded,longest,generated,omitted;
int maxdepth;
void queueState(const W& w,int parent,M mv) {
 if(w.n<best){
  vector<M> trace;
  if(parent>=0)trace.push_back(mv);
  for(int j=parent;j>0;j=pending[j].parent)trace.push_back(pending[j].mv);
  reverse_copy(trace.begin(),trace.end(),path);improve(w,trace.size());
 }
 B a=w.a,b=w.b;
 int n=w.n;
 auto shift=[&](B x,int d){return (x>>d)|((x<<(n-d))&low(n));};
 // Rotation normalization for common J2 fragments, to avoid cycling.
 B h=a&b&(a>>1)&(b>>1)&~(a>>2)&(b>>2)&(a>>3)&~(b>>3)&~(a>>4)&~(b>>4)&(a>>5)&~(b>>5);
 int i=h?bottom(h):0;
 B u=shift(a,i),v=shift(b,i);
 I x=u,y=v,p=I(u>>64)|(I(n&15)<<60),q=I(v>>64)|(I(n>>4)<<60);
 I z=x*0x9E3779B97F4A7C15ULL^y*0xD6E8FEB86659FD93ULL^p*0x243F6A8885A308D3ULL^q;
 z^=z>>23;z*=0xC2B2AE3D27D4EB4FULL;z^=z>>34;
 for(unsigned j=z&(SX-1);;j=(j+1)&(SX-1)){
   auto&slot=table[j];
   if(slot.generation!=total){
    slot={x,y,p,q,unsigned(total)};
    break;
   }
   if(slot.a==x&&slot.b==y&&slot.c==p&&slot.d==q)return;
 }
 assert(last<SX-1);++generated;
 pending[last]={w,parent,mv,heads[n]};heads[n]=last++;
 minimum=min(minimum,n);
}
void expand(int cur){
 auto w=pending[cur].w;
 int n=w.n;

 auto mask=low(n);B a=w.a,b=w.b;
 auto shift=[&](B x,int d){return (x>>d)|((x<<(n-d))&mask);};

 for(int m=1;m<=8 && 2*m<n;++m){
  B eq=mask^((a^shift(a,m))|(b^shift(b,m)));
  B z=eq;
  int req=m+1;
  for(int d=1;d<req && z;d*=2)z&=shift(z,min(d,req-d));
  B begin=eq==mask?B(1):z&~shift(eq,n-1);
  while(begin){
   int i=bottom(begin);begin&=begin-1;
   B stop=mask^shift(eq,i);
   int k=min({n,5*m,stop?m+bottom(stop):n});
   int l=5*m-k, nn=n-k+l;

   if(nn>cap){++omitted;continue;}
   B A=shift(a,i),C=shift(b,i);
   auto suffix=[&](I x){B t=rev(x)>>(64-m);return (t|(t<<m)|(t<<(2*m)))&low(l);};
   B aa=((A>>k)<<l)|suffix(A),bb=((C>>k)<<l)|suffix(~C);
   if((!l||k==n)&&nn>=2){
      int d=nn/2;
      I bad=(I(aa)^(rev(aa>>(nn-d))>>(64-d)))|(~I(bb)^(rev(bb>>(nn-d))>>(64-d)));
      int j=__builtin_ctzll(bad|(I(1)<<d));
      nn-=2*j;aa=(aa>>j)&low(nn);bb=(bb>>j)&low(nn);
   }

   ++arcs;rising+=nn>n;neutral+=nn==n;
   queueState({aa,bb,nn},cur,{i,m,k});
  }
 }
}

I high=0;
void visit(const Prepared& L,const Prepared& R){
 ++total;
 root=L.root+" "+R.root;
 W w=join(L,R);
 high+=w.n>60;
 initial=spell(w);
 assert(cyclic(fifth(L.root)+fifth(R.root)+J)==initial);
 fill_n(heads,128,-1);minimum=128;last=0;
 queueState(w,-1,{});
 for(int j=0;j<limit;++j){
  while(minimum<128&&heads[minimum]<0)++minimum;
  if(minimum==128)break;
  int i=heads[minimum];heads[minimum]=pending[i].next;
  ++expanded;expand(i);
 }
 longest=max(longest,I(last));
 while(minimum<128&&heads[minimum]<0)++minimum;
 if(minimum<128)++bounded;
}

int main(){
 auto start=chrono::steady_clock::now();
 string p=inv(J.substr(J.size()-2)),q=inv(J.substr(0,2));
 for(int d=1;d<=8;d++)collect("",d);
 for(const auto& l:lefts){
   if(spell(l.w).substr(0,2)!=p)continue;
   for(const auto& r:rights){
    if(r.root.size()<2||r.root.substr(r.root.size()-2)!=q)continue;
    visit(l,r);
   }
 }
 cout<<"paired "<<total<<" over60 "<<high<<" minimum "<<best<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 cout<<"expanded "<<expanded<<" arcs "<<arcs<<" rising "<<rising<<" ties "<<neutral<<" generated "<<generated<<" bounded "<<bounded<<" largest "<<longest<<" omitted "<<omitted<<endl;
}
