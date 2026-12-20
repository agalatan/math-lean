// All cyclic overlaps at or above 2.5 after one prefix.
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <algorithm>
#include <set>
#include <cstdint>
#include <cstdlib>
#include <cassert>
#include <iostream>
#include <string>

#include <vector>
#include <chrono>
using namespace std;
using Bits = unsigned __int128;
using I = uint64_t;
const string J="aabAABaBBabAbbABababABABaBabAbABabbabABBAB";

string inv(string s){reverse(s.begin(),s.end());for(char& x:s)x^=32;return s;}
string rot(const string& s,int i){return s.substr(i)+s.substr(0,i);}
string cyclic(const string& s){
 string t;t.reserve(s.size());
 for(char x:s) if(!t.empty()&&t.back()==(x^32))t.pop_back();else t.push_back(x);
 int j=0;while(2*j<t.size()&&t[j]==(t[t.size()-j-1]^32))++j;
 return t.substr(j,t.size()-2*j);
}
int bottom(Bits z){return I(z)?__builtin_ctzll(I(z)):64+__builtin_ctzll(I(z>>64));}
I nodes=0,edges=0,total=0;

Bits low(int n){return (Bits(1)<<n)-1;}
I reverse64(I x){
#ifdef __clang__
 return __builtin_bitreverse64(x);
#else
 x=__builtin_bswap64(x);
 for(I d:{1,2,4}){I mask=~I(0)/((I(1)<<d)+1);x=((x&mask)<<d)|((x>>d)&mask);}
 return x;
#endif
}

// Exhaustive branching at >= half. Uses a cache whose current generation
// cannot be evicted until all queued words for this root are expanded.
struct Entry{I u,v,z;unsigned gen;};
constexpr unsigned Size=1<<22;
Entry *slots;
vector<unsigned> pending;
unsigned generation=0,largest=0;
long long ties=0;
string root;
int minimum=93; bool shorter=false;
void put(Bits a,Bits b,int n) {
 if(n<minimum) {
   minimum=n;
 }
 if(n<42){shorter=true;return;}
 Bits mask=low(n);
 auto shift=[&](Bits v,int m){return (v>>m)|((v<<(n-m))&mask);};
 // Prefer the anchor ABABaBab on the circle. An arbitrary anchor only
 // causes duplicate work, since the table stores every bit of the word.
 Bits d=a|(a<<n),e=b|(b<<n);
 Bits pair=d&~e&~(d>>1)&~(e>>1);
 Bits anchor=pair&(pair>>2)&(d>>4)&(e>>4)&~(d>>5)&~(e>>5)&(d>>6)&(e>>6)&~(d>>7)&(e>>7)&mask;
 if(!anchor)anchor=d&e&(d>>1)&(e>>1)&~(d>>2)&(e>>2)&(d>>3)&~(e>>3)&(d>>4)&~(e>>4)&~(d>>5)&~(e>>5)&mask;
 int h0=anchor?bottom(anchor):0;
 Bits x=shift(a,h0),y=shift(b,h0);
 I u=x,v=y,z=I(x>>64)|(I(y>>64)<<28)|(I(n)<<56);
 I h=((u*0xab52df2a15fa00a5ULL+v)*0x9E3779B97F4A7C15ULL+z);
 h^=h>>23;h*=0xC2B2AE3D27D4EB4FULL;h^=h>>34;

 unsigned pos=h&(Size-1);
 for(;;pos=(pos+1)&(Size-1)){
   auto& e=slots[pos];
   if(e.u==u&&e.v==v&&e.z==z)return;
   if(e.gen==generation)continue;
   e={u,v,z,generation};
   pending.push_back(pos);
   assert(pending.size()<Size*9/10);
   return;
 }
}
void expand(const Entry& e){
 int n=e.z>>56;
 Bits a=Bits(e.u)|((Bits(e.z)&low(28))<<64);
 Bits b=Bits(e.v)|((Bits(e.z>>28)&low(28))<<64);
 Bits mask=low(n);
 auto shift=[&](Bits v,int m){return (v>>m)|((v<<(n-m))&mask);};
 for(int m=1;5*m<=2*n;++m){
  Bits eq=mask^((a^shift(a,m))|(b^shift(b,m)));
  int req=(5*m+1)/2-m;
  Bits z=eq;
  for(int d=1;d<req && z;d*=2)z&=shift(z,min(d,req-d));
  if(!z)continue;
  Bits begin=eq==mask?Bits(1):z&~shift(eq,n-1);
  while(begin){
   int i=bottom(begin);begin&=begin-1;
   Bits stop=mask^shift(eq,i);
   int k=min({n,5*m,stop?m+bottom(stop):n});
   int r=5*m-k, nn=n-k+r;
   Bits A=shift(a,i),B=shift(b,i);
   // The complement is the length-r suffix of five repetitions.
   // Its inverse is the length-r prefix of repetitions of the inverse root.
   auto suffix=[&](I X){
      Bits g=reverse64(X)>>(64-m);
      return (g|(g<<m)|(g<<(2*m)))&low(r);
   };
   Bits aa=((A>>k)<<r)|suffix(A);
   Bits bb=((B>>k)<<r)|suffix(~B);
   // At a maximal overlap cancellation at the joins requires an empty arc.
   if((r==0||k==n)&&nn>=2){
      int d=nn/2;
      I bad=(I(aa)^reverse64(aa>>(nn-d))>>(64-d))|(~I(bb)^reverse64(bb>>(nn-d))>>(64-d));
      int p=__builtin_ctzll(bad|(I(1)<<d));
      nn-=2*p;aa=(aa>>p)&low(nn);bb=(bb>>p)&low(nn);
   }

   ++edges;
   if(n==nn)++ties;
   assert(nn<=n);
   put(aa,bb,nn);
  }
 }
}
unsigned shard=0,shards=1;
int upto=10;
void visit(const string& r,int left){
 if(left){
   for(char c:string("abAB"))if(r.empty()||c!=(r.back()^32))visit(r+c,left-1);
   return;
 }
 if((total++%shards)!=shard)return;
 ++generation;pending.clear();root=r;shorter=false;
 string s=cyclic(r+r+r+r+r+J);
 Bits a=0,b=0;
 for(int i=s.size()-1;i>=0;--i){a=(a<<1)|(s[i]&1);b=(b<<1)|((s[i]>>5)&1);}
 put(a,b,s.size());
 for(size_t j=0;!shorter && j<pending.size();++j){++nodes;expand(slots[pending[j]]);}
 if(shorter){
   cout<<"hit "<<root<<endl;
   for(auto i:pending)slots[i]={}; // do not cache an unfinished search
 }
 largest=max(largest,unsigned(pending.size()));
}
int main(int argc,char**argv){
 if(argc>1)upto=atoi(argv[1]);
 if(argc>3){shard=atoi(argv[2]);shards=atoi(argv[3]);}
 assert(shard<shards && upto<=10);
 slots=new Entry[Size]();
 for(int k=1;k<=upto;k++){
   visit("",k);
   cout<<"through "<<k<<" shard "<<shard<<"/"<<shards<<" roots "<<generation<<" expansions "<<nodes<<" edges "<<edges<<" ties "<<ties<<" largest "<<largest<<" minimum "<<minimum<<endl;
 }
}
