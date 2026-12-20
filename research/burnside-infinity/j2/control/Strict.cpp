// Strict cyclic reductions after one fifth power to the left of the fixed J1.
// c++ -std=c++17 -O3 Strict.cpp -o strict && ./strict
// Optional brute-force comparison of all child sets through length five:
// c++ -std=c++17 -O3 -DAUDIT Strict.cpp -o audit && ./audit 5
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
struct Move {int i,k;string r;};
string step(const string& s,const Move& m){
 string p=m.r+m.r+m.r+m.r+m.r,t=rot(s,m.i);
 assert(p.compare(0,m.k,t,0,m.k)==0 && m.k*2>p.size());
 return cyclic(inv(p.substr(m.k))+t.substr(m.k));
}
int bottom(Bits z){return I(z)?__builtin_ctzll(I(z)):64+__builtin_ctzll(I(z>>64));}
I nodes=0,edges=0,total=0;

int minimum=93;
vector<Move> path;
string root,initial;
int offset;
auto start=chrono::steady_clock::now();
void printWinner(){
 string t=initial;
 cout<<"minimum "<<minimum<<" offset "<<offset<<" root "<<root<<" initial "<<t<<" length "<<t.size()<<endl;
 for(auto& m:path){
  m.r=rot(t,m.i).substr(0,m.r.size());t=step(t,m);
  cout<<"rotate "<<m.i<<" p "<<m.r<<" k "<<m.k<<" -> "<<t<<" length "<<t.size()<<endl;
 }
 assert(t.size()==minimum);
}
struct Entry {I u,v,w;};
Entry* slots;
I stored=0;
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
#ifdef AUDIT
string spelling(Bits a,Bits b,int n){
 string s;
 for(int i=0;i<n;++i)s+="BAba"[int((a>>i)&1)+2*int((b>>i)&1)];
 return s;
}
string least(string s){
 int n=s.size();
 if(!n)return s;
 string t=s+s;
 int i=0,j=1,k=0;
 while(i<n&&j<n&&k<n){
   if(t[i+k]==t[j+k]){++k;continue;}
   if(t[i+k]<t[j+k]){ j+=k+1;if(j==i)++j; }
   else{i+=k+1;if(i==j)++i;}
   k=0;
 }
 return rot(s,min(i,j));
}
set<string> naive(const string& s){
 set<string> out;
 int n=s.size();
 string d=s+s;
 for(int m=1;5*m<2*n;++m)for(int i=0;i<n;++i){
   int k=m;
   while(k<min(n,5*m)&&d[i+k]==d[i+k-m])++k;
   for(int j=5*m/2+1;j<=k;++j)out.insert(least(step(s,{i,j,d.substr(i,m)})));
 }
 return out;
}
#endif
int dfs(Bits a,Bits b,int n,int level){
 if(n<minimum){minimum=n;printWinner();}
 if(!n)return 0;
 Bits mask=low(n);
 auto shift=[&](Bits v,int m){return (v>>m)|((v<<(n-m))&mask);};
 // Anchor the circular word, when possible, at aabAAB.
 Bits anchor=a&b&(a>>1)&(b>>1)&~(a>>2)&(b>>2)&(a>>3)&~(b>>3)&(a>>4)&~(b>>4)&~(a>>5)&~(b>>5);
 int h0=anchor?bottom(anchor):0;
 Bits x=shift(a,h0),y=shift(b,h0);
 I u=x,v=y,z=I(x>>64)|(I(y>>64)<<28)|(I(n)<<56);
 I h=((u*0xab52df2a15fa00a5ULL+v)*0x9E3779B97F4A7C15ULL+z);
 h^=h>>23;h*=0xC2B2AE3D27D4EB4FULL;h^=h>>34;
 auto& slot=slots[h&((1<<22)-1)];
 if(slot.u==u&&slot.v==v&&slot.w==z)return n;
 ++nodes;
#ifdef AUDIT
 set<string> actual;
#endif
 for(int m=1;5*m<2*n;++m){
  Bits eq=mask^((a^shift(a,m))|(b^shift(b,m)));
  int req=5*m/2+1-m;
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
#ifdef AUDIT
   actual.insert(least(spelling(aa,bb,nn)));
#endif
   path.push_back({i,k,string(m,'a')});
#ifndef STARTS_ONLY
   dfs(aa,bb,nn,level+1);
#endif
   path.pop_back();
  }
 }
#ifdef AUDIT
 assert(actual==naive(spelling(a,b,n)));
#endif
 if(level){slot={u,v,z};++stored;}
 return n;
}
int dfs(const string& s,int l){
 Bits a=0,b=0;
 for(int i=s.size()-1;i>=0;--i){a=(a<<1)|(s[i]&1);b=(b<<1)|((s[i]>>5)&1);}
 return dfs(a,b,s.size(),l);
}
int limit=10,rotations=1;
void visit(const string& r,int n){
 if(r.size()<n){
  for(char c:string("abAB"))if(r.empty()||c!=(r.back()^32))visit(r+c,n);
  return;
 }
 root=r;
 string p=r+r+r+r+r;
 for(offset=0;offset<rotations;++offset){
  initial=cyclic(p+rot(J,offset));
  dfs(initial,0);
  ++total;
 }
}
int main(int argc,char** argv){
 slots=new Entry[1<<22]();
 if(argc>1)limit=atoi(argv[1]);
 if(argc>2)rotations=atoi(argv[2]);
 assert(limit<=10&&rotations<=42);
 for(int n=1;n<=limit;++n){
  visit("",n);
  cerr<<n<<" inputs "<<total<<" nodes "<<nodes<<" edges "<<edges<<" cache "<<stored<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"minimum "<<minimum<<" total "<<total<<endl;
}
