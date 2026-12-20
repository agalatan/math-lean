// c++ -O3 -std=c++17 Audit.cpp -o audit && ./audit
// Compare all literal cyclic overlap replacements (including equality) against
// the bit-parallel generator. The only initial orientation is J as written.
#include <unordered_set>
#include <deque>
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <algorithm>
#include <set>
#include <cstdint>
#include <cassert>
#include <iostream>
#include <string>

using namespace std;
using Bits = unsigned __int128;
using I = uint64_t;
const string J="aabAABaBBabAbbABababABABaBabAbABabbabABBAB";

string inv(string s){reverse(s.begin(),s.end());for(char& x:s)x^=32;return s;}
string rot(const string& s,int i){return s.substr(i)+s.substr(0,i);}
string cyclic(const string& s){
 string t;t.reserve(s.size());
 for(char x:s) if(!t.empty()&&t.back()==(x^32))t.pop_back();else t.push_back(x);
 size_t j=0;while(2*j<t.size()&&t[j]==(t[t.size()-j-1]^32))++j;
 return t.substr(j,t.size()-2*j);
}
struct Move {int i,k;string r;};
string step(const string& s,const Move& m){
 string p=m.r+m.r+m.r+m.r+m.r,t=rot(s,m.i);
 assert(p.compare(0,m.k,t,0,m.k)==0 && m.k*2>=int(p.size()));
 return cyclic(inv(p.substr(m.k))+t.substr(m.k));
}
int bottom(Bits z){return I(z)?__builtin_ctzll(I(z)):64+__builtin_ctzll(I(z>>64));}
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
 for(int m=1;5*m<=2*n;++m)for(int i=0;i<n;++i){
   int k=m;
   while(k<min(n,5*m)&&d[i+k]==d[i+k-m])++k;
   for(int j=(5*m+1)/2;j<=k;++j)out.insert(least(step(s,{i,j,d.substr(i,m)})));
 }
 return out;
}
set<string> optimized(Bits a,Bits b,int n){
 if(!n)return {};
 Bits mask=low(n);
 auto shift=[&](Bits v,int m){return (v>>m)|((v<<(n-m))&mask);};
 set<string> actual;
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
   actual.insert(least(spelling(aa,bb,nn)));
  }
 }
 return actual;
}
struct Counter {
 I n=0, edges=0, ties=0, noShorter=0, dead=0;
 int shortestInput=100, shortestChild=100;
 set<string> audit(const string& s){
   int len=s.size();
   assert(len<=92 && cyclic(s)==s);
   Bits a=0,b=0;
   for(int i=len-1;i>=0;--i){a=(a<<1)|(s[i]&1); b=(b<<1)|((s[i]>>5)&1);}
   auto all=naive(s);
   assert(all==optimized(a,b,len));
   ++n;edges+=all.size();
   shortestInput=min(shortestInput,len);
   bool shorter=false;
   for(const auto& t:all){
     assert(t.size()<=s.size());
     if(t.size()==s.size()) ++ties;
     else shorter=true;
     shortestChild=min(shortestChild,int(t.size()));
   }
   noShorter+=!shorter;
   dead+=all.empty();
   return all;
 }
 void print(const string& label){
  cout<<label<<" states "<<n<<" children "<<edges<<" ties "<<ties<<" noShorter "<<noShorter
      <<" dead "<<dead<<" shortestInput "<<shortestInput<<" shortestChild "<<shortestChild<<endl;
 }
};
Counter initial, graph;
deque<string> todo;
unordered_set<string> visited;
void enqueue(const string& s) {
  if(visited.insert(s).second)todo.push_back(s);
}
void visit(const string& r,int n){
 if(int(r.size())<n){
  for(char c:string("abAB"))if(r.empty()||c!=(r.back()^32))visit(r+c,n);
  return;
 }
 string s=cyclic(r+r+r+r+r+J);
 initial.audit(s);
 if(n<=5)enqueue(least(s));
}
int main(){
 for(int n=1;n<=10;++n){
  visit("",n);
  initial.print("initial through "+to_string(n));
  if(n==5){
    cout<<"distinct starting rotations "<<visited.size()<<endl;
    while(!todo.empty()){
      string t=todo.front();todo.pop_front();
      for(const auto& s:graph.audit(t))enqueue(s);
    }
    assert(graph.n==visited.size());
    graph.print("reachable through 5");
  }
 }
 assert(initial.n==118096);
}
