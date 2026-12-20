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
I edges=0,growth=0,ties=0,whole=0,pairs=0,over60=0,branches=0;
int best=200; I lengths[123]; I back=0;
void test(const Prepared& L,const Prepared& R){
 W w=join(L,R);
 int n=w.n;
 if((pairs++&65535)==0||n<best){
  string check=cyclic(fifth(L.root)+fifth(R.root)+J);
  assert(check==spell(w));
 }
 if(n<best){best=n;cout<<"minimum "<<n<<" s "<<L.root<<" r "<<R.root<<" initial "<<spell(w)<<endl;}
 over60+=n>60; lengths[n]++;
 auto mask=low(n);B a=w.a,b=w.b;
 auto shift=[&](B x,int d){return (x>>d)|((x<<(n-d))&mask);};
 I deg=0;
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

   ++deg;ties+=nn==n;growth+=nn>n;whole+=!l;
   if(nn>=best && l && k<n)continue;
   assert(nn<128);
   B A=shift(a,i),C=shift(b,i);
   auto suffix=[&](I x){B t=rev(x)>>(64-m);return (t|(t<<m)|(t<<(2*m)))&low(l);};
   B aa=((A>>k)<<l)|suffix(A),bb=((C>>k)<<l)|suffix(~C);
   if((!l||k==n)&&nn>=2){
      int d=nn/2;
      I bad=(I(aa)^(rev(aa>>(nn-d))>>(64-d)))|(~I(bb)^(rev(bb>>(nn-d))>>(64-d)));
      int j=__builtin_ctzll(bad|(I(1)<<d));
      nn-=2*j;aa=(aa>>j)&low(nn);bb=(bb>>j)&low(nn);
   }

   if(nn<best){
    best=nn;
    cout<<"minimum "<<best<<" s "<<L.root<<" r "<<R.root<<" initial "<<spell(w)<<" rotate "<<i<<" period "<<m<<" k "<<k<<" final "<<spell({aa,bb,nn})<<endl;
   }
  }
 }
 edges+=deg;branches+=deg>0;
 if(deg==0){assert(L.root==inv(R.root));++back;}
}
int main(){
 auto start=chrono::steady_clock::now();
 for(int d=1;d<=8;d++){
   size_t begin=lefts.size();
   collect("",d);
   for(size_t i=begin;i<lefts.size();i++)for(auto& R:rights)test(lefts[i],R);
   for(size_t i=0;i<begin;i++)for(size_t j=begin;j<rights.size();j++)test(lefts[i],rights[j]);
   cout<<"roots through "<<d<<" count "<<lefts.size()<<" pairs "<<pairs<<" over60 "<<over60<<" withMoves "<<branches<<" edges "<<edges<<" ties "<<ties<<" rising "<<growth<<" whole "<<whole<<" minimum "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 assert(pairs==13120ULL*13120);
 cout<<"no moves exactly the "<<back<<" inverse pairs"<<endl;
 for(int i=0;i<123;++i)if(lengths[i])cout<<"length "<<i<<" pairs "<<lengths[i]<<endl;
}
