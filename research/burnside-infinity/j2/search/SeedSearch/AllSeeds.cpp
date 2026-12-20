// Fixed J2, signed roots through 12, followed by overlaps strictly longer than two periods.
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
string root,initial;
I total=0,nodes[8],edges[8],ties[8],growth[8],full[8],width[8];
int best=200;
M path[8];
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
#ifdef AUDIT
I audited=0,literalMoves=0;
void reference(const W& w,int depth){
 ++audited;
 string s=spell(w);
 int n=s.size();
 assert(cyclic(s)==s);
 string t=s+s;
 for(int m=1;m<=12 && 2*m<n;++m){
  for(int i=0;i<n;++i){
   int k=2*m+1;
   if(t.compare(i,k-m,t,i+m,k-m))continue;
   string p=fifth(t.substr(i,m));
   for(;k<=min(n,5*m)&&p[k-1]==t[i+k-1];++k){
    string u=cyclic(inv(p.substr(k))+t.substr(i+k,n-k));
    ++literalMoves;best=min(best,int(u.size()));assert(u.size()>=42);
    if(depth<2)reference(encode(u),depth+1);
   }
  }
 }
}
#endif

template<int D>void descend(W w){
 int n=w.n;
 if(n<best)improve(w,D);
 if constexpr(D==3)return;
 nodes[D]++;
 auto mask=low(n);B a=w.a,b=w.b;
 auto shift=[&](B x,int d){return (x>>d)|((x<<(n-d))&mask);};
 I deg=0;
 for(int m=1;m<=12 && 2*m<n;++m){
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
   ++deg;ties[D]+=(nn==n);growth[D]+=(nn>n);full[D]+=(l==0);
   // Only the last step can give more than 127 letters. If both arcs survive
   // then maximality precludes any cancellation at a join.
   if constexpr(D==2)if(nn>=best && l && k<n)continue;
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
   path[D]={i,m,k};
   if constexpr(D<3)descend<D+1>({aa,bb,nn});
  }
 }
 edges[D]+=deg;
 width[D]=max(width[D],deg);
}
void visit(const string& u,int d){
 if(d){for(char c:string("abAB"))if(u.empty()||c!=(u.back()^32))visit(u+c,d-1);return;}
 ++total;root=u;initial=cyclic(fifth(root)+J);
#ifdef AUDIT
 if(u.size()<=4 || total%10007==0){
   best=min(best,int(initial.size()));assert(initial.size()>=42);
   reference(encode(initial),0);
 }
#else
 descend<0>(encode(initial));
#endif
}
int main(){
 auto start=chrono::steady_clock::now();
 for(int n=1;n<=12;++n){
   visit("",n);cout<<"length "<<n<<" total "<<total<<" best "<<best<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 assert(total==1062880);
#ifdef AUDIT
 cout<<"reference inputs "<<audited<<" literal moves "<<literalMoves<<endl;
#else
 for(int i=0;i<3;i++)cout<<"step "<<i+1<<" nodes "<<nodes[i]<<" edges "<<edges[i]<<" ties "<<ties[i]<<" rising "<<growth[i]<<" whole "<<full[i]<<" maxdeg "<<width[i]<<endl;
#endif
}
