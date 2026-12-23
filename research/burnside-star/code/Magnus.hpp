// research/burnside-star/code/Magnus.hpp
// codex-2127 · research only, tasks #181 and #195
// Shared truncated units and linear algebra for the three standalone
// verifiers. Each translation unit specifies its truncation degree n.
#pragma once
#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#include <utility>
using namespace std;
static_assert(10<=n && n<=15);
constexpr int N=2<<n;
int len[N];
// a[0] holds the extra additive character, a[1] is unused.
// Entries 2 to N-1 are the nonconstant part of a truncated Magnus unit.
struct E{
 unsigned char a[N]={};
 int f() const{int i=2;while(i<N&&!a[i])i++;return i;}
 int wt()const{return len[f()<N?f():0];}
};
E A,B;
E operator*(E const&x,E const&y){
 E r;
 r.a[0]=(x.a[0]+y.a[0])%5;
 int m=y.f();
 unsigned short d[N]={};
 for(int i=2;i<N;i++)d[i]=x.a[i]+y.a[i];
 for(int i=x.f();i<N&&len[i]+len[m<N?m:0]<=n;i++)if(x.a[i]){
  int end=N>>len[i];
  for(int j=m;j<end;j++) if(y.a[j])d[((i-1)<<len[j])+j]+=x.a[i]*y.a[j];
 }
 for(int j=2;j<N;j++)r.a[j]=d[j]%5;
 return r;
}
E inv(E const&x){
 E y;y.a[0]=(5-x.a[0])%5;
 int m=x.f();
 for(int i=m;i<N;i++){
 int v=x.a[i];
 for(int k=1;k<len[i];k++)v+=x.a[i>>k]*y.a[(i&((1<<k)-1))+(1<<k)];
 y.a[i]=(5-v%5)%5;
 }
 return y;
}
E pw(E x,int k){
 if(k<0)return pw(inv(x),-k);
 E y;
 for(;k;k>>=1){if(k&1)y=y*x;if(k>1)x=x*x;}
 return y;
}
E comm(E const&x,E const&y){return inv(y*x)*(x*y);}
E ad(E const&x,E const&y){return x*y*inv(x);}
int rec[5]={0,1,3,2,4};
// A triangular generating sequence, with the extra tag ordered last.
// An independent new pivot enlarges the sequence. A pure nonzero tag
// means a relation contradicting lambda. Closure enforces powers and swaps.
struct Group{
 vector<E> b,bi;vector<int> pivot;bool bad=0;
 Group(){pivot.assign(N,-1);}
 bool add(E x){
  while(1){
   int i=x.f();
   if(i==N){if(x.a[0])bad=1;return false;}
   if(pivot[i]<0){
    E q=pw(x,rec[x.a[i]]);
    pivot[i]=b.size();b.push_back(q);bi.push_back(inv(q));return true;
   }
   int j=pivot[i];
   while(x.a[i])x=x*bi[j];
  }
 }
 void close(){
  for(int i=0;i<int(b.size())&&!bad;i++){
   int w=b[i].wt();
   if(5*w<=n)add(pw(b[i],5));
   for(int j=0;j<i&&!bad;j++)if(w+b[j].wt()<=n)add(comm(b[i],b[j]));
  }
 }
};

// Monomial ids use the leading bit as a sentinel. X=0, Y=1.
using Row=vector<unsigned char>;
vector<int> coords;
using Mat=vector<Row>;
// Ordinary row operations in log coordinates. The last coordinate
// is a tag. A zero projected vector with nonzero tag sets bad.
struct Space {
 Mat basis;
 bool bad=false;
 int rank=0;
 Space(){basis.resize(coords.size());}
 void add(Row r){
  int nc=coords.size();
  for(int j=0;j<nc;j++)if(r[j]){
    auto &b=basis[j];int t=r[j];
    if(b.empty()){
      for(int k=j;k<=nc;k++)r[k]=r[k]*rec[t]%5;
      b=move(r);rank++;return;
    }
    t=5-t;
    for(int k=j;k<=nc;k++)r[k]=(r[k]+t*b[k])%5;
  }
  if(r[nc])bad=true;
 }
};

struct W{string s;E e;};
vector<W> gen;
// Ordinary concatenation of positive augmentation terms (constant coefficient 0).
E dotp(E const&x,E const&y){
 E r;
 int m=y.f();
 unsigned short d[N]={};
 for(int i=x.f();i<N&&len[i]+len[m<N?m:0]<=n;i++)if(x.a[i]){
  int end=N>>len[i];
  for(int j=m;j<end;j++) if(y.a[j])d[((i-1)<<len[j])+j]+=x.a[i]*y.a[j];
 }
 for(int j=2;j<N;j++)r.a[j]=d[j]%5;
 return r;
}
Row logrow(E const&x){
 Row v(coords.size()+1);
 int j=0;for(int k:coords)v[j++]=x.a[k];
 v.back()=x.a[0];
 E r=x;
 for(int i=2;i*x.wt()<=n;i++){
  r=dotp(r,x);j=0;int t=i%2?rec[i]:5-rec[i];
  for(int k:coords){v[j]=(v[j]+t*r.a[k])%5;j++;}
 }
 return v;
}
bool lyndon(const string &s){
 for(size_t i=1;i<s.size();i++)if(s>=s.substr(i))return false;
 return true;
}
E bracket(const string&s){
 if(s.size()==1)return s=="a"?A:B;
 for(size_t i=1;i<s.size();i++)if(lyndon(s.substr(i)))return comm(bracket(s.substr(0,i)),bracket(s.substr(i)));
 abort();
}
void setup(){
 len[0]=100;
 for(int i=1;i<N;i++)len[i]=31-__builtin_clz(i);
 A.a[2]=1;B.a[3]=1;
 for(int i=2;i<N;i++){
  string w;for(int j=len[i]-1;j>=0;j--)w+=((i>>j)&1)?'b':'a';
  bool ordinary=lyndon(w),fifth=false;
  string v=w.substr(0,w.size()/5);
  if(!v.empty()&&w==v+v+v+v+v)fifth=lyndon(v);
  if(!ordinary&&!fifth)continue;
  if(len[i]>=5)coords.push_back(i);
  if(len[i]>=2&&len[i]<=n-4){
   E g=ordinary?bracket(w):pw(bracket(v),5);
   assert(g.f()==i && g.a[i]==1);
   gen.push_back({w,g});
  }
 }
}
// F5 row echelon basis with rollback for repeated membership tests.
// Unlike Space, this ignores the tag. nc may be a prefix of coords.
int nc;
struct Basis {
 Mat b;
 vector<int> piv;
 Basis(): b(nc){}
 bool independent(Row r,bool insert=false){
   for(int j=0;j<nc;j++)if(r[j]){
     int t=r[j];auto &v=b[j];
     if(v.empty()){
       if(!insert)return true;
       for(int l=j;l<nc;l++)r[l]=r[l]*rec[t]%5;
       piv.push_back(j);v=move(r);return true;
     }
     t=5-t;
     for(int l=j;l<nc;l++)r[l]=(r[l]+v[l]*t)%5;
   }
   return false;
 }
 void add(const Row &r){independent(r,true);}
 void add(const Mat &m){for(const auto &r:m)add(r);}
 int depth()const{return int(piv.size());}
 void pop(int k){while(depth()>k){b[piv.back()].clear();piv.pop_back();}}
};
Row fifth(const E &x){
 E s=dotp(x,x);
 return logrow(dotp(dotp(s,s),x));
}
// The initial prefix is fixed. Sample the other root exponents on the
// weighted downward-closed grid. The first call supplies the origin.
void grid(const E &x,int start,int d,int cost,Mat &samples){
 samples.push_back(fifth(x));
 for(int i=start;i<int(gen.size());i++){
  int w=int(gen[i].s.size())-d;
  if(cost+w>n-5*d)break;
  E y=x;
  for(int k=1;k<=4&&cost+k*w<=n-5*d;k++){
   y=y*gen[i].e;
   grid(y,i+1,d,cost+k*w,samples);
  }
 }
}
