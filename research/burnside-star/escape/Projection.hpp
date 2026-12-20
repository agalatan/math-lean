// codex-2f29. Common inputs to the two standalone checkers.
// Coordinates of P-cosets in the marked HWW quotient. See Escape.md.
#pragma once
#include "../../burnside-infinity/positive/Checks/HWW.hpp"
#include <numeric>
#include <chrono>
#include <unordered_map>
#include <memory>
#include <cstring>
#ifdef _OPENMP
#include <omp.h>
#endif
using I = uint32_t;
int last;
constexpr int MAXT=9;
int tail,lim;
int tp[10];
using W=array<int,MAXT>;
V pivot[35];
V mul(V g,V y){
 for(int i=1;i<=last;i++)for(int t=0;t<y[i];t++)append(g,i);
 for(int i=last+1;i<=34;i++)g[i]=0;
 return g;
}
V power(V x,int n){V v{}; for(int i=0;i<((n%5)+5)%5;i++)v=mul(v,x); return v;}
V prod(initializer_list<V> p){V v{};for(auto& x:p)v=mul(v,x);return v;}
V norm(V v){
 for(int i=1;i<=last;i++) if(v[i]&&pivot[i][i]){
  int c=0;
  while(v[i]){v=mul(pivot[i],v);assert(++c<=4);}
 }
 return v;
}
vector<int> idx;
void basis(){
 V a{},b{};a[1]=b[2]=1;
 V C=prod({power(a,-1),b,a}),L=prod({a,b,power(a,-1)});
 auto offer=[](V v){
  v=norm(v); int i=1;
  while(i<=last&&!v[i])i++;
  if(i<=last){assert(!pivot[i][i]);pivot[i]=v;idx.push_back(i);}
 };
 for(int i=0;i<5;i++)offer(prod({power(C,-i),power(b,-i),L,power(b,i-1),power(C,i+1)}));
 for(;;){
   auto set0=idx;
   for(int i:set0)for(int j:set0){
     auto p=pivot[i],q=pivot[j];
     offer(mul(power(mul(p,q),-1),mul(q,p)));
   }
   if(idx.size()==set0.size())break;
 }
 sort(idx.begin(),idx.end());
 vector<int> want; for(int x:{2,5,8,10,14,17})if(x<=last)want.push_back(x);
 assert(want==idx);
 for(int i=6;i<=last;i++)if(!pivot[i][i])tp[tail++]=i;
 assert(tail<=MAXT);
}
int pow5(int n){int x=1;while(n-->0)x*=5;return x;}
int head(V v){return v[1]+5*v[3]+25*v[4];}
W digits(V v){W d{};for(int i=0;i<tail;i++)d[i]=v[tp[i]];return d;}
V lift(int h,int s){
 V v{};v[1]=h%5; v[3]=(h/5)%5;v[4]=h/25;
 for(int i=0;i<tail;i++) {v[tp[i]]=s%5;s/=5;}
 return v;
}
int code(W d){int x=0;for(int i=tail-1;i>=0;i--)x=5*x+(d[i]%5);return x;}
const string S="Ab AB Abb ABB AAbaB ABABab AAbaBB AAbABB AABabb AABAbb AABaab AAbbaB AAbbAB ABabAbb ABaBabb ABabbAb ABAbaBB ABAbAbb";
const string T="ABAb AbAbb AABaB";
struct Turn{int t,p;};
vector<vector<int>> word;
vector<Turn> rotations;
void roots(){
 for(istringstream in(S+" "+T);;){
   string q;if(!(in>>q))break;
   vector<int> z;
   for(int i=0;i<(int)q.size();){
     int j=i+1;while(j<(int)q.size()&&q[i]==q[j])j++;
     int m=j-i;
     bool a=tolower(q[i])=='a';
     assert(m<=2&&a==(z.size()%2==0));
     if(isupper(q[i]))m=5-m;
     z.push_back((a?0:4)+m-1);
     i=j;
   }
   assert(z.size()%2==0);
   if(word.size()<18)for(int p=0;p<int(z.size());p++)rotations.push_back({int(word.size()),p});
   word.push_back(z);
 }
 assert(word.size()==21);
}
using Line=vector<pair<I,int>>;
Line active;
