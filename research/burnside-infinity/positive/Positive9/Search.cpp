// codex-2f29. Use assertions. Multiplication by M repeats a scalar in all 18 nibbles.
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>
#include <cassert>
#include <cstdlib>
#include <chrono>
using namespace std;
using V=__uint128_t;
constexpr V M=((V(1)<<72)-1)/15;
V readv(){ string s;cin>>s;assert(s.size()==18);V t=0;for(char x:s)t=16*t+x-'0';return t;}
inline V plus5(V a,V b){ V s=a+b;return s-5*(((s+3*M)>>3)&M); }
inline V sub5(V a,V b){ V s=a+5*M-b;return s-5*(((s+3*M)>>3)&M); }
V scale(V a,int u){ V t=0;while(u--)t=plus5(t,a);return t;}
V T,S[21],P[76];
constexpr int sizeT=1<<18;
struct Row{ V key; int n,code; };
vector<Row>L[4];
Row H[sizeT];
int hh(V t){auto a=(uint64_t)t^(uint64_t(t>>64)*0x785ea817493bd53bULL);a^=a>>29;return (a*0x93f26a54d98fbe53ULL)>>46;}
void init(V t,int n,int code,int lo){
 int i=hh(t);
 while(H[i].n>=0&&H[i].key!=t)i=(i+1)&(sizeT-1);
 if(H[i].n<0||H[i].n>n)H[i]={t,n,code};
 if(n==3)return;
 for(int j=lo;j<76;j++)init(plus5(t,P[j]),n+1,(code<<7)+j+1,j);
}
int orders[21],tot[21],delta[21];
long long queries=0;
long long trials=0;
int best,max9;
void found(int c1,int c2,int q){
 cout<<"witness "<<q<<" delta ";
 for(int i=0;i<21;i++)cout<<delta[i];
 cout<<" sum ";for(int i=0;i<21;i++)cout<<tot[i];cout<<" palindrome ";
 for(int a:{c1,c2})for(;a;a>>=7)cout<<((a&127)-1)<<" ";
 cout<<endl;
 exit(1);
}
inline void query(V t,int k,int n,int code){
 queries++;
 int i=hh(t);
 while(H[i].n>=0){
  if(H[i].key==t){if(H[i].n<=k)found(code,H[i].code,n+H[i].n);return;}
  i=(i+1)&(sizeT-1);
 }
}
struct Option{ int cost,j;V v; } opts[21][5];
void visit(int index,V t,int extra,int budget9){
 if(index<0){
  ++trials;
  if(extra==0){if(t==0)found(0,0,best);return;}
  if(extra<=3){query(t,extra,best-extra,0);return;}
  for(int n=0;n<=extra-3;n++)for(const auto&a:L[n])query(sub5(t,a.key),3,best-extra+n,a.code);
  return;
 }
 int i=orders[index];
 for(const auto &q:opts[i]){
  if(q.cost>extra)break;
  tot[i]=q.j;
  if(i<9||budget9>=q.cost)visit(index-1,sub5(t,q.v),extra-q.cost,budget9-(i>=9?q.cost:0));
 }
}
int cost(int x){return min(x,5-x);}
int main(int argc,char**argv){
 assert(argc==3);best=atoi(argv[1]);max9=atoi(argv[2]);
 T=readv();for(auto&v:S)v=readv();
 for(int j=0;j<38;j++){P[2*j]=readv();P[2*j+1]=scale(P[2*j],4);}
 for(auto &a:H)a.n=-1;init(0,0,0,0);
 for(auto&a:H)if(a.n>=0)L[a.n].push_back(a);
 int w,x=0;string d;
 while(cin>>w>>d&&w<=best){
  for(int i=0;i<21;i++){
   orders[i]=i;
   int u=delta[i]=d[i]-'0';
   for(int j=0;j<5;j++)opts[i][j]={cost((3*(j+u))%5)+cost((3*(j+5-u))%5)-cost(u),j,scale(S[i],j)};
   sort(opts[i],opts[i]+5,[](auto a,auto b){return a.cost<b.cost;});
  }
  sort(orders,orders+21,[](int i,int j){return cost(delta[i])>cost(delta[j]);});
  int reserved=0;for(int i=9;i<21;i++)reserved+=cost(delta[i]);if(reserved>max9)continue;assert(best-w<=6);visit(20,T,best-w,max9-reserved);x++;

 }
 cout<<"Max active length-9 factors "<<max9<<", bound >= "<<best+1<<" after "<<trials<<" trials, "<<queries<<" hash queries, "<<x<<" cases"<<endl;
}
