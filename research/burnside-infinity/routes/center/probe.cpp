// Evaluate one chosen Magnus coefficient directly on all of product.txt.
// c++ -std=c++17 -O3 probe.cpp -o probe && ./probe < product.txt
#ifdef NDEBUG
#error Enable assertions
#endif
#include <array>
#include <vector>
#include <iostream>
#include <cassert>
#include <string>
using namespace std;
constexpr int N=24,p=1009;
struct M{
 int a[N][N]={};
 M(){for(int i=0;i<N;i++)a[i][i]=1;}
 M operator*(const M& b)const{
  M z;
  for(int i=0;i<N;i++){
   for(int j=i+1;j<N;j++)z.a[i][j]=a[i][j]+b.a[i][j];
   for(int k=i+1;k+1<N;k++)if(int x=a[i][k])
    for(int j=k+1;j<N;j++)z.a[i][j]+=x*b.a[k][j];
   for(int j=i+1;j<N;j++)z.a[i][j]%=p;
  }
  return z;
 }
 M inv()const{
  M z;
  for(int i=N-1;i>=0;i--)for(int j=i+1;j<N;j++){
   int s=0;for(int k=i+1;k<=j;k++)s+=a[i][k]*z.a[k][j];
   z.a[i][j]=(p-s%p)%p;
  }
  return z;
 }
 M pow(int n)const{
  if(!n)return M();
  if(n==1)return *this;
  M v=pow(n/2);return n%2?v*v*(*this):v*v;
 }
};
int main(int argc,char**argv){
 string query=argc>1?argv[1]:"AAAAAAABBBBBBAAABBBBBBA";
 assert(query.size()==23);
 vector<M> nodes;nodes.reserve(25000);
 auto get=[&](int i){return i<0?nodes.at(-i).inv():nodes.at(i);};
 string cmd;int x,y;M W,P;int count=0;
 while(cin>>cmd){
  if(cmd=="1"||cmd=="a"||cmd=="b"){
   M v;
   for(int i=0;i+1<N;i++)if(cmd[0]==query[i]+32)v.a[i][i+1]=1;
   nodes.push_back(v);
  }else if(cmd=="target"){cin>>x;W=get(x);}
  else if(cmd=="root"){
   cin>>x;P=P*get(x).pow(5);
   if(++count==3)cout<<"W minus first three at length 22 mod "<<p<<": "<<(W.a[0][22]+p-P.a[0][22])%p<<'\n';
  }else{
   cin>>x>>y;
   if(cmd=="mul")nodes.push_back(get(x)*get(y));
   else if(cmd=="comm")nodes.push_back(get(-x)*get(-y)*get(x)*get(y));
   else {assert(cmd=="pow"&&y>=0);nodes.push_back(get(x).pow(y));}
  }
 }
 assert(count==41854);
 M d=W*P.inv();
 for(int i=0;i<N;i++)for(int j=i+1;j<N&&j-i<=22;j++)assert(d.a[i][j]==0);
 cout<<"Tested all proper substrings of "<<query<<" mod "<<p<<"\n";
 cout<<"Length 23 on W, product, W product^-1: "<<W.a[0][23]<<" "<<P.a[0][23]<<" "<<d.a[0][23]<<endl;
}
