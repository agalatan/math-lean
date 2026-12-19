// upper.cpp
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#include <gmpxx.h>
using namespace std;
using cpp_int=mpz_class;
using ll=long;
static_assert(sizeof(ll)==8);
int D;
using Poly=vector<ll>;
void combine(const Poly&u,Poly&v,int k,int z){
 // For p=1+u and s=1+Z write p^-1 s^-1 p s = 1+v.
 // Solve (1+Z)(1+u)v = uZ-Zu in two triangular steps.
 if(k==1){v[2]=!z;v[3]=z;return;}
 for(int d=k;d<D;d++){
  int n=1<<(d-1);
  // delta = (1+Z)^-1 (uZ-Zu)
  for(int j=0;j<n;j++){
   v[2*n+2*j+z]=u[n+j];v[2*n+2*j+(1-z)]=0;
  }
  for(int j=0;j<n;j++){
   ll t;int a=2*n+z*n+j;
   if(__builtin_add_overflow(u[n+j],v[n+j],&t)||__builtin_sub_overflow(v[a],t,&v[a]))throw "shift overflow";
  }
 }
 // Solve (1+u) v = delta. All lower terms of v are already known.
 for(int d=2*k-1;d<D;d++)for(int i=k-1;i<=d-k;i++){
  int j=d-i,n=1<<i,m=1<<j;
  for(int a=0;a<n;a++)if(u[n+a])for(int b=0;b<m;b++)if(v[m+b]){
   ll t;int k0=(1<<d)+(a<<j)+b;
   if(__builtin_mul_overflow(u[n+a],v[m+b],&t)||__builtin_sub_overflow(v[k0],t,&v[k0]))throw "bracket overflow";
  }
 }
}
int main(int argc,char**argv){
 D=stoi(argv[1]);int n=1<<D;
 if(D<2||D>17)return 1;
 vector<Poly>p(D,Poly(n));
 vector<cpp_int>acc(n);
 string key,prev;cpp_int weight;
 while(cin>>key>>weight){
  int k=key.size();
  if(k>=D||2*k<D||key.find_first_not_of("xy")!=string::npos)return 1;
  int i=0;
  while(i<k&&i<int(prev.size())&&key[i]==prev[i])++i;
  for(;i<k;i++)combine(p[i],p[i+1],i+1,key[i]=='y');
  for(int j=1<<k;j<n;j++)if(p[k][j])acc[j]+=weight*p[k][j];
  prev=key;
 }
 if(!cin.eof())return 1;
 for(int j=1;j<n;j++)cout<<acc[j]<<'\n';
}
