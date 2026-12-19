// build16/fit.cpp
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using u8=unsigned char;
int main(int argc,char**argv){
 int n=atoi(argv[1]),m=atoi(argv[2]),b=atoi(argv[3]);
 ifstream f("cols.bin",ios::binary);
 vector<vector<u8>> p(n); vector<vector<u8>> Y(m+1,vector<u8>(n));vector<int> fix(n,-1),iv(n);vector<int> js;
 vector<int> inv={0,1,3,2,4};
 int rank=0,pos=-1,scale=0;
 for(int i=0;i<=m;i++){
  vector<u8> a(n);
  f.read((char*)a.data(),n);
  assert(f.good());
  for(int j=0;j<n;j++){
   if(!a[j])continue;
   if(p[j].empty()){
    iv[j]=inv[a[j]];fix[j]=i;js.push_back(j);
    int v=inv[a[j]]; if(i==m){pos=j;scale=v;}
    for(int k=j;k<n;k++)a[k]=a[k]*v%5;
    p[j]=std::move(a); rank++;break;
   }
   int x=5-a[j];Y[i][j]=x;
   auto * __restrict u=a.data();
   auto * __restrict v=p[j].data();
   for(int k=j;k<n;k++)u[k]=(u[k]+x*v[k])%5;
  }
  if(i+1==b||i==m-1||i==m||i%2000==0)cout<<i+1<<" rows rank "<<rank<<endl;
 }


 if(pos>=0)return 1;
 vector<int> sol(m+1);sol.back()=4;
 vector<int> y(n);
 for(int j=0;j<n;j++)y[j]=-Y[m][j];
 reverse(js.begin(),js.end());
 for(int j:js){
  int i=fix[j];int v=((y[j]%5+5)*iv[j])%5;
  sol[i]=v;
  if(v)for(int k=0;k<n;k++)y[k]+=v*Y[i][k];
 }
 f.clear();f.seekg(0);
 vector<int> r(n);
 for(int i=0;i<=m;i++){
  vector<u8>a(n);f.read((char*)a.data(),n);
  for(int j=0;j<n;j++)r[j]+=sol[i]*a[j];
 }
 for(int z:r)assert(z%5==0);
 ofstream g("solution.txt");int k=0;
 for(int i=0;i<m;i++){g<<sol[i];if(i>=b&&sol[i]){k++;cout<<" ("<<i-b<<","<<sol[i]<<")";}}
 g<<endl;cout<<" extra count "<<k<<endl;
}
