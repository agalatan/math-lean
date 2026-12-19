//  Burnside-Nielsen/Seven.cpp
#include "Seven.hpp"

#include <iostream>
using namespace std;
namespace Compressed {
string invword(string s){
 reverse(s.begin(),s.end());
 for(char& c:s)c^=32;
 return s;
}
vector<string> roots{"x"};
void directions(){

 for(unsigned h=0;h<roots.size();h++){
  for(int m=0;m<2;m++){
   string a=m?"xY":"x",b=m?"y":"yx",r;
   for(char c:roots[h])r+=(c=='x'?a:c=='y'?b:c=='X'?invword(a):invword(b));
   auto vec=[](const string& w){
    int i=0,j=0;
    for(char c:w)i+=(c=='x')-(c=='X'),j+=(c=='y')-(c=='Y');
    return 5*((i%5+5)%5)+((j%5+5)%5);
   };
   bool fresh=true;
   for(auto& u:roots)if(vec(u)==vec(r))fresh=false;
   if(fresh)roots.push_back(r);
  }
 }
 assert(roots.size()==24);
}
struct Z{int a[5];};

template<int N> struct Run{
 static constexpr int n=N/5;
 struct Mono{
  int p[N],e[N];
  Mono operator*(const Mono& v)const{
   Mono u;
   for(int i=0;i<N;i++)u.p[i]=v.p[p[i]],u.e[i]=(e[i]+v.e[p[i]])%5;
   return u;
  }
  Mono adj()const{
   Mono u;
   for(int i=0;i<N;i++)u.p[p[i]]=i,u.e[p[i]]=(5-e[i])%5;
   return u;
  }
 };
 Mono gen[4],c;
 int phase[N],layer[N];
 Z W[4][n][n]; // W0/120=L, W1/240=L2, W2/600=K, W3/1440=T
 void add(int b,const Mono& w,int k,int sym=0){
  for(int i=0;i<N;i++){
   int j=w.p[i],a=layer[i],d=layer[j],e=(5+phase[i]+w.e[i]-phase[j])%5;
   W[b][a][d].a[e]+=k;
   if(sym)W[b][d][a].a[(5-e)%5]+=k;
  }
 }
 int perm[2][N],ph[2][N][19];
 void prep(int r){
  using namespace Seven;
  assert(pow5[r-1]==N);
  vector<::W> t,invT;
  for(int i=0;i<N;i++)t.push_back(dec(i,1,r-1)),invT.push_back(inv(t.back()));
  for(int i=0;i<N;i++)for(int s=0;s<2;s++){
   auto h=t[i];append(h,s+1);
   int j=perm[s][i]=enc(h,1,r-1);
   auto u=mul(h,invT[j]);
   for(int k=1;k<r;k++)assert(!u[k]);
   for(int k=r;k<=18;k++)ph[s][i][k]=u[k];
  }
 }
 void generate(const ::W& z){
  for(int s=0;s<2;s++)for(int i=0;i<N;i++){
   int q=0;
   for(int k=4;k<=18;k++)q+=ph[s][i][k]*z[k];
   gen[s].p[i]=perm[s][i];gen[s].e[i]=q%5;
  }
  gen[2]=gen[0].adj();gen[3]=gen[1].adj();
  c=gen[0]*gen[1]*gen[2]*gen[3];
  fill_n(layer,N,-1);
  int b=0;
  for(int i=0;i<N;i++)if(layer[i]<0){
   int a=i,q=0;
   for(int h=0;h<5;h++){
    assert(layer[a]<0);
    phase[a]=q;layer[a]=b;q=(q+c.e[a])%5;a=c.p[a];
   }
   assert(a==i&&q==0);b++;
  }
  assert(b==n);
  memset(W,0,sizeof W);
  for(int i=0;i<n;i++)W[0][i][i].a[0]=120,W[1][i][i].a[0]=240,W[2][i][i].a[0]=600,W[3][i][i].a[0]=1440;
  for(auto& w:roots){
   Mono s;
   for(int i=0;i<N;i++)s.p[i]=i,s.e[i]=0;
   for(char z:w)s=s*gen[string("xyXY").find(z)];
   auto a=s.adj();
   add(0,s,-1);add(1,s*s,-1,1);
   auto v=a;
   for(int k=0;k<5;k++){
    auto u=v*s;
    add(2,u,-1);
    if(k==1||k==2){
     add(3,u,-k,1);
     add(3,v*a,k-3,1);
    }
    v=v*c.adj();
   }
  }
 }
 using ll=int64_t;
 static constexpr int d=(n+15)/16*16;
 static constexpr ll scale=1ll<<48;
 alignas(64) ll R[n][d],I[n][d];
 alignas(64) double U[n][d],V[n][d];
 alignas(64) int32_t X[n][d],Y[n][d];
 // 2^41 times the fifth roots of unity, rounded to the nearest integer.
 static constexpr ll Zr[]={1ll<<41,679535556991,-1779047184767,-1779047184767,679535556991};
 static constexpr ll Zi[]={0,2091395396677,1292553439062,-1292553439062,-2091395396677};
 bool verify(double target){
  for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
   double r=0,t=0;
   for(int k=0;k<j;k++){
    r+=U[i][k]*U[j][k]+V[i][k]*V[j][k];
    t+=V[i][k]*U[j][k]-U[i][k]*V[j][k];
   }
   double a=R[i][j]/double(scale)-r,b=I[i][j]/double(scale)-t;
   if(i==j){if(!(a>target))return false;U[i][j]=sqrt(a-target);V[i][j]=0;}
   else {U[i][j]=a/U[j][j];V[i][j]=b/U[j][j];}
   assert(abs(U[i][j])<3 && abs(V[i][j])<3);
   X[i][j]=llround(U[i][j]*(1<<24));Y[i][j]=llround(V[i][j]*(1<<24));
   assert(abs(X[i][j])<3*(1<<24)&&abs(Y[i][j])<3*(1<<24));
  }
  ll gap[n]={};
  for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
   ll r=0,t=0;
   for(int k=0;k<=j;k++){
    r+=ll(X[i][k])*X[j][k]+ll(Y[i][k])*Y[j][k];
    t+=ll(Y[i][k])*X[j][k]-ll(X[i][k])*Y[j][k];
   }
   ll a=R[i][j]-r,b=I[i][j]-t;
   if(i==j){assert(!b);gap[i]+=a;}
   else{
    assert(abs(a)<scale&&abs(b)<scale);
    ll e=abs(a)+abs(b);gap[i]-=e;gap[j]-=e;
   }
  }
  for(ll a:gap)if(a<=1000000)return false;
  return true;
 }
 Z square[25][25];
 void squared(){
  assert(n==25);
  memset(square,0,sizeof square);
  for(int i=0;i<25;i++)for(int j=0;j<=i;j++)for(int k=0;k<25;k++)
   for(int a=0;a<5;a++)if(int val=W[0][i][k].a[a])
    for(int h=0;h<5;h++)square[i][j].a[(a+h)%5]+=val*W[0][k][j].a[h];
 }
 // Compare a L + b L^2 - e X, divided by den. X is I if k=0.
 void matrix(int k,int a,int b,int e,int den){
  int factor[]={0,60,24,10};
  for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
   __int128 r=0,s=0;
   for(int h=0;h<5;h++){
    ll t=120ll*a*W[0][i][j].a[h];
    if(b)t+=ll(b)*square[i][j].a[h];
    if(k)t-=ll(e)*factor[k]*W[k][i][j].a[h];
    else if(i==j&&!h)t-=14400ll*e;
    r+=__int128(t)*Zr[h];s+=__int128(t)*Zi[h];
   }
   ll norm=14400ll*den;
   R[i][j]=(r*128)/norm;
   I[i][j]=(s*128)/norm;
  }
 }
 bool linear(int k,int a,int b){
  matrix(k,a,0,b,k?b:a);
  return verify(.001);
 }
 void fine(int idx,const ::W& z){
  squared();
  for(int k=0;k<6;k++){
   constexpr int spec[][5]={{0,10000,0,3946,10000},{1,12500,3825,10000,10000},{2,149,0,100,100},{3,17854,0,10000,10000},{2,14929,0,10000,10000},{1,14304,0,10000,10000}};
   auto f=spec[k];matrix(f[0],f[1],f[2],f[3],f[4]);
   if((idx==75&&(k==1||k==5))||(idx==1029&&(k==0||k==2||k==3||k==4))){
    if(k==0||k==1){
     string code;
     for(int j=4;j<=18;j++)code+=char('0'+z[j]);
     assert(code==(idx==75?"210400020000000":"143420100003100"));
     Seven::image(z,idx==75?25:125,idx==75?6:10);
     FILE* p=fopen(("witness"+to_string(idx)+".txt").c_str(),"w");
     assert(p);
     for(auto& mat:W)for(auto& row:mat)for(auto& entry:row){
      for(int h:entry.a)fprintf(p,"%d ",h);
      fprintf(p,"\n");
     }
     assert(fclose(p)==0);
     printf("Exported %s for exact verification with Extremes.mjs\n",code.c_str());
    }
   }else assert(verify(.00005));
  }
 }
 void run(int r){
  Seven::orbits(r);
  prep(r);
  auto& reps=Seven::reps[r];
  assert(reps.size()==(r==4?8280:r==5?1438:1937));
  for(unsigned idx=0;idx<reps.size();idx++){
   auto& z=reps[idx];
   if(z==::W{}){assert(!idx&&r==4);continue;}
   generate(z);
   if(r==4){fine(idx,z);continue;}
   assert(linear(0,5,2));
   assert(linear(1,7,5));
   assert(linear(2,149,100));
   assert(linear(3,89,50));
  }
  printf("r=%d checked %zu representatives, subject to the stated exact tests.\n",r,reps.size());fflush(stdout);
 }
};
Run<3125> big;
Run<625> mid;
Run<125> small;
}
#ifndef SEVEN_NO_MAIN
int main(){
 Seven::init();
 Compressed::directions();
 Compressed::small.run(4);
 Compressed::mid.run(5);
 Compressed::big.run(6);
}
#endif
