#include <array>
#include <vector>
#include <string>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
struct W {
 uint64_t a,b;
 bool operator==(W v)const{return a==v.a&&b==v.b;}
 W operator+(W v)const {
   auto combine=[](uint64_t t,uint64_t u){
    uint64_t sum=t+u;
    return sum-5*(((sum+0x333333333ULL)&0x888888888ULL)>>3);
   };
   return W{combine(a,v.a),combine(b,v.b)};
 }
 W operator-()const{
  auto neg=[](uint64_t t){return (((t+0x777777777ULL)&0x888888888ULL)>>3)*5-t;};
  return {neg(a),neg(b)};
 }
 W mult(int n)const{W v{};n=(n%5+5)%5;for(int i=0;i<n;++i)v=v+*this;return v;}
 unsigned hash()const{return uint32_t((a*0x3f79c8df37e0565bULL+b*0xb25b293df8394a5dULL)>>42);}
};
W read(){ string s;cin>>s;assert(s.size()==18);W r{};for(int i=0;i<9;++i){r.a=16*r.a+s[i]-'0';r.b=16*r.b+s[9+i]-'0';}return r;}
W target,A[21],P[38];
struct Cell {W v; int code,count;} ;
Cell H[1<<22];vector<Cell>lst[4];
int order[21],co[21][2];
struct Pair {W contrib;int x,y,cost;};
vector<Pair>options[21];
long long queries=0,leaves=0;
void pal(W v,int len,int code,int minj, int count) {
 if(len<=3)lst[len].push_back({-v,code,len});
 unsigned i=v.hash();
 while(H[i].count!=-1)i=(i+1)&((1<<22)-1);
 H[i]={v,code,len};
 if(len==4)return;
 for(int k=minj;k<76;k++){
   if(count && k==(minj^1))continue;
   if(minj==k && count==2)continue;
   pal(v+(k&1?-P[k/2]:P[k/2]),len+1,code*128+k+1,k,k==minj?count+1:1);
 }
}
void solution(int c,int d){
 cout<<"x";
 for(int i=0;i<21;++i)for(int j=0;j<2;++j)cout<<" "<<co[i][j];
 for(int z:{c,d})while(z){cout<<" "<<(z%128-1);z/=128;}
 cout<<endl;
}
void rec(W t,int j,int rem){
 if(j==21){
   ++leaves;
   if(!rem){if(t==W{})solution(0,0);return;}
   int left=max(0,rem-4);
   for(auto const&v:lst[left]){
    W y=t+v.v;unsigned i=y.hash();++queries;
    while(H[i].count!=-1){
     if(H[i].v==y&&H[i].count<=rem-left)solution(v.code,H[i].code);
     i=(i+1)&((1<<22)-1);
    }
   }
   if(left>0)for(int n=0;n<left;n++)for(auto const&v:lst[n]){
    W y=t+v.v;unsigned i=y.hash();++queries;
    while(H[i].count!=-1){
     if(H[i].v==y&&H[i].count<=rem-n)solution(v.code,H[i].code);
     i=(i+1)&((1<<22)-1);
    }
   }
   return;
 }
 int k=order[j];
 for(const auto&v:options[k]){
   if(v.cost>rem)break;
   co[k][0]=v.x;co[k][1]=v.y;
   rec(t+v.contrib,j+1,rem-v.cost);
 }
}
int main(){
 target=read();for(auto&c:A)c=read();for(auto&c:P)c=read();
 for(auto&c:H)c.count=-1;
 pal({},0,0,0,0);
 int w,idx=0;string row;
 while(cin>>w>>row&&w<=20){
  assert(w>=13);
  for(int j=0;j<21;j++){
   order[j]=j;
   int u=row[j]-'0';
   options[j].clear();
   for(int a=-2;a<=2;a++)for(int b=-2;b<=2;b++)if((a-b+5)%5==u)options[j].push_back({A[j].mult(-a-b),a,b,abs(a)+abs(b)-min(u,5-u)});
   sort(options[j].begin(),options[j].end(),[](const auto&u,const auto&v){return u.cost<v.cost;});
  }
  sort(order,order+21,[](int i,int j){return options[i][1].cost>options[j][1].cost;});
  rec(target,0,20-w);
  if(++idx%200==0)cerr<<idx<<" "<<leaves<<" "<<queries<<endl;
 }
 cout<<"end "<<idx<<" "<<leaves<<" "<<queries<<endl;
}
