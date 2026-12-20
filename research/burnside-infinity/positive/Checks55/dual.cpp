#include <cassert>
#include <vector>
#include <cstdint>
#include <iostream>
#include <string>
#include <algorithm>
using namespace std;
using P=vector<uint8_t>;
const string u="bbbaabbbababbbaabbbababbaaabbababb",v="ababbaaabbababbbaabbbababbbaa";
int D,L;
vector<P> piv;
vector<int> todo;
P eval(string w){
 P p(L);p[1]=1;
 int x=2;
 for(char c:w){
   for(int i=min(x,L/2)-1;i>=1;i--){
     int j=2*i+(c-'a');
     p[j]=(p[j]+p[i])%5;
   }
   x=min(L,2*x);
 }
 return p;
}
int reduce(P& p,int st){
  for(int i=st;i<L;i++)if(p[i]){
    auto& q=piv[i];if(q.empty())return i;
    uint8_t c=5-p[i];
    for(int j=i;j<L;j++)p[j]=(p[j]+c*q[j])%5;
  }
  return 0;
}
void add(P p,int st=1){
 int z=reduce(p,st);
 if(z){
   int c=1;while(p[z]*c%5!=1)c++;
   for(int j=z;j<L;j++)p[j]=(p[j]*c)%5;
   piv[z]=std::move(p);
   if(z<L/2)todo.push_back(z);
 }
}
int main(int argc,char**argv){
 assert(argc>=3);D=stoi(argv[1]);L=2<<D;piv.resize(L);
 P a=eval(u),b=eval(v);for(int i=1;i<L;i++)a[i]=(a[i]+5-b[i])%5;
 for(int k=1;k<=stoi(argv[2]);k++){
  for(int j=0;j<(1<<k);j++){
   string w;for(int i=0;i<k;i++)w+=char('a'+(j>>i&1));bool m=true;
   for(int i=1;i<k;i++)if(w.substr(i)+w.substr(0,i)<=w)m=false;
   if(!m)continue;
   P p=eval(w+w+w+w+w);p[1]=0;add(std::move(p));
  }
  while(!todo.empty()){
   int z=todo.back();todo.pop_back();auto& p=piv[z];
   for(int i=0;i<2;i++)for(int x=0;x<2;x++){
    P q(L);
    for(int j=z;j<L/2;j++) if(p[j]){
      int t=i==0?2*j+x:j+((1+x)<<(31-__builtin_clz(j)));
      q[t]=p[j];
    }
    add(std::move(q),z*2-(i?z:0));
   }
  }
  auto r=a;
  int i=reduce(r,1);
  cout<<D<<" "<<k<<" "<<i<<" "<<count_if(piv.begin(),piv.end(),[](auto& p){return p.empty();})-1<<endl;
  if(!i)break;

  if(k==8){

    for(int q : {1239,1365,1399,4757,5483,4949}){
      P f(L); f[q]=1;
      assert(piv[q].empty());
      for(int t=q-1;t>=1;t--)if(!piv[t].empty()){
        for(int j=t+1;j<=q;j++)f[t]=(f[t]+25-piv[t][j]*f[j])%5;
      }
      for(int t=1;t<=q;t++)if(f[t])cerr<<q<<" "<<t<<" "<<int(f[t])<<"\n";
    }
  }
 }
}
