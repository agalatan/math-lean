// Phase.cpp
#include <bits/stdc++.h>
using namespace std;
using Row=array<int8_t,20>;
Row decode(string a){
 Row r;assert(a.size()==r.size());
 for(int i=0;i<20;i++)r[i]=a[i]=='a'?10:a[i]-48;
 return r;
}
Row add(Row a,const Row&b,int s=1){
 for(int i=0;i<20;i++){int t=a[i]+s*b[i];if(t<0)t+=11;if(t>=11)t-=11;a[i]=t;}
 return a;
}
struct Key{uint64_t operator()(const Row&a)const{uint64_t r=0;for(int u:a)r=r*31+u;return r;}};
Row rows[5][32][25][25],T[5];
int idx[10];
int main(){
 ifstream f("phaseinput");string a;for(auto& x:idx){f>>x;assert(f&&x>=11&&x<=31);}
 for(int b=0;b<5;b++){
   f>>a;T[b]=decode(a);
   for(int i:idx)for(auto &u:rows[b][i])for(auto&w:u){f>>a;w=decode(a);}
 }

 assert(f);
 int count=0,survived=0;
 for(int i:idx){
  unordered_map<Row,vector<int>,Key> d;
  for(int p=0;p<25;p++)for(int q=0;q<25;q++){
    unordered_set<Row,Key> vals;
    for(int x=0;x<25;x++)for(int y=0;y<25;y++)vals.insert(add(rows[2][i][p][x],rows[2][i][q][y],-1));
    for(auto&u:vals)d[u].push_back(p*25+q);
  }
  for(int j:idx)if(i<=j){
    set<array<int,4>> jobs;
    for(int r=0;r<25;r++)for(int s=0;s<25;s++)
    for(int x=0;x<25;x++)for(int y=0;y<25;y++){
      auto t=add(add(T[2],rows[2][j][r][x],-1),rows[2][j][s][y]);
      auto it=d.find(t);if(it!=d.end())for(int k:it->second)jobs.insert({k/25,k%25,r,s});
    }
    count+=jobs.size();
    for(auto [p,q,r,s]:jobs){
  vector<array<int,4>> sol[5];
  for(int b=0;b<5;b++){
   unordered_multimap<Row,pair<int,int>,Key>d;
   for(int x=0;x<25;x++)for(int y=0;y<25;y++)d.emplace(add(rows[b][i][p][x],rows[b][i][q][y],-1),make_pair(x,y));
   for(int x=0;x<25;x++)for(int y=0;y<25;y++){
    auto u=add(add(T[b],rows[b][j][r][x],-1),rows[b][j][s][y]);
    auto [l,m]=d.equal_range(u);
    for(;l!=m;l++)sol[b].push_back({l->second.first,l->second.second,x,y});
   }
  }
  bool ok=false;
  for(auto&u:sol[2])for(auto&v:sol[3]){
    auto rec=[&](auto &self,int b,array<int,4>w)->void{
     if(ok)return;if(b==5){
       for(int t=0;t<4;t++)if((w[t]+u[t]/5+v[t]/5)%5)return;
       ok=true;return;
     }
     if(b==2){self(self,4,w);return;}
     for(auto&z:sol[b]){
       auto y=w;bool good=true;
       for(int t=0;t<4;t++){if((z[t]-u[t]-(b-2)*(v[t]-u[t]))%5)good=false;y[t]+=z[t]/5;}
       if(good)self(self,b+1,y);
     }
    };
    rec(rec,0,{});
  }

   if(ok){survived++;cout<<i<<" "<<j<<" "<<p<<" "<<q<<" "<<r<<" "<<s<<endl;}
    }
  }
 }
 cout<<"First-line candidates "<<count<<", simultaneous survivors "<<survived<<endl;
 assert(count>0&&survived==0);
}
