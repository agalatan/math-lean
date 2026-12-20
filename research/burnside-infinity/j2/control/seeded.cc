#define main search_last
#include "search.cc"
#undef main
#include <queue>
#include <unordered_map>
struct node{string s;int p;move_t step;};
vector<node> data1;
void printPath(int k){if(k<0)return;node& d=data1[k];printPath(d.p);cout<<d.s<<" "<<d.step.i<<" "<<d.step.r<<" "<<d.step.k<<endl;}
int main(int argc,char**argv){
 cap=stoi(argv[1]);
 unordered_map<string,int> dist;
 priority_queue<pair<int,int>> q;
 int limit=stoi(argv[2]);
 int weight=100;
 int n=stoi(argv[3]);
 auto put=[&](string v,int k,move_t m,int d){
   if(v.size()>cap || d>=100*(n+1))return;
   auto tag=norm(v);auto [it,ok]=dist.emplace(tag,d);
   if(!ok&&it->second<=d)return;
   it->second=d;
   int t=data1.size();
   q.push({-d,t});data1.push_back({v,k,m});
 };
 vector<string> w{""};
 for(int i=1;i<=10;i++){
   vector<string> v;
   for(auto r:w)for(char c:string("aAbB"))if(r.empty()||c!=(r.back()^32)){
      v.push_back(r+c);
      auto x=red(fifth(r+c)+J);
      put(x,-1,{-1,0,r+c},101);
   }
   swap(w,v);
 }
 cout<<"Seed count "<<data1.size()<<endl;
 while(!q.empty()){
  auto t0=q.top();q.pop();int z=-t0.first,k=t0.second;
  auto s=data1[k].s;
  if(dist[norm(s)]!=z)continue;
  if(s.empty()){cout<<"win "<<z<<" after "<<data1.size()<<endl;printPath(k);return 0;}
  int c=s.size()<42||z>=n*100?0:cap-s.size();
  nbr(s,c,[&](string v,move_t m){
   edges++;
   put(v,k,m,z+1+(v.size()>s.size()?weight:0));
  });
  if(data1.size()>limit){cout<<"limit ";break;}
 }
 cout<<"end "<<cap<<" states "<<data1.size()<<" edges "<<edges<<endl;
}
