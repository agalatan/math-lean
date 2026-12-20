#include <set>
// codex-2f29. Classify positive identity words through length 55.
#include "Split.hpp"
#include <fstream>
#include <queue>
map<int,int> ids;
vector<array<int,3>> witness;
map<array<int,3>,vector<pair<int,int>>> eqs;
int dep(int n){return 31-__builtin_clz(n);}
int prefix(int t,int i){return t>>(dep(t)-i);}
int suffix(int t,int i){return (1<<i)+(t&((1<<i)-1));}

vector<array<int,2>> transforms[2];
void load(){
 ifstream f("witness.txt");
 int k,t,c;set<int> indices;
 while(f>>k>>t>>c){
  if(!ids.count(k))ids[k]=ids.size();
  assert(t>1&&t<8192&&c>=1&&c<=4);
  witness.push_back({ids[k],t,c});
  for(int start=0;start<dep(t);start++)for(int stop=start+1;stop<=dep(t);stop++){
   int u=prefix(t,start),v=suffix(t,dep(t)-stop);
   int m=suffix(prefix(t,stop),stop-start);
   eqs[{ids[k],u,v}].emplace_back(m,c);
   for(int j=m;j>1;j/=2)indices.insert(j);
  }
  for(int j=t;j>1;j/=2)indices.insert(j);
 }
 assert(ids.size()==6&&witness.size()==965);
 for(auto j=indices.rbegin();j!=indices.rend();j++)transforms[*j%2].push_back({*j,*j/2});
}
string label(string w,string v=""){
 for(auto i=v.rbegin();i!=v.rend();++i)w+=string(4,*i);
 array<uint32_t,8192> x{};x[1]=1;
 for(char c:w)for(auto [i,j]:transforms[c-'a'])x[i]=(x[i]+x[j])%5;
 array<int,6> r{};
 for(auto [k,t,c]:witness)r[k]+=x[t]*c;
 string s;for(int a:r)s+=char('0'+a%5);
 return s;
}
struct node{int n[2]={-1,-1};bool dead=false;int fail=0;};
struct Auto{
 vector<node> g={node{}};
 void add(string s){
  int i=0;
  for(char c:s){
   int a=c-'a';
   if(g[i].n[a]<0){
    g[i].n[a]=g.size();
    g.emplace_back();
   }
   i=g[i].n[a];
  }
  g[i].dead=true;
 }
 void finish(){
   queue<int> q;q.push(0);
   while(q.size()){
    int i=q.front();q.pop();
    if(g[g[i].fail].dead)g[i].dead=true;
    for(int a:{0,1}){
     int z=i?g[g[i].fail].n[a]:0;
     int t=g[i].n[a];
     if(t<0)g[i].n[a]=z;
     else{g[t].fail=z;q.push(t);}
    }
   }
 }
 int run(string s){
  int i=0;for(char c:s){
    i=g[i].n[c-'a'];
    if(g[i].dead)return -1;
  }
  return i;
 }
};
Auto prefixA,suffixA;
bool zero_ideal(const string& w,const string& v){
 array<uint32_t,8192>x{},y{};x[1]=y[1]=1;
 for(char c:w)for(auto [i,j]:transforms[c-'a'])x[i]+=x[j];
 for(char c:v)for(auto [i,j]:transforms[c-'a'])y[i]+=y[j];
 for(auto &[key,terms]: eqs){
   int64_t s=0;for(auto [i,c]:terms)s+=c*(int64_t(x[i])-int64_t(y[i]));
   if(s%5)return false;
 }
 return true;
}
void setupauto(){
 ifstream f("../Checks/cut.txt"), skip("omitted.txt"); string w,v; int checked=0;
 set<string> omitted;
 while (skip >> w) omitted.insert(w);
 assert(omitted.size() == 216);
 while(f>>w>>v){
   if (omitted.count(w)) continue;
   if(v=="epsilon")v="";
   assert(w.size()<=27&&v.size()<w.size());
   assert(w.find_first_not_of("ab")==string::npos&&v.find_first_not_of("ab")==string::npos);
   assert(zero_ideal(w,v)&&value(w)==value(v)); ++checked;
   prefixA.add(w);
   reverse(w.begin(),w.end());suffixA.add(w);
 }
 assert(checked==5548); prefixA.finish();suffixA.finish();
}
void search(int len,string target=""){
 vector<pair<U,Id>> tab;
 int a=(len+1)/2,b=len-a;
 auto left=[&](auto&&self,int i,Id u,Q t,int k,int period)->void{
  if(i==a){tab.emplace_back(signature(t),u);return;}
  // Prefixes of lexicographically minimal rotations are prenecklaces.
  int minimum = i ? 1 + ((u >> (period-1)) & 1u) : 1;
  for(int g=minimum;g<=2;g++){
    int j=prefixA.g[k].n[g-1];if(prefixA.g[j].dead)continue;
    self(self,i+1,2*u+g-1,step(t,g),j,g>minimum?i+1:period);
  }
 };
 left(left,0,1,Q{},0,1);
 sort(tab.begin(),tab.end());
 vector<string> good;
 auto val=value(target);
 int hits=0,cyclic=0;
 auto right=[&](auto&&self,int i,Id u,Q t,int k)->void{
  if(i==b){
   U key=signature(t);
   auto it=lower_bound(tab.begin(),tab.end(),make_pair(key,Id(0)));
   for(;it!=tab.end()&&it->first==key;it++){
     hits++;
     string s=letters(it->second),v=letters(u);
     reverse(v.begin(),v.end()); s+=v;
     if(prefixA.run(s)<0)continue;
     if(target.empty()){
       // Do not use any rule longer than the entire circular word.
       if(len>=27&&prefixA.run(s+s)<0)continue;
       if(len<27){
         bool bad=false;
         for(int j=1;j<len;j++)if(prefixA.run(s.substr(j)+s.substr(0,j))<0)bad=true;
         if(bad)continue;
       }
       bool low=true;for(int j=1;j<len;j++)if(s.substr(j)+s.substr(0,j)<s)low=false;
       if(!low)continue;
     }
     cyclic++;
     if(value(s)==val)good.push_back(s);
   }
   return;
  }
  for(int g:{1,2}){
    int j=suffixA.g[k].n[g-1];if(suffixA.g[j].dead)continue;
    Q p=t;for(int m=0;m<4;m++)p=step(p,g);
    self(self,i+1,2*u+g-1,p,j);
  }
 };
 right(right,0,1,proj(target),0);
 if(len<=45)assert(good.size()==size_t(len==45?26:0));
 int exceptional=0;
 for(auto &s:good){
   if(len==45)assert(s.substr(9)==s.substr(0,36));
   auto t=label(s,target);
   if(t!="000000")++exceptional;
   cout<<len<<" "<<s<<" "<<t<<endl;
 }
 if(len<=45)assert(exceptional==(len==45?24:0));
 cerr<<len<<" heads="<<tab.size()<<" hits="<<hits<<" cyclic="<<cyclic<<" good="<<good.size()<<endl;
}
int main(){
 readTable();setup();load();
 setupauto();
 for(int n=55;n>0;n-=5)search(n);
}
