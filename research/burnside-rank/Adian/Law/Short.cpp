#ifdef NDEBUG
#error Enable assertions
#endif
#include <cassert>
#include <array>
#include <iostream>
#include <vector>
#include <string>
#include <map>
#include <unordered_map>
#include <algorithm>
#include <sstream>
using namespace std;
struct Word { int start; string digits; };
template<class F> void walk(const Word &w,F visit) {
    for (int j=0;j<5;++j) for (int k=0;k<int(w.digits.size());++k)
        visit(w.start^(k&1),w.digits[k]-'0');
}
using Row=map<int,int>;
void add(Row& r,int p,int d){
  int a=((r[p]+d)%5+5)%5;
  if(a)r[p]=a;else r.erase(p);
}
void subtract(Row& r,const Row&a,int c){for(auto [k,v]:a)add(r,k,-c*v);}
#include "OrbitFold.hpp"
using namespace OrbitFold;
struct Basis{
  unordered_map<int,vector<pair<int,int>>> piv;
  bool insert(Row r,bool save=true){
    const int inv[]={0,1,3,2,4};
    while(!r.empty()){
      auto [q,c]=*r.rbegin();
      auto a=piv.find(q);
      if(a==piv.end()){
        if(!save)return true;
        auto &v=piv[q];
        for(auto [i,u]:r)v.emplace_back(i,u*inv[c]%5);
        return true;
      }
      for(auto [i,u]:a->second)add(r,i,-c*u);
    }
    return false;
  }
};
Word encode(const string&s){
  int c=-1;string a;
  for(char z:s){
    int i=(z=='x'||z=='X')?0:1,d=z=='x'||z=='y'?1:4;
    if(i==c){int e=(d+a.back()-'0')%5;assert(e);a.back()=char('0'+e);}
    else{c=i;a+=char('0'+d);}
  }
  assert(c==1 && a.size()%2==0);
  return {0,a};
}
vector<Word> selected(){
 string s;vector<Word> ans;
 while(getline(cin,s))if(s.substr(0,6)=="basis "){
    string u,v;int z;istringstream(s)>>u>>z>>v;
    if(z>564)ans.push_back(encode(v));
 }
 assert(ans.size()==31);return ans;
}
vector<int> points(){
 vector<int> xs;xs.reserve(filled/2);
 vector<unsigned char> color(graph.size(),0);
 vector<int> todo{root(0)/5};todo.reserve(live);color[todo[0]]=1;
 for(size_t j=0;j<todo.size();j++){
   int i=todo[j];
   for(int k=0;k<5;k++)if(graph[i].next[k]>=0){
     if(color[i]==1)xs.push_back(5*i+k);
     int l=root(graph[i].next[k])/5;
     if(!color[l]){color[l]=3-color[i];todo.push_back(l);}
     assert(color[l]+color[i]==3);
   }
 }
 assert(int(todo.size())==live&&int(xs.size())*2==filled);
 return xs;
}
bool cycle(int p,const Word&w,Row &r){
 int x=p;
 for(int k=0;k<5;k++)for(int i=0;i<int(w.digits.size());i++){
   int q=rot(x,w.digits[i]-'0');
   int l=graph[q/5].next[q%5];
   if(l<0)return false;
   x=root(l);
 }
 if(x!=p)return false;
 r.clear();walk(w,[&](int c,int d){int q=rot(x,d);
   if(!c){add(r,x,1);add(r,q,-1);}x=cross(q,false);
 });
 assert(x==p);
 return true;
}
void check(int n,const vector<Word>&laws){
 audit();auto pts=points();Basis b;Row r;
 int count=0;
 for(auto &w:laws)for(int p:pts)if(cycle(p,w,r)){count++;b.insert(r);}
 int rk=b.piv.size();assert(count==5*rk);int nonzero=0;
 vector<Row> independent;
 string names;
 for(int len:{2,4})for(int i=0;i<(1<<(2*len));i++){
   string a;for(int j=0;j<len;j++)a+=char('1'+((i>>(2*(len-1-j)))&3));
   if(len==4&&a.substr(0,2)==a.substr(2))continue;
   assert(cycle(root(0),Word{0,a},r));
   if(b.insert(r,false)){
      nonzero++;independent.push_back(r);names+=" "+a;
   }
 }
 for(auto &v:independent)b.insert(v);
 cout<<"radius "<<n<<" rank "<<freeRank()<<" closed "<<count<<" span "<<rk<<" individual "<<nonzero<<" extra "<<int(b.piv.size())-rk<<endl;
 assert(nonzero==156&&int(b.piv.size())-rk==156);
 static string old;
 if(old.empty()){old=names;cout<<"candidates"<<names<<endl;}
 assert(names==old);
}
int main(int argc,char**argv){
 assert(argc==2);int limit=atoi(argv[1]);assert(4<=limit && limit<=10);
 if(limit==10)graph.reserve(33000000);
 auto laws=selected();assert(fresh()==0);assert(cross(0)==5);
 for(int n=1;n<=limit;n++){
   for(int i=0;i<(1<<(2*n));i++){
     string a,d;
     for(int j=0;j<n;j++){int t=(i>>(2*j))&3;a+=char('1'+t);d=char('4'-t)+d;}
     for(int c=0;c<=1;c++)if(make_pair(c,a)<=make_pair(c^((n-1)&1),d))fold({c,a});
   }
   if(n>=4)check(n,laws);
 }
}
