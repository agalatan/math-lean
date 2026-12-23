#include "group.hpp"
#include "short.hpp"
using Placement=map<W,vector<pair<int,int>>>;
struct Roots{
  Placement pp;
  vector<W> word;
  void add(W w){
   int l=w.size(), n=word.size()+1;
   word.push_back(w);
   for(int k=0;k<l;k++)for(int dir:{1,-1}){
     W t(l);
     for(int i=0;i<l;i++)t[i]=((5+dir)*w[(l+k+dir*i)%l])%5;
     int h=by(t[0],t[1],k&1);
     for(int i=0;i<l;i++)t[i]=t[i]*recip(coeff(h,i&1))%5;
     pp[t].emplace_back(h,dir*n);
   }
  }
  void collect(){
   string name;
   while(cin>>name){
     W w;assert(name.size()==2||name.size()==4||name.size()==6);
     for(char c:name){assert(c>='1'&&c<='4');w.push_back(c-'0');}
     add(w);
   }
   assert(word.size()==116);
  }
};
constexpr Edge PAD=10000;
string spelling(W w){string s;for(int x:w)s+=char('0'+x);return s;}
void chars(const Roots& laws){
 Trail path;Basis basis;
 int lawsN=laws.word.size();
 vector<int> can(lawsN+1);
 for(int h=0;h<int(vv.size());h++)if(vv[h].up<0&&vv[h].deg>=3){
   auto& v=vv[h];
   Ref u=Ref(h)*32;
   for(int p=0;p<5;p++)if(v.port(p)>=0)
    for(int q=0;q<5;q++)if(v.port(q)>=0&&q!=p){
      int a=(5+q-p)%5;Ref z=cross(u,q);
      for(int b=1;b<5;b++){
        if(cross(z,(v.side+b)%5)<0)continue;
        int s=by(recip(a),recip(b),0);
        for(auto& [w,trans]:laws.pp){
          if(!path.walk(u,p,a,b,w,u))continue;
          for(auto [t,l]:trans){
            Row r;
            for(auto [edge,d]:path.row(prod(t,s)))r[edge+PAD]=d;
            r[abs(l)]=l>0?4:1;
            basis.insert(r);can[abs(l)]++;
          }
        }
      }
    }
 }
 int rk=0,unseen=0;
 for(int i=1;i<=lawsN;i++){
   if(!can[i])unseen++;
   if(!basis.table.count(i))continue;
   rk++;
   cout<<"relation";
   for(auto [j,k]:basis.table.at(i))cout<<" "<<k<<"*"<<spelling(laws.word[j-1]);
   cout<<endl;
 }
 cout<<"terms "<<lawsN<<" unseen "<<unseen<<" relations "<<rk<<" rank "<<lawsN-rk<<" equations "<<basis.table.size()<<endl;
}
int main(int argc,char**argv){
 assert(argc>=2);int limit=atoi(argv[1]);assert(limit>=4&&limit<=13);
 Roots laws;laws.collect();
 if(limit==13){vv.reserve(1u<<27);hubs.reserve(6000000);}else if(limit==12)vv.reserve(34000000);
 init();
 for(int n=1;n<=limit;n++){
   inputs(n);
   if(n<6)continue;
   cout<<"n "<<n;
   audit();chars(laws);
 }
 for(int n=1;n<=limit;n++)inputs(n,true);
}
