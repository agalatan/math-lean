// codex-2f29. Relative lower exponent-5 central tower above R(2,5).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
#include <set>
#include <map>
#include <utility>
#include <chrono>
using namespace std;
using B=uint8_t;
using Vec=vector<B>;
using W=vector<int>;
using Clock=chrono::steady_clock;
const string U="bbbaabbbababbbaabbbababbaaabbababb",V="ababbaaabbababbbaabbbababbbaa";
int id(int i,int j){return j*(j-1)/2+i-1;}
string str(const Vec&v,int start=0){string s;for(int i=start;i<int(v.size());i++)s+=char('0'+v[i]);return s;}
W word(string w){W z;for(char c:w)z.push_back(c-'a'+1);return z;}
vector<string> roots(int k){
 vector<string> ans;
 for(int u=0;u<(1<<k);u++){
   string w;for(int i=k-1;i>=0;i--)w+=char('a'+(u>>i&1));bool first=true;
   for(int i=1;i<k;i++)if(w>=w.substr(i)+w.substr(0,i)){first=false;break;}
   if(first)ans.push_back(w);
 }
 return ans;
}
struct Lin{
 int d,rank=0;
 vector<Vec> rows;
 Lin(int d):d(d),rows(d){}
 void add(Vec p){
   for(int i=0;i<d;i++)if(p[i]){
     if(rows[i].empty()){
       int c=1;while(p[i]*c%5!=1)c++;
       for(int j=i;j<d;j++)p[j]=p[j]*c%5;
       rows[i]=std::move(p);rank++;return;
     }
     int c=5-p[i];for(int j=i;j<d;j++)p[j]=(p[j]+c*rows[i][j])%5;
   }
 }
 vector<Vec> null(){
   vector<Vec> z;
   for(int i=0;i<d;i++)if(rows[i].empty()){
     Vec t(d);t[i]=1;
     for(int j=i-1;j>=0;j--)if(!rows[j].empty()){
       int a=0;
       for(int l=j+1;l<=i;l++)a+=rows[j][l]*t[l];
       t[j]=(5-a%5)%5;
     }
     z.push_back(std::move(t));
   }
   assert(int(z.size())==d-rank);return z;
 }
};
struct PC{
 int n=34,d=595;
 vector<W> h;
 set<int> def;
 PC():h(d){
   int i,j,l,k;ifstream f("in.txt");
   while(f>>i>>j>>l)while(l--){f>>k;assert(k>j&&k<=n);h[id(i,j)].push_back(k);}
   set<int> seen;
   for(int a=1;a<=n;a++)for(int b=a+1;b<=n;b++){
     auto &r=h[id(a,b)];
     if(r.size()==1&&seen.insert(r[0]).second)def.insert(id(a,b));
   }
   assert(def.size()==32);
 }
 struct Pair{Vec x,y;};
 void put(Pair&p,int i)const{
   int start=n+1;
   auto&x=p.x;auto&y=p.y;
   for(int j=i+1;j<=n;j++)if(x[j]){
     int t=id(i,j);
     y[t]=(y[t]+x[j])%5;
     if(!h[t].empty()&&start>j)start=j;
   }
   int q=id(i,i);
   bool carry=(++x[i]==5);
   if(carry){x[i]=0;y[q]=(y[q]+1)%5; if(!h[q].empty())start=i+1;}
   if(start<=n){
     Vec tmp(x.begin()+start,x.end());fill(x.begin()+start,x.end(),0);
     if(carry)for(int a:h[q])put(p,a);
     for(int j=start;j<=n;j++)for(int a=0;a<tmp[j-start];a++){
       put(p,j);for(int b:h[id(i,j)])put(p,b);
     }
   }
 }
 Pair col(const W &w,int extra=-1)const{
   Pair p={Vec(n+1),Vec(d)};
   if(extra>=0)p.y[extra]++;
   for(int a:w)put(p,a);
   return p;
 }
 W rule(int i,int j)const{W w={i,j};for(int a:h[id(i,j)])w.push_back(a);return w;}
 void extend(int step,int K){
   Lin A(d);int checks=0;
   for(int t:def){Vec a(d);a[t]=1;A.add(a);}
   assert(A.rank==n-2);
   auto compare=[&](Pair a,Pair b){
     assert(a.x==b.x);checks++;
     for(int i=0;i<d;i++)a.y[i]=(a.y[i]+5-b.y[i])%5;
     A.add(std::move(a.y));
   };
   for(int i=1;i<=n;i++){
     if(!h[id(i,i)].empty()){
        W u=h[id(i,i)],v=u;u.push_back(i);v.insert(v.begin(),i);
        compare(col(u),col(v));
     }
     for(int j=i+1;j<=n;j++){
       W u=h[id(i,i)],v=rule(i,j);u.insert(u.begin(),j);v.insert(v.end(),4,i);
       compare(col(u,id(i,i)),col(v,id(i,j)));
       u=h[id(j,j)];u.push_back(i);v=rule(i,j);v.insert(v.begin(),4,j);
       compare(col(u,id(j,j)),col(v,id(i,j)));
       for(int k=j+1;k<=n;k++){
         u=rule(j,k);u.push_back(i);v=rule(i,j);v.insert(v.begin(),k);
         compare(col(u,id(j,k)),col(v,id(i,j)));
       }
     }
   }
   cerr<<"stage "<<step<<" pc "<<n<<" checks "<<checks<<" relations "<<d-A.rank<<endl;
   for(int k=1;k<=K;k++){
     for(auto&w:roots(k)){
       auto p=col(word(w+w+w+w+w));assert(p.x==Vec(n+1));
       A.add(std::move(p.y));
     }
     if(!step)cout<<"after "<<k<<" remain "<<d-A.rank<<endl;
   }
   auto z=A.null();
   cerr<<"next "<<z.size()<<endl;
   set<int> fresh;
   for(int a=0;a<d;a++)if(A.rows[a].empty())fresh.insert(a);
   assert(fresh.size()==z.size());
   for(int t:def)for(auto&f:z)assert(!f[t]);
   for(int t=0;t<d;t++)for(size_t l=0;l<z.size();l++)
     for(int a=0;a<z[l][t];a++)h[t].push_back(n+1+l);
   def.insert(fresh.begin(),fresh.end());
   n+=z.size();d=n*(n+1)/2;h.resize(d);
 }
 void dump(int step){
   ofstream out("group"+to_string(step)+".txt");
   out<<n<<"\n";
   for(int i=1;i<=n;i++)for(int j=i;j<=n;j++)if(!h[id(i,j)].empty()){
     out<<i<<" "<<j<<" "<<h[id(i,j)].size();
     for(int a:h[id(i,j)])out<<" "<<a;
     out<<"\n";
   }
   ofstream co("coords"+to_string(step)+".txt");
   for(auto&w:roots(9))co<<w<<" "<<str(col(word(w+w+w+w+w)).x,35)<<"\n";
   if(!h[id(1,1)].empty()||!h[id(2,2)].empty())return;
   string t=U;for(auto p=V.rbegin();p!=V.rend();p++)t+=string(4,*p);
   auto x=col(word(t)).x;assert(str(x,1).substr(0,34)==string(34,'0'));
   co<<"UV "<<str(x,35)<<"\n";
   cout<<"step "<<step<<" n "<<n<<" UV "<<str(x,35)<<endl;
 }
};
#ifndef AS_LIBRARY
int main(int argc,char**argv){
 assert(argc>=2);PC pc;
 for(int i=0;i<stoi(argv[1]);i++){
  int old=pc.n;pc.extend(i,argc>2?stoi(argv[2]):8);pc.dump(i+1);
  if(pc.n==old||pc.n>180)break;
 }
}
#endif
