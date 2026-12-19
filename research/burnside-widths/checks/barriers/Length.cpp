// Length.cpp
#include <bits/stdc++.h>
using namespace std;
string alphabet="xXyY";
string rawtarget="YxyXYXyxYxyxYXyXYxyxYXyxYxyXYXyyxYYxyxYXyXYxyXYXyxYxyXYXyXYxyxYXyXXyxxYxyxxYxxyxYxyxYXXyxYxxyxYXXyxY";
string relstring="X Y Xy XY XXy XXY Xyy XYY XXyy XXYY XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY";
const int cost[10]={0,1,2,2,1,0,1,2,2,1};
inline bool same(int i,int j){return (i<5)==(j<5);}
inline int iv(int i){return i<5?5-i:15-i;}
inline int comb(int i,int j){assert(same(i,j));int z=(i+j)%5;return z==0?0:(i<5?z:z+5);}
string invert(string a){reverse(a.begin(),a.end());for(char&c:a)c=iv(c);return a;}
string tostring(const string&s){string r;for(char c:s)r+=string(cost[int(c)],alphabet[2*(c>5)+(c%5>2)]);return r;}
string togroup(string s){
 string ans;
 for(char c:s){
  int i=alphabet.find(c),u=(i/2)*5+(i%2?4:1);
  if(!ans.empty()&&same(ans.back(),u)){u=comb(ans.back(),u);ans.pop_back();}
  if(u)ans+=char(u);
 }
 while(ans.size()>1&&same(ans.front(),ans.back())){int f=comb(ans.front(),ans.back());ans=ans.substr(1,ans.size()-2);if(f)ans+=char(f);}
 return ans;
}
int len(const string&s){int r=0;for(int c:s)r+=cost[c];return r;}
string minrotation(const string&s){
 string t=s+s;
 int n=s.size(),a=0;for(int i=1;i<n;i++)if(t[i]<=t[a]&&memcmp(&t[i],&t[a],n)<0)a=i;
 return t.substr(a,n);
}
string canon(const string&s){return min(minrotation(s),minrotation(invert(s)));}
int cap,baseCost;
deque<const string*> wr;
unordered_set<string> states;
vector<long> sizes(200);
int curr;
long long trials=0,passed=0;
void got(const string&v){
 auto w=canon(v);passed++;
 auto [it,ok]=states.insert(w);if(!ok)return;
 int d=len(w);assert(d<=cap);int j=wr.size();
 wr.push_back(&*it);++sizes[d];
 if(d<baseCost){cerr<<"Improvement to "<<d<<" "<<tostring(w)<<endl;exit(1);}
}
struct trie{trie *children[10]={};vector<string>terms;};
trie wants[100];
vector<string> small[100];
string connector;
void full(const string&u,const string&v,const string&c){
 ++trials;
 int l=0,r=0,w=0;
 char t[300];
 auto append=[&](int a){
   if(r>l&&same(t[r-1],a)){
    int b=t[--r];w-=cost[b];a=comb(a,b);
   }
   if(a){t[r++]=a;w+=cost[a];}
 };
 for(int i:u)append(i);
 for(int i:c)append(i);
 for(int i:v)append(i);
 for(int i=c.size();i>0;i--)append(iv(c[i-1]));
 while(l+1<r&&same(t[l],t[r-1])){
    int a=t[l++],b=t[--r],z=comb(a,b);w-=cost[a]+cost[b];if(z){t[r++]=z;w+=cost[z];}
 }
 if(w<=cap)got(string(t+l,r-l));
}
void connected(const string&u,const string&v,int rem){
 for(int i=1;i<=9;i++)if(i!=5)full(u,v,string(1,i));
 if(rem<0)return;
 // If the connector has at least two syllables and is minimal, no pair can cancel at either end.
 for(int i=1;i<=9;i++)if(i!=5){
   int a=same(i,u.back())?u.back():iv(u[0]),sum=comb(a,i);
   if(!sum)continue;
   int price=cost[i]+cost[sum]-cost[a];assert(price>=0);
   if(price>rem)continue;
   for(int j=1;j<=9;j++)if(j!=5){
     int b=same(j,v[0])?v[0]:iv(v.back()),z=comb(b,j);
     if(!z)continue;
     int fee=cost[j]+cost[z]-cost[b];assert(fee>=0);if(fee+price>rem)continue;
     auto gen=[&](auto&&self,int budget)->void{
       if(!same(connector.back(),j)){connector+=char(j);full(u,v,connector);connector.pop_back();}
       if(budget>=2)for(int k=1;k<=9;k++)if(k!=5&&!same(connector.back(),k)&&budget>=2*cost[k]){
        connector+=char(k);self(self,budget-2*cost[k]);connector.pop_back();
       }
     };
     connector=char(i);gen(gen,rem-price-fee);
   }
 }
}
int main(int argc,char**argv){
 cap=argc>1?atoi(argv[1]):118;assert(cap>=100&&cap<=129);
 string target=togroup(rawtarget);curr=-1;baseCost=len(target);assert(baseCost==100);got(target);
 vector<string> rels;
 stringstream ss(relstring);
 for(string s;ss>>s;){
  auto r=togroup(s+s+s+s+s);auto m=togroup(s).size();
  for(size_t t=0;t<m&&r.size();t++){
    rels.push_back(r);rels.push_back(invert(r));r=r.substr(1)+r[0];
  }
 }
 for(int gap=0;gap<=cap-baseCost;gap++){
  for(auto&v:rels){
    int d=len(v),k=0,m=v.size();trie *p=&wants[gap];
    if(d<=gap+2)small[gap].push_back(v);
    while(k+1<m&&d-cost[int(v[0])]-cost[int(v[m-1-k])]-2>gap){
      int a=v[m-1-k];auto &q=p->children[iv(a)];
      if(!q)q=new trie();
      p=q;++k;d-=2*cost[a];
    }
    p->terms.push_back(v);
  }
 }
 for(curr=0;curr<wr.size();curr++){
  if(curr%100000==0)cerr<<"Now "<<curr<<"/"<<wr.size()<<" "<<len(*wr[curr])<<" t="<<clock()/(double)CLOCKS_PER_SEC<<"\n";
  auto u=*wr[curr];int gap=cap-len(u);assert(gap>=0);
  for(int j=0;j<u.size();j++){
   auto *p=&wants[gap];int i=0;
   while(p){
      for(auto&v:p->terms)full(u,v,"");
      assert(i<u.size());p=p->children[(int)u[i++]];
   }
   for(auto&v:small[gap])connected(u,v,gap-len(v));
   rotate(u.begin(),u.begin()+1,u.end());
  }
 }
 for(int i=0;i<200;i++)if(sizes[i])cerr<<i<<" "<<sizes[i]<<endl;
 if(cap==118)assert(wr.size()==2741911);
 cerr<<"Done "<<wr.size()<<" "<<trials<<" "<<passed<<" t="<<clock()/(double)CLOCKS_PER_SEC<<endl;
}
