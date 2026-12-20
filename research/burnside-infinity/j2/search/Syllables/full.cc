#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <queue>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
vector<string> roots;
string j2="214444131141441111434414113412114244";
string jone="111141441411434412113421424413114444";
char mult_[5][5];
int inv_[5]={0,1,3,2,4};
string canon(string s){
 if(s.empty())return s;
 int n=s.size();string best(n,'5');
 for(int k=0;k<2;k++){
  auto d=s+s;
  for(int i=0;i<n;++i){
   const char *u=mult_[inv_[d[i]-48]], *v=mult_[inv_[d[i+1]-48]];bool better=false;
   for(int j=0;j<n;j++){
    char c=(j%2?v:u)[d[i+j]-48];
    if(!better&&c>best[j])break;
    if(c<best[j])better=true;
    best[j]=c;
   }
  }
  reverse(s.begin(),s.end());
 }
 return best;
}
void append(string &z,int &start,int letter,int p){
 if(!z.empty()&& ((start+int(z.size())-1)%2)==letter){
  p=(p+z.back()-48)%5;
  z.pop_back();
 }
 if(p==0)return;
 if(z.empty())start=letter;
 z+=char(p+48);
}
string cyclic(string s){
 int i=0,n=s.size();
 while(n-2*i>1&&(n%2)){
  int sum=(s[i]+s[n-1-i]-96)%5;
  if(sum){s[i]=48+sum;return s.substr(i,n-2*i-1);}
  ++i;
 }
 if(n-2*i==1)return string(4,'0');
 return s.substr(i,n-2*i);
}
string shear(string s,int first,int k,int power){
 string z;int t=0;
 for(int i=0;i<(int)s.size();++i){
  if(i%2!=first){append(z,t,i%2,s[i]-48);continue;}
  int p=(s[i]-48)*power%5;
  if(p<=2)for(int j=0;j<p;j++){append(z,t,first,1);append(z,t,1-first,k);}
  else for(int j=0;j<5-p;j++){append(z,t,1-first,5-k);append(z,t,first,4);}
 }
 return cyclic(z);
}
struct Node{int from,i,m,k;string w;};
vector<Node> rec;
unordered_map<string,int> visited;
int cap,limit;
priority_queue<pair<int,int>> q;
int weight(string s){
 int a=0,b=0,n=s.size();
 for(int i=0;i<n;i++)if(s[i]=='2'||s[i]=='3') ++(i%2?a:b);
 return n+min(a,n/2-a)+min(b,n/2-b);
}
void trace(int k){
 vector<int> p;
 while(k>=0){p.push_back(k);k=rec[k].from;}
 reverse(p.begin(),p.end());
 for(auto i:p){auto x=rec[i];if(x.from==-1)cout<<"root "<<roots[x.m]<<endl;cout<<x.i<<" "<<x.m<<" "<<x.k<<" "<<x.w<<endl;}
}
int best=36;
int style=0;
void insert(string v,int p,int i,int m,int k){
 if(v.size()>cap)return;
 assert(v.empty()||v[0]!='0');
 assert(v.size()%2==0);
 auto c=canon(v);
 if(!visited.emplace(c,rec.size()).second)return;
 int t=rec.size();rec.push_back({p,i,m,k,c});
 if(int(v.size())<best||weight(c)<42||c==jone){
  cout<<"new "<<v.size()<<" after "<<rec.size()<<endl;trace(t);best=v.size();if(best==0||c==jone)exit(0);
 }
 int score=style==1?weight(c):int(v.size())*3+weight(c);
 q.push({-score,t});
}
void nbr(string s,int idx){
 int n=s.size();string d=s+s;
 for(int m=2;2*m<=n;m+=2){
  int threshold=max(m,(5*m+n-cap-2+1)/2);
  if(style<=2)threshold=max(threshold,2*m);
  for(int i=0;i<n;i++){

   if(d[i]!=d[i+m]&&threshold>m)continue;
   int t=m;while(t<min(n,5*m)&&d[i+t]==d[i+t-m])t++;
   if(t<threshold)continue;
   int a=0;string v;
   for(int j=5*m-1;j>=t;j--)append(v,a,j%2,5-(d[i+j%m]-48));
   for(int j=t;j<n;j++)append(v,a,j%2,d[i+j]-48);
   insert(cyclic(v),idx,i,m,t);
  }
 }
 for(int f:{0,1})for(int k=1;k<=4;k++)for(int r=1;r<=4;r++){
  insert(shear(s,f,k,r),idx,f,-r,k);
 }
}
void startWord(const string &x){
 string z;int t=0;
 for(int k=0;k<5;k++)for(char c:x)append(z,t,(c|32)=='b',c>='a'?1:4);
 for(int i=0;i<j2.size();++i)append(z,t,i%2,j2[i]-48);
 auto v=cyclic(z);
 if(v.size()>cap)return;
 insert(v,-1,-1,int(roots.size()),0);
 roots.push_back(x);
}
void grow(string x,int n){
 if(x.size()==n){startWord(x);return;}
 for(char c:string("aAbB"))if(x.empty()||x.back()!=(c^32))grow(x+c,n);
}
int main(int argc,char**argv){
 cap=50;limit=600000;style=0;
 for(int i=1;i<=4;++i)for(int j=1;j<=4;++j)mult_[i][j]=48+i*j%5;
 for(int i=1;i<=12;++i)grow("",i);
 cout<<"initial "<<roots.size()<<" "<<rec.size()<<endl;
 int n=0;
 while(!q.empty()){
  auto t=q.top();q.pop();
  nbr(rec[t.second].w,t.second);
  if(++n%100000==0)cout<<"progress "<<n<<" "<<rec.size()<<" "<<rec[t.second].w.size()<<endl;
  if(rec.size()>=limit)break;
 }
 int hist[101]={},hs[101]={};for(const auto& a:rec){hist[weight(a.w)]++;hs[a.w.size()]++;}for(int i=1;i<=100;i++)if(hist[i]||hs[i])cout<<i<<" "<<hist[i]<<" "<<hs[i]<<endl;cout<<"end "<<n<<" "<<rec.size()<<" "<<q.size()<<endl;
}
