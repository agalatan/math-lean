#include <string>
#include <vector>
#include <algorithm>
#include <iostream>
#include <unordered_set>
#include <cassert>
using namespace std;
string J="aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
string inv(string s){reverse(s.begin(),s.end());for(char& c:s)c^=32;return s;}
string rot(const string& s,int j){return s.substr(j)+s.substr(0,j);}
string red(string s){
 int n=0;for(char c:s){
  if(n && (s[n-1]^32)==c)--n;else s[n++]=c;
 }
 int i=0;while(i*2<n&&(s[i]^32)==s[n-1-i])i++;
 return s.substr(i,n-i*2);
}
int booth(const string &x){
 int n=x.size()/2;
 int i=0,j=1,k=0;while(i<n&&j<n&&k<n){
  if(x[i+k]==x[j+k])k++;
  else if(x[i+k]>x[j+k]){i+=k+1;if(i==j)++i;k=0;}
  else{j+=k+1;if(i==j)++j;k=0;}
 }
 return min(i,j);
}
string norm(const string& s){
 auto d=s+s; return d.substr(booth(d),s.size());
}
string fifth(string r){return r+r+r+r+r;}
struct move_t {int i,k;string r;};
template<class F> void nbr(const string &s,int growth,F f){
 int n=s.size();string d=s+s;
 for(int m=1;5*m<=2*n+growth;m++){
  int need=max(m,(5*m-growth+1)/2);
  for(int i=0;i<n;i++){
   if(d[i+n-1]==d[i+m-1] && (i!=0 || n%m!=0 || s.compare(0,n-m,s,m,n-m)))continue;
   if(d[i+m]!=d[i] && need>m) continue;
   if((d[i+m-1]^32)==d[i])continue;
   int k=m;while(k<n&&k<5*m&&d[i+k]==d[i+k-m])++k;
   if(k<need)continue;
   string r=d.substr(i,m);
   auto y=red(inv(fifth(r).substr(k))+d.substr(i+k,n-k));
   if(int(y.size())<=n+growth)f(y,move_t{i,k,r});
  }
 }
 if(n%5==0&&s==fifth(s.substr(0,n/5)))f("",move_t{0,n,s.substr(0,n/5)});
}
unordered_set<string> seen;
string rt;
size_t edges=0,roots=0;
int best=42;
int cap=10;
vector<move_t> path;
void dfs(const string& s){
 if(int(s.size())<best){
  best=s.size();
  cout<<"new "<<best<<" after "<<roots<<" roots "<<seen.size()<<" states from "<<rt<<" : "<<s<<endl;
  for(auto &m:path)cout<<m.i<<" "<<m.r<<" "<<m.k<<endl;
  if(!best)exit(0);
 }
 if(!seen.insert(norm(s)).second)return;
 nbr(s,0,[&](string v,move_t m){edges++;path.push_back(m);dfs(v);path.pop_back();});
}
void gen(string u,int n){
 if(!n){rt=u;roots++;dfs(red(fifth(u)+J));return;}
 for(char c:string("aAbB"))if(u.empty()||c!=(u.back()^32))gen(u+c,n-1);
}
int main(int argc,char**argv){
 if(argc>1)cap=stoi(argv[1]);
 for(int i=1;i<=cap;i++){
  gen("",i);cout<<"end "<<i<<" roots "<<roots<<" states "<<seen.size()<<" edges "<<edges<<endl;
 }
 return 0;
}
