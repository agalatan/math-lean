// Burnside-Orbits/Direct.cpp
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#include <set>
using namespace std;
string inv(string s){reverse(s.begin(),s.end());for(char&x:s)x^=32;return s;}
string reduce(const string&s){
 string r;
 for(char x:s)if(!r.empty()&&(r.back()^x)==32)r.pop_back();else r.push_back(x);
 size_t k=0;
 while(k<r.size()/2&&(r[k]^r[r.size()-1-k])==32)++k;
 return r.substr(k,r.size()-2*k);
}
string least(string a){
 if(a.empty())return a;
 int i=0,j=1,k=0,n=a.size();a+=a;
 while(i<n&&j<n&&k<n){
   if(a[i+k]==a[j+k]){k++;continue;}
   if(a[i+k]>a[j+k]){i+=k+1;if(i==j)++i;}
   else{j+=k+1;if(i==j)++j;}
   k=0;
 }
 return a.substr(min(i,j),n);
}
string canonical(string a){return min(least(a),least(inv(a)));}
struct Move{int i,d,k;};
vector<Move> moves(const string&w,int slack,int limit){
 string s=w+w;
 int n=w.size();
 vector<Move> out;
 for(int d=1;d<=min({limit,n,(2*n+slack)/5});d++){
   int m=0;
   for(int i=2*n-d-1;i>=0;i--){
      m=(s[i]==s[i+d]?m+1:0);
      if(i>=n||((s[i]^s[i+d-1])==32))continue;
      int k=min({n,m+d,5*d});
      if(5*d-2*k<=slack)out.push_back({i,d,k});
   }
 }
 return out;
}
string transform(const string&w,Move m){
 auto [i,d,k]=m;
 string a=w.substr(i)+w.substr(0,i),r=a.substr(0,d),rel=r+r+r+r+r;
 assert(k<=int(a.size())&&rel.substr(0,k)==a.substr(0,k));
 return canonical(reduce(inv(rel.substr(k))+a.substr(k)));
}
struct Cmp{bool operator()(const string&a,const string&b)const{return a.size()==b.size()?a<b:a.size()<b.size();}};
int main(int argc,char **argv){
 string tag,w;int i,j;
 int slack=argc>1?stoi(argv[1]):0,cap=argc>2?stoi(argv[2]):1;
 set<pair<string,string>> checked;
 while(cin>>tag>>i>>j>>w){
  string u=canonical(w);int n=w.size(),best=n,steps=0;
  if(!checked.emplace(tag,u).second)continue;
  set<string,Cmp> open{u};set<string> done;
  auto initial=moves(u,0,n);
  while(!open.empty()&&steps<cap){
    auto s=*open.begin();open.erase(open.begin());done.insert(s);steps++;
    int allow=best+slack-int(s.size());if(allow<0)continue;
    for(auto m:moves(s,allow,cap==1?n:100)){
      auto t=transform(s,m);
      if(t.empty()){cout<<"EMPTY "<<tag<<' '<<i<<' '<<j<<endl;return 0;}
      best=min(best,int(t.size()));
      if(!done.count(t)&&int(t.size())<=best+slack)open.insert(t);
    }
    while(open.size()>600)open.erase(prev(open.end()));
  }
  cout<<tag<<" "<<i<<" "<<j<<" "<<n<<" "<<initial.size()<<" "<<best<<" "<<steps<<endl;
 }
}
