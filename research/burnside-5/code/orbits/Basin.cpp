// Burnside-Orbits/Basin.cpp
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
 assert(argc==2);
 string tag,w;int i,j;
 int slack=stoi(argv[1]); assert(slack>=0 && slack<=6);
 while(cin>>tag>>i>>j>>w){
  string u=canonical(w);int n=w.size(),steps=0;
  set<string,Cmp> open{u};set<string> done;
  vector<int> counts(slack+1);
  while(!open.empty()){
    auto s=*open.begin();open.erase(open.begin());done.insert(s);steps++;
    counts[s.size()-n]++;
    int allow=n+slack-int(s.size());
    for(auto m:moves(s,allow,s.size())){
      auto t=transform(s,m);
      if(int(t.size())<n){cout<<"SHORTER "<<tag<<" "<<t<<endl;return 0;}
      if(!done.count(t))open.insert(t);
    }
    if(allow>=5)for(int j=0;j<int(s.size());j++)for(char c:string("xXyY")){
      auto t=canonical(reduce(s.substr(0,j)+string(5,c)+s.substr(j)));
      if(int(t.size())<n){cout<<"SHORTER "<<tag<<" "<<t<<endl;return 0;}
      if(!done.count(t))open.insert(t);
    }
    if(steps>650000){cout<<"budget reached"<<endl;return 1;}
  }
  cout<<tag<<" "<<i<<" "<<j<<" "<<n<<" "<<steps;
  for(auto k:counts)cout<<" "<<k;
  cout<<endl;
 }
}
