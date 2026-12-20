// Local search allowing temporary increases. Each move consumes a maximal
// match with a cyclically reduced fifth power, including at least one full root.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
string inv(string s){reverse(s.begin(),s.end());for(char& x:s)x^=32;return s;}
string norm(const string&s){string t; for(char x:s) if(!t.empty()&&t.back()==(x^32))t.pop_back();else t.push_back(x);return t;}
static unsigned long long examined;
string process(string s,int extra){
 int cap=s.size()+extra;
 unordered_set<string> seen;vector<string> q={s};seen.insert(s);
 for(int j=0;j<q.size();j++){
   string t=q[j];int n=t.size();int gap=cap-n;
   ++examined;
   for(int m=1;m*5<=2*n+gap&&m<=20;m++){
    int kth=max(m,(5*m-gap+1)/2);
    for(int i=0;i+kth<=n;++i){
      if((i>0&&t[i-1]==t[i+m-1])||t[i]==(t[i+m-1]^32))continue;
      int k=m;while(k<min(n-i,5*m)&&t[i+k]==t[i+k-m])++k;
      if(k<kth)continue;
      string p=t.substr(i,m);
      string u=norm(t.substr(0,i)+inv((p+p+p+p+p).substr(k))+t.substr(i+k));
      if(u.size()<s.size())return u;
      if(seen.insert(u).second)q.emplace_back(u);
    }
   }
 }
 return s;
}

int main(){
 string w;cin>>w;
 if(w.size()!=9504) return 2;
 int window=24,growth=9;
 auto v=w+w;
 set<string> windows;
 for(size_t i=0;i<w.size();i++)windows.insert(v.substr(i,window));
 for(auto x:windows){
  auto y=process(x,growth);
  if(y.size()<x.size()){cout<<x<<" -> "<<y<<endl;return 1;}
 }
 cout<<windows.size()<<" distinct length-24 windows. Visited "<<examined<<" states up to length 33. No local shortening."<<endl;
}
