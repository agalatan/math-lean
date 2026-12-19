// Burnside-Mixed/OrbitSearch.cpp
#include <set>
#include <map>
#include <functional>
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
struct Table {
 int n=1,merges=0;
 vector<int> p;
 vector<array<int,4>> g;
 vector<string> rel, by[4];
 vector<array<int,3>> ev;
 vector<pair<int,int>> eq;
 int root(int v){while(p[v]!=v)v=p[v]=p[p[v]];return v;}
 void link(int a,int x,int b){
 int c=root(g[a][x]),d=root(g[b][x^1]);if(c){if(c!=b)eq.emplace_back(c,b);return;}if(d){if(d!=a)eq.emplace_back(d,a);return;}
 g[a][x]=b;g[b][x^1]=a;ev.push_back({a,x,b});
 }
 void co(){
 while(!eq.empty()){
 auto [a,b]=eq.back();eq.pop_back();a=root(a);b=root(b);if(a==b)continue;if(a>b)swap(a,b);p[b]=a;merges++;
 for(int i=0;i<4;i++){int c=root(g[b][i]);if(!c)continue;int u=root(g[a][i]);if(u){if(u!=c)eq.emplace_back(u,c);}else{g[a][i]=c;ev.push_back({a,i,c});}
 int v=root(g[c][i^1]);if(v){if(v!=a)eq.emplace_back(v,a);}else{g[c][i^1]=a;ev.push_back({c,i^1,a});}}}
 }
 void ded(){
 while(!ev.empty()){
 auto [u,x,v]=ev.back();ev.pop_back();for(const string&w:by[x]){
 int a=root(u),b=root(v),i=0,j=w.size()-1,h;
 while(i<=j&&(h=root(g[b][w[i]]))){b=h;i++;}
 if(i>j){if(a!=b)eq.emplace_back(a,b);}
 else{
 while(i<j&&(h=root(g[a][w[j]^1]))){a=h;j--;}
 if(i==j)link(b,w[i],a);}
 if(!eq.empty())co();
 }
 }
 }
 string decode(string w){
 string s;int k=0;
 for(char c:w){int q=c-'0';s+=string(q>2?5-q:q,k+(q>2));k^=2;}return s;
 }
 void add(string w,bool power=false){if(power){string o=w;for(int i=0;i<4;i++)w+=o;}rel.push_back(w);
 for(int j=0;j<2;j++){
 for(int i=0;i<(power?w.size()/5:w.size());i++)by[(int)w[i]].push_back(w.substr(i+1)+w.substr(0,i));
 reverse(w.begin(),w.end());for(char&x:w)x^=1;
 }}
 int cap;
 string inv(string w){reverse(w.begin(),w.end());for(char&v:w)v^=1;return w;}
 string pw(const string&w,int k){if(k<0)return pw(inv(w),-k);string v;while(k--)v+=w;return v;}
 string conj(string w,string u){return inv(u)+w+u;}
 string br(string w,string u){return inv(w)+conj(w,u);}
 int fresh(){assert(n<cap+20);++n;p[n]=n;return n;}
 int path(int a,const string&w){for(int i:w){int b=root(g[root(a)][i]);if(!b){link(root(a),i,fresh());ded();b=root(g[root(a)][i]);}a=b;}return root(a);}
 void loop(const string&w){int a=path(1,w);if(a!=1){eq.emplace_back(a,1);co();ded();}}
 void dict(int m){add(string(1,0),true);add(string(1,2),true);
  set<string> seen;
  function<void(string,int)> rec=[&](string w,int cost){
    if(w.size()&&!(w.size()%2)){
     string t=w;for(int z=0;z<2;z++){
      for(int k=0;k<w.size();k+=2)t=min(t,w.substr(k)+w.substr(0,k));
      reverse(w.begin(),w.end());for(char&x:w)x='5'+'0'-x;rotate(w.begin(),w.begin()+1,w.end());
     }
     if(seen.insert(t).second){
      bool copy=false;for(int u=2;u<t.size();u+=2)if(t.substr(u)==t.substr(0,t.size()-u)&&t.size()%u==0)copy=true;
      if(!copy)add(decode(t),true);
     }
    }
    for(int i=1;i<=4;i++)if(cost>=min(i,5-i))rec(w+char(i+'0'),cost-min(i,5-i));
  };rec("",m);
 }
 vector<vector<int>> names;
 void probe(string a,string b,int k,int base){
   if(k==5) {
    // Force exactly the 200 disjoint equalities from the fifth powers.
    auto signedPower=[&](string w,int k){return pw(w,(k+7)%5-2);};
    for(int u:{1,2})for(int v:{1,-1,2,-2})
     for(int i:{0,1,-1,2,-2})for(int j:{0,1,-1,2,-2}){
      string w=pw(a,i)+pw(pw(b,v)+pw(a,u),2)+pw(b,j);
      string z=signedPower(a,i-u)+pw(pw(b,-v)+pw(a,-u),2)+signedPower(b,j-v);
      loop(w+inv(z));
     }
   }
   vector<int> out{base};
   function<void(int,int,int)> rec=[&](int start,int e,int left){
    if(!left)return;
    for(int i:{1,-1,2,-2}){
     int z=path(start,pw(e?b:a,i));out.push_back(z);rec(z,1-e,left-1);
    }
   };rec(base,0,k+(k==5));rec(base,1,k);names.push_back(out);
 }
 void result(){
  map<pair<int,int>,int> counts;
  set<int> all;
  for(auto&t:names){set<int>s;for(int v:t){s.insert(root(v));all.insert(root(v));}counts[{t.size(),s.size()}]++;assert(s.size()==681);}
  cout<<"roots="<<rel.size()<<" names="<<n<<" merges="<<merges<<" probes="<<all.size();for(auto&[t,k]:counts)cout<<" "<<t.first<<"->"<<t.second<<" x"<<k;cout<<endl;
 }
 void run(int m,int limit,int mode){
  cap=limit;p.resize(cap+21);g.resize(cap+21);dict(m);p[1]=1;
  string x(1,0),y(1,2);
  loop(x);loop(conj(x,y));
  // Name vertices A p^y and A q^y, track all 681 words from each.
  for(int h:{1,2,-1,-2}){
    string X=pw(x,h),p=br(y,X),q=br(p,X);
    for(const string &v:{p,q}){
     string u=br(v,X);int start=path(1,conj(v,y));
     for(int i:{2,0,1,-1,-2})for(int l:{1,2}){
      string a=conj(u,pw(X,i)),b=conj(a,pw(X,l));
      for(int k:{0,1,-1,2,-2}){
       if(!mode&&k)continue;
       probe(a,pw(a,k)+b,4,root(start));
      }
     }
    }
  }
  result();
  for(int a=1;a<=n&&n<cap;a++)if(root(a)==a)for(int i=0;i<4;i++)if(!g[root(a)][i]){link(root(a),i,fresh());ded();}
  for(int a=1;a<=n;a++)if(root(a)==a)for(int i=0;i<4;i++)if(int b=root(g[a][i]))assert(root(g[b][i^1])==a);
  result();
 }
};
int main(int argc,char**argv){
 Table().run(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]));
}
