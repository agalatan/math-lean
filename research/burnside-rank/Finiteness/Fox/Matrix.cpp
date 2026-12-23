#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using P=array<unsigned char,32>;
struct Hash{size_t operator()(const P&p) const {size_t t=42;for(auto u:p)t=t*127+u;return t;}};
string alphabet="abAB";
int n;
vector<array<int,4>> step;
void build(int degree){
  n=2<<degree;
  P base{};base[1]=1;
  vector<P> states{base};
  unordered_map<P,int,Hash> seen{{base,0}};
  for(int s=0;s<int(states.size());s++){
    array<int,4> arr;
    for(int k=0;k<4;k++){
      P x=states[s];
      for(int i=1;i<n/2;i++){
        int j=k<2?n/2-i:i;
        int idx=2*j+(k&1);x[idx]=(x[idx]+(k<2?1:4)*x[j])%5;
      }
      auto it=seen.emplace(x,states.size());
      if(it.second) states.push_back(x);
      arr[k]=it.first->second;
    }
    step.push_back(arr);
  }
  assert(int(step.size())==(degree==4?390625:degree==3?3125:degree==2?125:25));
  for(int i=0;i<int(step.size());i++)for(int k=0;k<4;k++)assert(step[step[i][k]][k^2]==i);
}
vector<string> roots[2];
void enumerate(string s,int cap){
  if(!s.empty() && (s.back()^32)!=s.front()){
    bool good=true;
    for(size_t d=1;d<s.size();d++) if(s.size()%d==0&&s.substr(d)==s.substr(0,s.size()-d)) good=false;
    if(good) roots[s[0]=='b'].push_back(s);
  }
  if(int(s.size())<cap) for(char c:alphabet) if(s.empty()||(s.back()^32)!=c)enumerate(s+c,cap);
}
int main(int argc,char**argv){
  assert(argc==5);build(atoi(argv[1]));int radius=atoi(argv[2]),cap=atoi(argv[3]); string w=argv[4];
  enumerate("a",cap);enumerate("b",cap);
  vector<int> tar(2*step.size()),id(tar.size(),-1),edges;
  int p=0;
  auto go=[&](int& s,char c){
    int k=alphabet.find(c); assert(0<=k&&k<4);
    int t=step[s][k]; int e=2*(k<2?s:t)+(k&1);s=t;return e;
  };
  for(char c:w)tar[go(p,c)]+=(c=='a'||c=='b'?1:-1);
  assert(!p);
  auto add=[&](int e){if(id[e]<0){id[e]=edges.size();edges.push_back(e);}};
  for(int e=0;e<int(tar.size());e++)if(tar[e])add(e);
  for(int r=0;r<radius;r++){
    int sz=edges.size();
    for(int i=0;i<sz;i++){
      int e=edges[i];
      for(int s:{e/2,step[e/2][e&1]})for(char c:alphabet){int t=s;add(go(t,c));}
    }
  }
  cout<<edges.size()<<"\n";
  for(int e:edges)cout<<e<<" "<<tar[e]<<"\n";
  vector<int> row;
  for(int e:edges)for(const auto &u:roots[e&1]){
    row.clear();
    int s=e/2;
    for(int r=0;r<5;r++)for(char c:u){
      int t=go(s,c);
      if(id[t]>=0)row.push_back((id[t]+1)*((c=='a'||c=='b')?1:-1));
    }
    assert(s==e/2);
    // Each nonzero row is reached when its least supported edge is read in its positive direction.
    bool least=true;
    for(int k:row) if(abs(k)<id[e]+1) least=false;
    if(!least)continue;
    cout<<5*u.size();for(int k:row)cout<<" "<<k;cout<<"\n";
  }
}
