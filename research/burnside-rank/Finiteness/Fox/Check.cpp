// Verifier independent of the LP and its constraint generator.
// c++ -std=c++17 -O3 -Wall -Wextra Check.cpp -o check
#ifdef NDEBUG
#error Enable assertions
#endif
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <string>
#include <map>
using namespace std;
using Z=int64_t;
const string letters="abAB";
string inverse(string s){reverse(s.begin(),s.end());for(char& c:s)c^=32;return s;}
string times5(string s){return s+s+s+s+s;}
struct Chart{
  // degree 0 is slot 1, children of i are 2*i and 2*i+1
  vector<array<int,4>> step;
  vector<Z> weight;
  Chart(){
    map<string,int> id;
    string one(32,0); one[1]=1;
    vector<string> st{one};id[one]=0;
    for(int h=0;h<int(st.size());h++){
      array<int,4> row;
      for(int k=0;k<4;k++){
        // Direct right multiplication by (1+X)^j or (1+Y)^j, j=1,4.
        string at=st[h];
        for(int p=0;p<(k>=2?4:1);p++){
          auto before=at;
          for(int i=1;i<16;i++){int b=2*i+(k&1);at[b]=(before[b]+before[i])%5;}
        }
        auto t=id.emplace(at,int(st.size()));
        if(t.second)st.push_back(at);
        row[k]=t.first->second;
      }
      step.push_back(row);
    }
    assert(step.size()==390625);
    for(int s=0;s<int(step.size());s++)for(int k=0;k<4;k++)
      assert(step[step[s][k]][k^2]==s);
    weight.resize(step.size()*2);
  }
  Z eval(int start,const string&s) const {
    int v=start; Z val=0;
    for(char c:s){
      int k=int(letters.find(c));assert(k>=0&&k<4);
      int dest=step[v][k];
      val+=(k>=2?-1:1)*weight[(k&1)+2*(k>=2?dest:v)];
      v=dest;
    }
    assert(v==start);return val;
  }
};
bool primitive(const string&w){
  for(size_t p=1;p<w.size();p++)if(w.size()%p==0&&w.substr(p)==w.substr(0,w.size()-p))return false;
  return true;
}
void roots(string prefix,vector<string> &v,bool prim){
  if(!prefix.empty() && (prefix[0]^32)!=prefix.back() &&(!prim||primitive(prefix)))v.push_back(prefix);
  if(prefix.size()<5)for(char c:letters)if(prefix.empty()||(prefix.back()^32)!=c)roots(prefix+c,v,prim);
}
int main(){
  Chart chart;
  const string J="aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
  const string pos="aba"+J+"ABA"+times5(inverse("AABAAbaaBaabb"));
  const string neg="bAA"+J+"aaB"+times5("AABAAbbaaBaab");
  string name,mode; int sz;Z den,val;
  int trials=0;
  while(cin>>name>>mode>>den>>val>>sz){
    assert(name=="plus"||name=="minus");
    assert(mode=="length"||mode=="count"||mode=="primitive");
    assert(den>=1&&den<=1000000000&&sz>=1&&sz<=781250);
    fill(chart.weight.begin(),chart.weight.end(),0);
    vector<int> support;
    for(int i=0;i<sz;i++){
      int e;Z price;
      if(!(cin>>e>>price))return 2;
      assert(e>=0&&e<int(chart.weight.size())&&price!=0&&price>=-1000000000&&price<=1000000000);
      assert(!chart.weight[e]);chart.weight[e]=price;support.push_back(e);
    }
    auto actual=chart.eval(0,name=="plus"?pos:neg);
    assert(actual>0&&actual==val);
    vector<string> all;
    roots("",all,mode=="primitive");
    int tests=0;
    for(const string &u:all){
      string fifth=times5(u);const Z budget=(mode=="length"?int(fifth.size()):1)*den;
      // Every translated nonzero cycle uses at least one priced edge.
      // Rotate it to start there, in either direction.
      int k=int(letters.find(u[0]));
      for(int e:support)if((e&1)==(k&1)){
        int base=e/2;
        if(k>=2)base=chart.step[base][k&1];
        assert(abs(chart.eval(base,fifth))<=budget);
        tests++;
      }
    }
    Z unit=mode=="length"?5:1;
    Z lower=unit*((val+unit*den-1)/(unit*den));
    // Both targets have odd length, so their total light perimeter is odd.
    if(mode=="length"&&lower%2==0)lower+=5;
    cout<<name<<" "<<mode<<" roots="<<all.size()<<" tests="<<tests<<" value="<<val<<"/"<<den<<" lower="<<lower<<"\n";
    trials++;
  }
  assert(trials);
}
