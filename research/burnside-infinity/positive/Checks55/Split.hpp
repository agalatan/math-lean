// codex-2f29. All R-shorter words for a target, by splitting prefixes from suffixes.
#include "../Checks/HWW.hpp"
using Id=uint32_t;
string letters(Id w){string s;while(w>1){s+=char('a'+(w&1)); w>>=1;}reverse(s.begin(),s.end());return s;}
V value(const string& s){V v={};for(char c:s)append(v,1+c-'a');return v;}
Q proj(const string& s){Q t;for(char c:s)t=step(t,1+c-'a');return t;}
struct Level{
 vector<pair<U,Id>> tab;
 void fill(int k){
  auto rec=[&](auto &&self,int i,Id w,Q t)->void{
    if(i<k){for(int g:{1,2})self(self,i+1,2*w+g-1,step(t,g));return;}
    tab.emplace_back(signature(t),w);
  };rec(rec,0,1,Q{});sort(tab.begin(),tab.end());
 }
};
