// codex-2f29. All R-shorter words for a target, by splitting prefixes from suffixes.
#include "HWW.hpp"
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
int main(int argc,char**argv){
 assert(argc>=3);readTable();setup();map<int,Level> shortWords;
 assert(value(argv[1])==value(argv[2]));
 for(string w:{string(argv[1]),string(argv[1]).substr(1),string(argv[1]).substr(0,string(argv[1]).size()-1),string(argv[2])}){
  assert(w.size()<=34&&w.find_first_not_of("ab")==string::npos);
  auto target=value(w);
  cout<<w<<" "<<w.size()<<" :";
  for(int n=int(w.size());n>=0;n-=5){
    int a=(n+1)/2,b=n-a;
    if(!shortWords.count(a))shortWords[a].fill(a);
    auto& tab=shortWords[a].tab;
    auto rec=[&](auto&&self,int i,Id u,Q t)->void{
      if(i<b){
        for(int g:{1,2}){Q p=t;for(int z=0;z<4;z++)p=step(p,g);
          self(self,i+1,2*u+g-1,p);}
        return;
      }
      U key=signature(t);
      auto it=lower_bound(tab.begin(),tab.end(),make_pair(key,Id(0)));
      for(;it!=tab.end()&&it->first==key;it++){
        string suf=letters(u);reverse(suf.begin(),suf.end());auto v=letters(it->second)+suf;
        if(value(v)==target)cout<<" "<<(v.empty()?"epsilon":v);
      }
    };
    rec(rec,0,1,proj(w));
  }
  cout<<endl;
 }
}
