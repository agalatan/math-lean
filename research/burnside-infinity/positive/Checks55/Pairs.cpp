// codex-2f29. Every possible alternative for a circular segment up to length 30.
#include "Split.hpp"
string p="aabababbaabbaabababbaabbabaababbabaabbababaabbabaababbabaabb";
string q="aabababbaababbabaababbaabbababaabbaabbababaabbaababbabaababb";
bool exceptional(const string& s){
 return s.size()==60&&((p+p).find(s)!=string::npos||(q+q).find(s)!=string::npos);
}
int main(){
 readTable();setup();
 assert(value(p)==V{}&&value(q)==V{});
 for(int len=1;len<=30;len++){
   map<string,vector<int>> words;
   for(int i=0;i<60;i++)words[(p+p).substr(i,len)].push_back(i);
   int alternatives=0,covered=0,essential=0;
   for(int n=len;n>=0;n-=5){
    int a=n/2,b=n-a;
    Level t;t.fill(a);
    for(const auto &entry:words){
     const auto &w=entry.first;
     const auto &positions=entry.second;
     auto z=value(w);
     auto back=[&](auto&&self,int i,Id u,Q t0)->void{
       if(i<b){
        for(int g:{1,2}){Q r=t0;for(int m=0;m<4;m++)r=step(r,g);
         self(self,i+1,2*u+g-1,r);}
        return;
       }
       U key=signature(t0);
       auto it=lower_bound(t.tab.begin(),t.tab.end(),make_pair(key,Id(0)));
       for(;it!=t.tab.end()&&it->first==key;it++){
          string v=letters(u);reverse(v.begin(),v.end());v=letters(it->second)+v;
          if(v==w||value(v)!=z)continue;
          ++alternatives;
          for(int k:positions){
           string r=(p+p).substr(k+len,60-len);
           assert(value(v+r)==V{});
           covered++;
           if(!exceptional(v+r)){
             essential++;
             cout<<len<<" pos "<<k<<" "<<w<<" "<<(v.empty()?"epsilon":v)<<" "<<r<<endl;
           }
          }
       }
     };
     back(back,0,1,proj(w));
    }
   }
   cerr<<len<<" unique "<<words.size()<<" alternatives "<<alternatives<<" paired "<<covered<<" outside "<<essential<<endl;
 }
}
