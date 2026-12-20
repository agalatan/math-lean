// codex-2f29. Exact shortest positive inverse in R. No pruning by reductions.
#include "Split.hpp"
const string u="bbbaabbbababbbaabbbababbaaabbababb",v="ababbaaabbababbbaabbbababbbaa";
const string answer="aaabbbabababbbaaabbbabababbbbaabbbbababab";
int main(){
 readTable();setup();
 assert(value(u)==value(v));
 int found=0;
 for(int n=1;n<=41;n+=5){
   int l=n/2,r=n-l;
   vector<pair<U,Id>> tab;
   auto prefix=[&](auto&&self,int i,Id a,Q p)->void{
     if(i==l){tab.emplace_back(signature(p),a);return;}
     for(int g:{1,2})self(self,i+1,2*a+g-1,step(p,g));
   };
   prefix(prefix,0,1,proj(v));
   sort(tab.begin(),tab.end());
   int collisions=0;
   auto suffix=[&](auto&&self,int i,Id a,Q p)->void{
     if(i<r){
       for(int g:{1,2}){
         Q t=p;
         for(int j=0;j<4;j++)t=step(t,g);
         self(self,i+1,2*a+g-1,t);
       }
       return;
     }
     U k=signature(p);
     auto it=lower_bound(tab.begin(),tab.end(),make_pair(k,Id(0)));
     for(;it!=tab.end()&&it->first==k;++it){
       ++collisions;
       string t=letters(a);reverse(t.begin(),t.end());
       t=letters(it->second)+t;
       if(value(v+t)==V{}){
         assert(value(u+t)==V{});
         ++found;cout<<"solution "<<t<<endl;
         if(n==41)assert(t==answer);
       }
     }
   };
   suffix(suffix,0,1,Q{});
   cout<<n<<" first 18 collisions "<<collisions<<" cumulative exact "<<found<<endl;
   assert(found==(n==41?1:0));
 }
}
