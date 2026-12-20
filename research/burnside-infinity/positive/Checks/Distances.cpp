// codex-2f29. Positive geodesics in R(2,5).
#include "HWW.hpp"
using Id=uint32_t;
string letters(Id w){string s;while(w>1){s+=char('a'+(w&1)); w>>=1;}reverse(s.begin(),s.end());return s;}
V exactValue(Id w){V v={};for(char c:letters(w)) append(v,1+c-'a');return v;}
struct Entry{U key; Id w;};
using Bucket=vector<Entry>;
struct Level{
 Bucket seq;
 void sortAll(){sort(seq.begin(),seq.end(),[](auto u,auto v){return u.key<v.key;});}
 Id shorter(U key,Id w)const{
 auto it=lower_bound(seq.begin(),seq.end(),key,[](auto u,U z){return u.key<z;});
 if(it==seq.end()||it->key!=key)return 0;
 auto v=exactValue(w);
 for(;it!=seq.end() && it->key==key;it++)
  if(v==exactValue(it->w))return it->w;
 return 0;
 }
};
int main(int argc,char**argv){
 if(argc!=2) return 1;
 int L=stoi(argv[1]);assert(L>=5&&L<=27);
 readTable();setup();
 vector<Level> levels(L+1);
 levels[0].seq.push_back({signature(Q{}),1});
 vector<bool> prev(1,true);
 cout<<"length,geodesic,minimal,first_minimal,shorter"<<endl;
 for(int k=1;k<=L;k++){
  Id base=1u<<k;
  vector<bool> good(base);
  Id minimal=0,total=0,first=0,target=0;
  auto visit=[&](auto&& rec, int i,Id w,Q t)->void{
    if(i<k){
      if(i==k-1&&!prev[w^(base>>1)])return;
      rec(rec,i+1,2*w,step(t,1));
      rec(rec,i+1,2*w+1,step(t,2));
      return;
    }
    Id u=w-base;
    if(!prev[u%(base/2)])return;
    U key=signature(t);
    for(int j=k-5;j>=0;j-=5){
      Id z=levels[j].shorter(key,w);
      if(z){
        ++minimal;
        if(!first){first=w;target=z;}
        clog<<letters(w)<<" "<<(z==1?"epsilon":letters(z))<<"\n";
        return;
      }
    }
    good[u]=true;
    total++;
    if(k<=L-5) levels[k].seq.push_back({key,w});
  };
  visit(visit,0,1,Q{});
  if(k<=L-5)levels[k].sortAll();
  prev.swap(good);
  cout<<k<<','<<total<<','<<minimal<<','<<(first?letters(first):"-")<<','<<(target==1?"epsilon":target?letters(target):"-")<<endl;
 }
}
