#define main search_last
#include "search.cc"
#undef main
#include <unordered_map>
struct Pair { string word; move_t step; int parent; };
vector<Pair> records;
void printPath(int k){if(k<0)return;auto& d=records[k];printPath(d.parent);cout<<d.word<<" "<<d.step.i<<" "<<d.step.r<<" "<<d.step.k<<endl;}
int main(int argc,char**argv){
 string root=argc>1?argv[1]:"abaabaBAba";
 string start=red(fifth(root)+J);
 cout<<"Starting root "<<root<<endl;
 seen.insert(norm(start));
 records.push_back({start,{-1,0,root},-1});
 for(int j=0;j<int(records.size());++j){
  auto u=records[j].word;
  if(u.size()<best){
    best=u.size();
    if(!best){cout<<"win after "<<records.size()<<endl;printPath(j);return 0;}
    cerr<<"best "<<best<<" after "<<records.size()<<" "<<u<<endl;
  }
  nbr(u,0,[&](string v,move_t m){
   if(seen.insert(norm(v)).second) records.push_back({v,m,j});
  });
 }
 cout<<"end "<<records.size()<<" best "<<best<<endl;
}
