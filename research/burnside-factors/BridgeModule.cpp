// codex-2f29, task 385. See BridgeModule.md for the norm and layer checks.
#ifdef NDEBUG
#error Enable assertions for the module replay.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#include <cstdint>
using namespace std;
// Noncommuting differences T-1 (digit 1), H_i-1 (other digits).
// Retain the empty word and those starting with digit 1 twice if long enough.
using W = uint64_t;
struct Term {int j,c;};
using Vec=vector<Term>;
unsigned k,n,base;
vector<vector<W>> all;
vector<W> words;
vector<int> indexOf, scratch;
vector<Vec> pivots;
vector<int> touched;
vector<int> queue_;
int rank_=0;
W append(W w,int c){return w*base+c;}
W power_(unsigned d){W w=1;while(d--)w*=base;return w;}
void add(int j,int c){
 if(j<0)return;
 if(!scratch[j]) touched.push_back(j);
 scratch[j]+=c;
}
void insertRow(){
 if(touched.empty())return;
 // Reduce from the smallest nonzero word. Pivots may only introduce larger words.
 int low=*min_element(touched.begin(),touched.end());
 int high=*max_element(touched.begin(),touched.end());
 int lead=-1;
 for(int j=low;j<=high;j++)if(scratch[j]%5){
   if(pivots[j].empty()){lead=j;break;}
   int m=5-scratch[j]%5;
   for(auto z:pivots[j]){add(z.j,m*z.c);high=max(high,z.j);}
 }
 if(lead>=0){
    constexpr int inverse[]={0,1,3,2,4}; int scale=inverse[scratch[lead]%5];
    auto &v=pivots[lead];
    sort(touched.begin(),touched.end());
    for(int j:touched)if(scratch[j]%5)v.push_back({j,(scratch[j]%5)*scale%5});
    assert(v[0].j==lead && v[0].c==1);
    queue_.push_back(lead);
    rank_++;
 }
 for(int j:touched)scratch[j]=0;
 touched.clear();
}
void closeRight(){
 while(!queue_.empty()){
  int j=queue_.back();queue_.pop_back();
  if(words[j]>=power_(n-1))continue;
  for(unsigned c=1;c<=k;c++){
    for(auto z:pivots[j]){
     W v=append(words[z.j],c);
     if(v<indexOf.size())add(indexOf[v],z.c);
    }
    insertRow();
  }
 }
}
using Pat=array<unsigned char,10>;
struct Summand{Pat pos;int c;};
vector<Summand> pats;
// Generate all concatenations of four nonempty increasing subsequences,
// insisting that every position of the underlying word is used.
void patterns(unsigned r,unsigned lim){
 map<Pat,int> count;
 Pat p{};
 auto walk=[&](auto &self,unsigned l,int blocks,unsigned last,unsigned mask)->void{
   if(l+__builtin_popcount(mask)>lim)return;
   if(blocks==4 && !mask)count[p]++;
   if(l==lim)return;
   for(unsigned j=1;j<=r;j++){
      p[l]=j;
      if(j>last && blocks)self(self,l+1,blocks,j,mask&~(1u<<(j-1)));
      if(blocks<4)self(self,l+1,blocks+1,j,mask&~(1u<<(j-1)));
      p[l]=0;
   }
 };
 walk(walk,0,0,0,(1u<<r)-1);
 pats.clear();
 for(auto [p,c]:count)if(c%5)pats.push_back({p,c%5});
}
void nextLayer(){
 // Identify the highest degree columns and reduce them mod pivot rows.
 const auto size=words.size();
 int dim=0;
 vector<vector<int>> images(size);
 for(int j=int(size)-1;j>=0 && words[j]>=power_(n-1);j--){
   auto &v=images[j];
   if(pivots[j].empty()){
      v.resize(++dim);
      v[dim-1]=1;
   } else{
      v.resize(dim);
      for(auto z:pivots[j])if(z.j!=j){
        assert(z.j>j);
        const auto &w=images[z.j];
        for(unsigned a=0;a<w.size();a++)v[a]=(v[a]+(5-z.c)*w[a])%5;
      }
   }
 }
 int top=dim*k;
 vector<vector<int>> rows(top);
 int total=0;
 for(W p:all[n-3]){
   int h=indexOf[p];
   if(h<0||!pivots[h].empty())continue;
   for(W w:all[4]){
     vector<unsigned> q;
     for(W x=w;x;x/=base)q.push_back(x%base);
     if(!is_sorted(q.begin(),q.end()))continue;
     vector<int> v(top);
     do{
       W u=append(append(append(p,q[0]),q[1]),q[2]);
       auto &m=images[indexOf[u]];
       for(unsigned i=0;i<m.size();i++)v[i*k+q[3]-1]+=m[i];
     }while(next_permutation(q.begin(),q.end()));
     for(int i=0;i<top;i++)if(v[i]%5){
       int c=v[i]%5;
       if(rows[i].empty()){
         int iv[]={0,1,3,2,4};
         for(int &a:v)a=a*iv[c]%5;
         rows[i]=v;
         total++;
         break;
       }
       for(int a=i;a<top;a++)v[a]=(v[a]+(5-c)*rows[i][a])%5;
     }
   }
 }
 assert(total==top);
 cout<<"Next layer: "<<total<<" of "<<top<<" eliminated"<<endl;
}

// Export the exact action matrices on the universal cyclic module.
void exportAction(){
 vector<vector<int>> images(words.size());
 vector<int> freeLabels;
 for(int j=int(words.size())-1;j>=0;j--){
   auto &p=images[j];
   p.resize(words.size()-rank_);
   if(pivots[j].empty()){
      p[freeLabels.size()]=1;freeLabels.push_back(j);
   }else for(auto z:pivots[j])if(z.j!=j){
      assert(z.j>j);
      for(size_t i=0;i<p.size();i++)p[i]=(p[i]+(5-z.c)*images[z.j][i])%5;
   }
 }
 assert(freeLabels.back()==0);
 for(unsigned c=1;c<=k;c++){
   for(int j:freeLabels){
     cout<<"operator "<<c<<" ";
     W v=append(words[j],c);
     if(v<indexOf.size() && indexOf[v]>=0){
       for(int a:images[indexOf[v]])cout<<a;
     }else cout<<string(freeLabels.size(),'0');
     cout<<endl;
   }
 }
}
int main(int argc,char **argv){
 assert(argc==3);
 k=stoi(argv[1]);n=stoi(argv[2]);base=k+1;
 assert(2<=k && k<=5 && 4<=n && n<=8);
 all.resize(n+1);all[0]={0};indexOf.assign(power_(n),-1);
 for(unsigned i=0;i<=n;i++){
  if(i)for(W v:all[i-1])for(unsigned c=1;c<=k;c++)all[i].push_back(append(v,c));
  for(W v:all[i]){
   if(i && v/power_(i-1)!=1)continue;
   if(i>=2 && v/power_(i-2)!=base+1)continue;
   indexOf[v]=int(words.size());words.push_back(v);
  }
 }
 scratch.resize(words.size());pivots.resize(words.size());
 for(unsigned pre=0;pre+4<=n;pre++)for(unsigned r=1;r+pre<=n;r++){
   patterns(r,n-pre);
   for(W w:all[r]){
    unsigned digit[10]{};W tmp=w;
    for(unsigned j=r;j>=1;j--){digit[j]=tmp%base;tmp/=base;}
    for(W v:all[pre]){
     if(indexOf[v]<0)continue;
     for(const auto &u:pats){
      if(pre<2 && digit[u.pos[0]]!=1)continue;
      if(!pre && digit[u.pos[1]]!=1)continue;
      W a=v;
      for(auto j:u.pos){if(!j)break;a=append(a,digit[j]);}
      add(indexOf[a],u.c);
     }
     insertRow();
    }
   }
   closeRight();
   cout<<"prefix "<<pre<<" length "<<r<<" patterns "<<pats.size()<<" rank "<<rank_<<endl;
 }
 vector<int> deg(n+1);
 for(size_t j=0;j<words.size();j++)if(pivots[j].empty()){
  unsigned d=0;for(W v=words[j];v;v/=base)d++;
  deg[d]++;
 }
 cout<<"marks "<<k<<" cutoff "<<n<<" columns "<<words.size()<<" dimension "<<words.size()-rank_<<" layers";
 for(int z:deg)cout<<" "<<z;
 cout<<endl;
 if(n==8)nextLayer();
 if(n==8)exportAction();
}
