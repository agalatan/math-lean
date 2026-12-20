// Degree-12 verification. Build with assertions enabled.
#ifdef NDEBUG
#error Assertions required
#endif
#include <iostream>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <string>
using namespace std;
using Row=vector<uint16_t>;
using Mat=vector<Row>;
// Pivot rows are reduced modulo five. Delayed arithmetic adds at most 16 per pivot.
struct Span{
 Mat b; int n;
 Span(int N):b(N),n(N){}
 vector<int> freeCols() const{
  vector<int> f;for(int i=0;i<n;++i)if(b[i].empty())f.push_back(i);return f;
 }
 bool reduce(Row& v,bool add=false){
  static int inv[]={0,1,3,2,4};
  assert(int(v.size())==n&&n<=4000);
  bool nz=0;
  for(int i=0;i<n;i++){
   int c=v[i]%5;
   if(!c)continue;
   if(!b[i].empty()){
    const uint16_t *d=b[i].data();
    const int m=5-c;
    for(int j=i;j<n;j++)v[j]+=m*d[j];
   } else{
    nz=1;
    if(add){
     b[i]=v;
     for(int j=0;j<n;j++)b[i][j]=(b[i][j]%5)*inv[c]%5;
     return true;
    }
   }
  }
  for(auto& c:v)c%=5;
  return nz;
 }
 void add(const Mat&m){for(auto v:m)reduce(v,true);}
 Mat basis()const{Mat w;for(const Row&r:b)if(!r.empty())w.push_back(r);return w;}
 bool contains(Row v){return !reduce(v);}
 Mat project(const Mat&m,bool basis=true){
  auto f=freeCols();int k=f.size();
  Span s(k);
  Mat output;
  for(auto v:m){
   reduce(v);Row w;
   for(auto i:f)w.push_back(v[i]);
   if(basis)s.reduce(w,true);
   else output.push_back(w);
  }
  return basis?s.basis():output;
 }
};
vector<Mat> mats;
vector<unsigned> keys,first;
unsigned N;
int main(){
 FILE*fp=fopen("vectors.bin","rb");assert(fp);
 auto get=[&](){unsigned v;assert(fread(&v,4,1,fp)==1);return v;};
 N=get();int m=get();assert(m==69&&N==786); vector<unsigned> cnt;
 for(int i=0;i<m;i++)cnt.push_back(get());
 for(unsigned i=0;i<cnt[0];i++)keys.push_back(get());
 for(unsigned i=0;i<cnt[0];i++)first.push_back(get());
 for(int i=0;i<m;i++){
  Mat data;for(int j=0;j<int(cnt[i]);j++){
   Row r(N);for(auto&c:r){c=fgetc(fp);assert(c<5);};data.push_back(r);
  }
  if(i==0||i==68)mats.push_back(data);
  else {Span s(N);s.add(data);mats.push_back(s.basis());}
 }
 assert(keys.size()==1 && fgetc(fp)==EOF);
 fclose(fp);


for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){
 Span s(N);s.add(mats[1]);
 for(int i=0;i<6;i++)if(i!=a&&i!=b)s.add(mats[2+i]);
 assert(!s.contains(mats[0][0]));
}
cout<<"All sets of at most four lines excluded."<<endl;
int n,omit;int budget[20]={};
int serial=0;while(cin>>n>>omit){
 Span s(N);if(n<11)s.add(mats[1]);
 Row target=mats[0][0];
 for(int i=0;i<6;i++)if(i!=omit)for(int c=0;c<5;c++){
  int mult;cin>>mult;
  if(mult<0)continue;
  int k=5*i+(c+15-(i==5?0:3*i))%5;
  s.add(mats[8+k]);
  for(int j=0;j<N;j++)target[j]=(target[j]+(5-mult)*mats[68][k][j])%5;
 }
 ++serial;if(s.contains(target))cout<<serial<<" "<<"pass "<<n<<" "<<omit<<endl;
 budget[n]++;
}
assert(budget[9]==10 && budget[10]==50 && budget[11]==445);
cout<<"Checks "<<budget[9]<<" "<<budget[10]<<" "<<budget[11]<<endl;
}
