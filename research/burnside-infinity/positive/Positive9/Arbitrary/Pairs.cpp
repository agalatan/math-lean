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
 FILE*fp=fopen("pairs.bin","rb");assert(fp);
 auto get=[&](){unsigned v;assert(fread(&v,4,1,fp)==1);return v;};
 N=get();int m=get();assert(N==786);
 auto read=[&](){Row r(N);for(auto&c:r){c=fgetc(fp);assert(c<5);}return r;};
 Row T=read();Mat bases;
 for(int i=0;i<m;i++){
  int n=get();bases.push_back(read());Span s(N);for(int j=0;j<n;j++){auto v=read();s.reduce(v,true);}mats.push_back(s.basis());
 }
 int j,l,ix=0;while(cin>>j>>l){
  ix++;Span s(N);Row v=T;for(int a=0;a<11;a++){
   if(a)cin>>j>>l;
   s.add(mats[j]);
   for(int i=0;i<N;i++)v[i]=(v[i]+(5-l)*bases[j][i])%5;
  }
  assert(!s.contains(v));
 }
 assert(ix==125);cout<<"Checked "<<ix<<endl;
}
