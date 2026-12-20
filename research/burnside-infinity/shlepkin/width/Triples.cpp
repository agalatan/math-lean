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
int main(int argc,char**argv){
 FILE*fp=fopen("triples.bin","rb");assert(fp);
 auto get=[&](){unsigned v;assert(fread(&v,4,1,fp)==1);return v;};
 N=get();int m=get();assert(m==38&&N==786); vector<unsigned> cnt;
 for(int i=0;i<m;i++)cnt.push_back(get());
 assert(get()==0);
 assert(get()==0);
 for(int i=0;i<m;i++){
  Mat data;for(int j=0;j<int(cnt[i]);j++){
   Row r(N);for(auto&c:r){c=fgetc(fp);assert(c<5);};data.push_back(r);
  }
  if(i>=30 && i%2==0){assert(data.size()==1);mats.push_back(data);}
  else {Span s(N);s.add(data);mats.push_back(s.basis());}
 }
 assert(fgetc(fp)==EOF);
 fclose(fp);
 // One residual per original exceptional survivor and one affine span
 // for each of the degree-six rows 250 and 251.
 int visits=0;
 for(int h:{30,32,34,36}){
 Span p(N);p.add(mats[h+1]);
 Mat t=p.project(mats[h],false);
 vector<Mat>Z;for(int i=0;i<30;i++)Z.push_back(p.project(mats[i]));
 for(int j=0;j<6;j++)if(j!=1) {
 int count=0;for(int d=0;d<625;d++){
 Span q(t[0].size());int u=d;for(int i=0;i<6;i++)if(i!=1&&i!=j){q.add(Z[i*5+u%5]);u/=5;}
 assert(u==0);visits++;
 if(q.contains(t[0]))count++;
 }
 assert(count==0);cout<<"Residual "<<(h-30)/2+1<<", omitted "<<j<<". Zero survivors of 625."<<endl;
 }
 }
 assert(visits==4*5*625);
}
