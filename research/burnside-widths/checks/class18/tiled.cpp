// tiled.cpp
#include <iostream>
#include <string>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <cstring>
#if defined(__AVX512F__)
#include <immintrin.h>
#endif
using namespace std;
string dec(__int128 v){
 bool neg=v<0; string s;
 do{s.push_back('0'+abs(int(v%10)));v/=10;}while(v);
 if(neg)s+='-';
 reverse(s.begin(),s.end());
 return s;
}
#if defined(__AVX512F__)
template<bool sub> static inline __m512i update(uint64_t *lo,uint64_t *hi,int src,int dst,int n,__m512i overflow){
 for(int i=0;i<n;i+=8){
  __m512i a=_mm512_loadu_si512(lo+dst+i),b=_mm512_loadu_si512(lo+src+i);
  __m512i A=_mm512_loadu_si512(hi+dst+i),B=_mm512_loadu_si512(hi+src+i);
  __m512i c=sub?_mm512_sub_epi64(a,b):_mm512_add_epi64(a,b);
  __mmask8 carry=sub?_mm512_cmplt_epu64_mask(a,b):_mm512_cmplt_epu64_mask(c,a);
  __m512i C=sub?_mm512_sub_epi64(A,B):_mm512_add_epi64(A,B);
  C=_mm512_mask_add_epi64(C,carry,C,_mm512_set1_epi64(sub?-1:1));
  __m512i x=_mm512_xor_si512(C,A);
  __m512i y=_mm512_xor_si512(A,B);
  overflow=_mm512_or_si512(overflow,sub?_mm512_and_si512(y,x):_mm512_andnot_si512(y,x));
  _mm512_storeu_si512(lo+dst+i,c);
  _mm512_storeu_si512(hi+dst+i,C);
 }
 return overflow;
}
#endif
// The first six bits determine disjoint streams once the degree-six entries
// from the preceding (positive letter) or updated (negative letter) table are given.
bool expand(const string&w,int n){
 const int P=64,N=n/P,block=256;
 if(n<256)return false;
 vector<uint64_t> lo(n+2*P),hi(n+2*P);lo[1]=1;
 vector<uint64_t> x(block*P),y(block*P);
#if defined(__AVX512F__)
 __m512i overflow=_mm512_setzero_si512();
#endif
 auto step=[&](uint64_t*a,uint64_t*b,int m,char c)->bool{
  bool sub=isupper(c);int i=tolower(c)=='y';
  for(int h=sub?1:m/4;h>=1&&h<m/2;h=sub?h*2:h/2){
   int dst=h*(2+i);
#if defined(__AVX512F__)
   if(h>=8){
    overflow=sub?update<true>(a,b,h,dst,h,overflow):update<false>(a,b,h,dst,h,overflow);
    continue;
   }
#endif
   for(int k=0;k<h;k++){
    uint64_t A=a[dst+k],B=a[h+k],U=b[dst+k],V=b[h+k];
    uint64_t r=sub?A-B:A+B,R=sub?U-V-(A<B):U+V+(r<A);
    if(((U^R)&(sub?(U^V):~(U^V)))>>63)return false;
    a[dst+k]=r;b[dst+k]=R;
   }
  }
  return true;
 };
 for(int i=0;i<int(w.size());i+=block){
  int m=min(block,int(w.size())-i);
  for(int j=0;j<m;j++){
   char c=w[i+j];
   if(isupper(c)&&!step(lo.data(),hi.data(),2*P,c))return false;
   memcpy(x.data()+j*P,lo.data()+P,8*P);memcpy(y.data()+j*P,hi.data()+P,8*P);
   if(islower(c)&&!step(lo.data(),hi.data(),2*P,c))return false;
  }
  for(int k=0;k<P;k++){
   auto a=lo.data()+2*P+k*N,b=hi.data()+2*P+k*N;
   for(int j=0;j<m;j++){
    a[1]=x[j*P+k];b[1]=y[j*P+k];
    if(!step(a,b,N,w[i+j]))return false;
   }
  }
 }
#if defined(__AVX512F__)
 if(_mm512_cmpgt_epi64_mask(_mm512_setzero_si512(),overflow))return false;
#endif
 for(int h=1;h<n;h*=2)for(int j=0;j<h;j++){
  int u=0;
  for(int i=1;i<h;i*=2)u=2*u+!!(j&i);
  int pos=h<=P?h+u:2*P+N*(u%P)+(h+u)/P;
  unsigned __int128 q=((unsigned __int128)hi[pos]<<64)+lo[pos];
  __int128 a;memcpy(&a,&q,sizeof(a));
  cout<<dec(a)<<"\n";
 }
 return true;
}
int main(int argc,char**argv){
 int d=stoi(argv[1]);string input,w;
 cin>>input;
 for(char c:input){
  if(w.size()&&(c^w.back())==32)w.pop_back();
  else w+=c;
 }
 cerr<<"suffix "<<w.size()<<" letters after free reduction\n";
 int n=2<<d;
 if(!expand(w,n)){cerr<<"signed 128-bit overflow\n";return 1;}
 return 0;
}
