// review15c/field.cpp
#include <algorithm>
#include <cassert>
#include <cstdint>
using Digit = uint8_t;
extern "C" int row_ops(int n,int m,int stop,Digit *a,int *piv,int reduced) {
 // Only the first stop columns can be pivots. Select a pivot from the last available row.
 int r=0;
 for(int col=0;col<stop && r<n;col++) {
  int p=n-1;
  while(p>=r && !a[p*m+col])--p;
  if(p<r)continue;
  auto *x=a+r*m;
  if(p!=r) std::swap_ranges(x+col,x+m,a+p*m+col);
  unsigned d=x[col];assert(0<d && d<5);
  d=d*d*d%5;
  for(int j=col;j<m;j++)x[j]=x[j]*d%5;
  for(int i=reduced?0:r+1;i<n;i++)if(i!=r){
   auto*y=a+i*m;
   if(!y[col])continue;
   unsigned c=5-y[col];
   for(int j=col;j<m;j++)y[j]=(y[j]+c*x[j])%5;
  }
  piv[r++]=col;
 }
 return r;
}
