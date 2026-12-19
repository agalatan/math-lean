// Detect.cpp
#include "p34.h"
#ifdef NDEBUG
#error Enable assertions to verify the enumeration
#endif

P conjugate(P a,P g) { return iv(g)*a*g; }
P pal(P a,P g) { return a*powp(conjugate(a,g)*a,2); }
map<int,int> histogram;
void walk(P a,int level,bool expected) {
  assert(a!=P{});
  if(level==3) {
    P z=c(a,x);
    assert(z!=P{});
    int j=1;
    while(j<=34 && z[j]==0) j++;
    assert((j>=15)==expected); assert(j==(expected?16:11));assert(z[26]==2*a[6]%5 && z[26]);
    histogram[j]++;
    return;
  }
  for(int j:{1,2}) for(int i:{1,2}) {
    P t=powp(x,j),v=powp(a,i),w=conjugate(v,t),u=conjugate(w,t);
    P choices[]{iv(v)*w,v*iv(w),pal(v,t),iv(v*v)*w*u,v*v*iv(w)*iv(u)};
    for(int z=0;z<5;z++) walk(choices[z],level+1,level==0 ? z>=2 : expected);
  }
}
int main() {
  init();
  walk(y,0,false);
  for(auto [j,k]:histogram)cout<<j<<" "<<k<<"\n";
}
