// Twenty.cpp
#include "p34.h"
#ifdef NDEBUG
#error Enable assertions to verify the enumeration
#endif

P conjugate(P a,P g) { return iv(g)*a*g; }
P pal(P a,P g) { return a*powp(conjugate(a,g)*a,2); }
int centralCount=0,total=0;
void walk(P a,int level,bool expected) {
  assert(a!=P{});
  if(level==4) {
    ++total;
    bool ok=(c(a,x)==P{});
    assert(ok==expected);
    centralCount+=ok;
    return;
  }
  for(int j:{1,2}) for(int i:{1,2}) {
    P t=powp(x,j),v=powp(a,i),w=conjugate(v,t),u=conjugate(w,t);
    P choices[]{iv(v)*w,v*iv(w),pal(v,t),iv(v*v)*w*u,v*v*iv(w)*iv(u)};
    if(level<2) {
      assert(choices[3]==pal(w*u,t*t));
      assert(choices[4]==pal(iv(w)*iv(u),t*t));
    }
    for(int z=0;z<5;z++) walk(choices[z],level+1,level==1 ? z>=2 : expected);
  }
}
int main() {
  init();
  walk(y,0,false);
  assert(total==160000 && centralCount==96000);
  cout<<total<<" nonidentity words with "<<centralCount<<" centralizing g1.\n";
}
