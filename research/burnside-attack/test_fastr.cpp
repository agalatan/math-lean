#include "fastr.hpp"
#include <cstdio>
#include <chrono>
int main(){ FastR F; std::mt19937 rng(1); int bad=0;
  // the "hi[j-1]+=e" shortcut is valid only if hi so far is supported below j or commutes; test hard
  auto T0=std::chrono::steady_clock::now(); double tf=0,ts=0;
  for(int it=0;it<300;it++){ Vec u,v; for(int i=0;i<34;i++){ u[i]=rng()%5; v[i]=rng()%5; }
    if(it%3==1){ for(int i=0;i<10;i++) u[i]=0; } if(it%3==2){ for(int i=0;i<5;i++) v[i]=0; }
    auto a=std::chrono::steady_clock::now(); Vec p=F.mul(u,v); auto b=std::chrono::steady_clock::now(); Vec q=F.G.mul(u,v); auto c=std::chrono::steady_clock::now();
    tf+=std::chrono::duration<double>(b-a).count(); ts+=std::chrono::duration<double>(c-b).count();
    if(p!=q) bad++; }
  printf("mismatches %d of 300; fast %.5f s, plain %.5f s per product\n",bad,tf/300,ts/300);
  const char* W[]={"aabAABaBBabAbbABababABABaBabAbABabbabABBAB","aabABABaBBabAbABababABBABaBabAABabbabAbbAB"};
  for(auto w:W) if(F.ev(w)!=ONE()) { printf("FAIL\n"); return 1; }
  return bad!=0; }
