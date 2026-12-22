#include "rgroup.hpp"
#include <cstdio>
#include <chrono>
int main(){ RGroup G; const char* W[]={"aabAABaBBabAbbABababABABaBabAbABabbabABBAB","aabABABaBBabAbABababABBABaBabAABabbabAbbAB","aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB","aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB"};
 auto t=std::chrono::steady_clock::now();
 for(auto w:W){ if(G.ev(w)!=ONE()){ printf("FAIL %s\n",w); return 1; } }
 if(G.ev("abAB")==ONE()) return 1;
 printf("ok %.4f s for 4 words\n",std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()); }
