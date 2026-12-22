// Search for helpers: reduced words c in a,b with  c * sigma^e(w) = w * sigma^k(c)  in R(2,5),
// i.e. (c s^e) commutes with g = w s^k in R x| <s>, where s acts by the shear a -> a b^-1, b -> b.
// usage: helper_search w k e maxlen      prints every solution c, by length.
#include "rgroup.hpp"
#include <cstdio>
#include <cstdlib>
RGroup G6(14), G(34);
std::string w; int K,E,maxlen; std::string sw; Vec W6;
long nodes=0, pre=0, found=0;
static Vec app(const RGroup& g,Vec v,const std::string& s){ for(char c:s) v=g.letter(v,c); return v; }
void dfs(std::string& c,const Vec& e1,const Vec& e2,int alpha){
  nodes++;
  if(!c.empty() && alpha%5==0){
    if(app(G6,e1,sw)==e2){ pre++;
      if(G.ev(c+sw)==G.ev(w+wsigma(c,K))){ found++; printf("%zu %s\n",c.size(),c.c_str()); fflush(stdout);} }
  }
  if((int)c.size()==maxlen) return;
  for(char x: std::string("abAB")){
    if(!c.empty() && (c.back()^x)==32) continue;
    c.push_back(x);
    dfs(c,G6.letter(e1,x),app(G6,e2,wsigma(std::string(1,x),K)),alpha+(x=='a')-(x=='A')+5);
    c.pop_back();
  }
}
int main(int argc,char**argv){ w=argv[1]; K=atoi(argv[2]); E=atoi(argv[3]); maxlen=atoi(argv[4]);
  sw=wsigma(w,E); std::string c; dfs(c,ONE(),G6.ev(w),0);
  fprintf(stderr,"nodes %ld prefilter %ld found %ld\n",nodes,pre,found); }
