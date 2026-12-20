// Elements of the pentagon subgroup that commute with a given g in Gamma_R, as short pentagon words.
// For all reduced syllable words P with at most n syllables compute P^-1 g P; two words with the same conjugate
// give W = P1 P2^-1 in the centralizer.  Prints the pairs for which W is not a power of g.
// usage: collide "<g as syllables, e.g. 3:1,4:3,1:1,0:2>" n [maxprint]
#include "gamma.hpp"
#include <unordered_map>
#include <cstdio>
#include <cstdlib>
#include <sstream>
Gamma G; GEl U[5][5], Ui[5][5]; int N; long cnt=0, coll=0, printed=0, maxprint=200;
GEl g, gp[5], gm[5];
struct Rec { Vec v; Vec pv; uint8_t pk; uint32_t code; uint8_t len; };
std::unordered_multimap<uint64_t,Rec> tab;
static std::string show(const std::vector<int>& w){ std::string s; for(int x:w){ s+="u"+std::to_string(x/5)+"^"+std::to_string(x%5)+" "; } return s; }
static GEl evalw(const std::vector<int>& w){ GEl r=G.one(); for(int x:w) r=G.mul(r,U[x/5][x%5]); return r; }
static std::vector<int> decode(uint64_t code,int len){ std::vector<int> w(len); for(int i=len-1;i>=0;i--){ w[i]=code%25; code/=25; } return w; }
void dfs(std::vector<int>& w,const GEl& K,const GEl& Pel,uint64_t code){
  cnt++;
  uint64_t h=hashvec(K.v[0],K.k);
  auto range=tab.equal_range(h); bool dup=false;
  for(auto it=range.first;it!=range.second;++it) if(it->second.v==K.v[0]){
    // W = P1 P2^-1 is a power of g  iff  g^-j P1 = P2 for some j
    bool power=false;
    for(int j=0;j<5 && !power;j++) if((gm[j].k+Pel.k)%5==it->second.pk && G.F.mul(gm[j].v[0],Pel.v[gm[j].k])==it->second.pv) power=true;
    if(!power){ coll++; if(printed<maxprint){ printed++; auto w2=decode(it->second.code,it->second.len);
        printf("P1= %s| P2= %s| degW=%d\n",show(w).c_str(),show(w2).c_str(),(Pel.k+5-it->second.pk)%5); fflush(stdout);} }
    dup=true; break;   // one representative per conjugate is enough
  }
  if(!dup) tab.insert({h,Rec{K.v[0],Pel.v[0],(uint8_t)Pel.k,(uint32_t)code,(uint8_t)w.size()}});
  if((int)w.size()==N) return;
  for(int i=0;i<5;i++){ if(!w.empty() && w.back()/5==i) continue;
    for(int e=1;e<5;e++){ w.push_back(5*i+e); dfs(w,G.mul(Ui[i][e],G.mul(K,U[i][e])),G.mul(Pel,U[i][e]),code*25+5*i+e); w.pop_back(); } }
}
int main(int argc,char**argv){
  for(int i=0;i<5;i++) for(int e=0;e<5;e++){ U[i][e]=G.u(i,e); Ui[i][e]=G.inv(U[i][e]); }
  g=G.one(); std::stringstream ss(argv[1]); std::string tok;
  while(std::getline(ss,tok,',')){ int i,e; sscanf(tok.c_str(),"%d:%d",&i,&e); g=G.mul(g,U[i][e]); }
  N=atoi(argv[2]); if(argc>3) maxprint=atol(argv[3]);
  GEl f=G.pown(g,5); printf("g has degree %d, g^5 %s\n",g.k,G.isone(f)?"= 1":"!= 1");
  gp[0]=G.one(); for(int j=1;j<5;j++) gp[j]=G.mul(gp[j-1],g);
  for(int j=0;j<5;j++) gm[j]=G.inv(gp[j]);
  fflush(stdout);
  std::vector<int> w; dfs(w,g,G.one(),0);
  printf("words %ld, distinct conjugates %zu, pairs outside <g>: %ld\n",cnt,tab.size(),coll);
}
