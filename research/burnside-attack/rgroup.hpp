// Arithmetic in R(2,5) from the HWW presentation; same collector as rgroup.py.
#pragma once
#include <vector>
#include <array>
#include <string>
#include <cstring>
#include <cstdint>
#include "hww_data.hpp"
typedef std::array<uint8_t,34> Vec;   // exponents of x1..x34
struct RGroup {
  const int* tail[35][35]{}; int tlen[35][35]{};   // pairs absent from RELS: no tail
  // maxgen<34 gives the quotient by the generators above maxgen (use the last generator of a weight:
  // 2,3,5,8,10,14,18,22,28,31,33,34 for classes 1..12)
  explicit RGroup(int maxgen=34){ memset(tlen,0,sizeof tlen); for(int r=0;r<NREL;r++){ int n=0; while(n<RELS[r].n && RELS[r].t[n]<=maxgen) n++; if(RELS[r].j<=maxgen){ tail[RELS[r].j][RELS[r].i]=RELS[r].t; tlen[RELS[r].j][RELS[r].i]=n; } } }
  // normal: nondecreasing list of generator indices
  void append(std::vector<uint8_t>& n,int i) const {
    size_t cut=n.size();
    while(cut && n[cut-1]>i) cut--;
    if(cut==n.size()){ pushpow(n,i); return; }
    std::vector<uint8_t> t(n.begin()+cut,n.end());
    n.resize(cut);
    pushpow(n,i);
    for(uint8_t j: t){
      if(n.empty()||n.back()<j) n.push_back(j); else append(n,j);
      const int* tl=tail[j][i]; int L=tlen[j][i];
      for(int q=0;q<L;q++){ int k=tl[q]; if(n.empty()||n.back()<k) n.push_back(k); else append(n,k);}    
    }
  }
  static void pushpow(std::vector<uint8_t>& n,int i){
    size_t c=n.size();
    if(c>=4 && n[c-4]==i) n.resize(c-4); else n.push_back(i);
  }
  static Vec vec(const std::vector<uint8_t>& n){ Vec v; v.fill(0); for(uint8_t i:n) v[i-1]++; return v; }
  static std::vector<uint8_t> list(const Vec& v){ std::vector<uint8_t> n; for(int i=0;i<34;i++) for(int k=0;k<v[i];k++) n.push_back(i+1); return n; }
  Vec mul(const Vec& e,const Vec& f) const { auto n=list(e); for(int i=0;i<34;i++) for(int k=0;k<f[i];k++) append(n,i+1); return vec(n); }
  Vec letter(const Vec& e,char c) const { auto n=list(e); int g=(c=='a'||c=='A')?1:2; int k=(c=='a'||c=='b')?1:4; while(k--) append(n,g); return vec(n); }
  Vec ev(const std::string& w) const { std::vector<uint8_t> n; for(char c:w){ int g=(c=='a'||c=='A')?1:2; int k=(c=='a'||c=='b')?1:4; while(k--) append(n,g);} return vec(n); }
  Vec inv(const Vec& e) const { Vec f=mul(e,e); return mul(f,f); }
};
static inline Vec ONE(){ Vec v; v.fill(0); return v; }
static inline std::string wred(const std::string& w){ std::string s; for(char c:w){ if(!s.empty() && (s.back()^c)==32) s.pop_back(); else s.push_back(c);} return s; }
static inline std::string winv(const std::string& w){ std::string s(w.rbegin(),w.rend()); for(char& c:s) c^=32; return s; }
static inline std::string wsigma(const std::string& w,int k){ k=((k%5)+5)%5; std::string s; for(char c:w){ if(c=='a'){ s+='a'; s+=std::string(k,'B'); } else if(c=='A'){ s+=std::string(k,'b'); s+='A'; } else s+=c; } return wred(s); }
