// Gamma_R = R x| <s> in C++: an element r s^k is stored with the five shear images of r.
#pragma once
#include "fastr.hpp"
#include <string>
#include <vector>
struct GEl { Vec v[5]; int k; bool operator==(const GEl& o) const { return k==o.k && v[0]==o.v[0]; } };
struct Gamma {
  FastR F;
  GEl one() const { GEl e; for(auto& x:e.v) x.fill(0); e.k=0; return e; }
  GEl mul(const GEl& x,const GEl& y) const { GEl r; r.k=(x.k+y.k)%5; for(int j=0;j<5;j++) r.v[j]=F.mul(x.v[j],y.v[(j+x.k)%5]); return r; }
  GEl inv(const GEl& x) const { GEl r; r.k=(5-x.k)%5; for(int j=0;j<5;j++) r.v[j]=F.inv(x.v[(j+r.k)%5]); return r; }
  GEl pw(const GEl& x,int n) const { GEl r=one(); n=((n%5)+5)%5; while(n--) r=mul(r,x); return r; }   // only for elements of order 5 (or n in 0..4)
  GEl pown(const GEl& x,int n) const { GEl r=one(); while(n--) r=mul(r,x); return r; }
  GEl fromword(const std::string& w,int k) const { GEl r; r.k=((k%5)+5)%5; for(int j=0;j<5;j++) r.v[j]=F.ev(wsigma(w,j)); return r; }
  // u_i^e, u_i = a^-i s a^i, i in 0..4
  GEl u(int i,int e) const { std::string L(i,'A'), Rr(i,'a'); GEl x=mul(fromword(L,0),mul(fromword("",1),fromword(Rr,0))); return pown(x,((e%5)+5)%5); }
  bool isone(const GEl& x) const { if(x.k) return false; for(int i=0;i<34;i++) if(x.v[0][i]) return false; return true; }
};
static inline uint64_t hashvec(const Vec& v,int k){ uint64_t h=1469598103934665603ULL^k; for(int i=0;i<34;i++){ h^=v[i]; h*=1099511628211ULL; } return h; }
