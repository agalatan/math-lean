// Faster arithmetic in R(2,5) on exponent vectors, checked against the plain collector of rgroup.hpp.
//   u * x_k^f = u_{<=k} * x_k^f * prod_{j>k} (x_j^{u_j})^{x_k^f},   and elements of gamma_p, gamma_q with p+q>12 commute.
#pragma once
#include "rgroup.hpp"
#include <random>
static const int WT[35]={0,1,1,2,3,3,4,4,4,5,5,6,6,6,6,7,7,7,7,8,8,8,8,9,9,9,9,9,9,10,10,10,11,11,12};
struct FastR {
  RGroup G;
  Vec Q[35][35][5][5];  // Q[j][k][f][e] = (x_j^e)^(x_k^f) for j>k, as a vector supported on generators >= j
  bool trivialQ[35][35];
  FastR(){
    for(int j=1;j<=34;j++) for(int k=1;k<j;k++){
      trivialQ[j][k]=(WT[j]+WT[k]>12);
      for(int f=1;f<5;f++) for(int e=1;e<5;e++){
        std::vector<uint8_t> n;                    // x_k^-f x_j^e x_k^f
        for(int q=0;q<5-f;q++) G.append(n,k);
        for(int q=0;q<e;q++) G.append(n,j);
        for(int q=0;q<f;q++) G.append(n,k);
        Q[j][k][f][e]=RGroup::vec(n);
      }
    }
  }
  static int lead(const Vec& v){ for(int i=0;i<34;i++) if(v[i]) return i+1; return 35; }
  // u *= v
  void mulin(Vec& u,const Vec& v) const {
    int lu=lead(u), lv=lead(v);
    if(lv==35) return;
    if(lu==35){ u=v; return; }
    if(WT[lu]+WT[lv]>12){ for(int i=0;i<34;i++){ u[i]+=v[i]; if(u[i]>=5) u[i]-=5; } return; }
    for(int k=lv;k<=34;k++){ int f=v[k-1]; if(!f) continue;
      // tail part of u above k
      bool any=false; for(int j=k+1;j<=34;j++) if(u[j-1]){ any=true; break; }
      if(!any){ u[k-1]=(u[k-1]+f)%5; continue; }
      Vec hi; hi.fill(0); bool started=false;
      Vec t=u;
      for(int j=k;j<34;j++) u[j]=0;
      u[k-1]=(u[k-1]+f)%5;
      for(int j=k+1;j<=34;j++){ int e=t[j-1]; if(!e) continue;
        if(trivialQ[j][k]){ hi[j-1]=(hi[j-1]+e)%5; started=true; }   // commutes with x_k; still must be multiplied in order
        else { if(!started){ hi=Q[j][k][f][e]; started=true; } else mulin(hi,Q[j][k][f][e]); }
      }
      // u (supported on <=k) times hi (supported on >k): concatenation
      for(int j=k;j<34;j++) u[j]=hi[j];
    }
  }
  Vec mul(Vec u,const Vec& v) const { mulin(u,v); return u; }
  Vec inv(const Vec& u) const { Vec r=mul(u,u); return mul(r,r); }
  Vec pw(const Vec& u,int k) const { k=((k%5)+5)%5; Vec r; r.fill(0); while(k--) mulin(r,u); return r; }
  Vec gen(int i,int e=1) const { Vec v; v.fill(0); v[i-1]=e; return v; }
  Vec ev(const std::string& w) const { Vec r; r.fill(0); for(char c:w){ mulin(r,gen((c=='a'||c=='A')?1:2,(c=='a'||c=='b')?1:4)); } return r; }
  Vec comm(const Vec& x,const Vec& y) const { return mul(mul(inv(x),inv(y)),mul(x,y)); } // x^-1 y^-1 x y
};
