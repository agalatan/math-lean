// codex-8e3d, #693 and #697. Common S150 and S151 calculation in Q.
#pragma once
// The logarithm and conjugation routines follow burnside-star/rank/Phases.cpp.
constexpr int n=14;
#include <Magnus.hpp>
#include <array>
#include <map>
#include <set>

int logOrder(const Basis &b){return nc+8-b.depth();}
E spell(const string &s){
  E z;
  for(char c:s){
    assert(c=='a'||c=='b'||c=='A'||c=='B');
    z=z*(c=='a'?A:c=='b'?B:c=='A'?inv(A):inv(B));
  }
  return z;
}
E logarithm(E z){
  assert(z.wt()>=5);
  E t=dotp(z,z);
  for(int j=2;j<N;j++)z.a[j]=(z.a[j]+2*t.a[j])%5;
  return z;
}
Row project(const E &z){
  Row r;
  r.reserve(nc);
  for(int j:coords)r.push_back(z.a[j]);
  return r;
}
// For Z=X or Y, solve delta*(1+Z) = Z*l-l*Z by increasing degree.
E delta(const E &l,int bit){
  E out;
  for(int j=2;j<N;j++){
    int half=1<<(len[j]-1);
    int v=(int(bool(j&half))==bit)?l.a[(j&(half-1))+half]:0;
    if((j&1)==bit)v-=l.a[j>>1]+out.a[j>>1];
    out.a[j]=(v+10)%5;
  }
  return out;
}
void impose(Basis &b,const E &l){
  if(!b.independent(project(l),true))return;
  if(l.wt()<n)for(int t:{0,1})impose(b,delta(l,t));
}
Basis modDegree(Basis b,int degree){
  for(int j=0;j<nc;j++)if(len[coords[j]]>=degree){
    Row e(nc);e[j]=1;b.add(e);
  }
  return b;
}
string inverseWord(const string &s){
  string r;
  for(auto it=s.rbegin();it!=s.rend();it++)r+=char((*it)^32);
  return r;
}
// Free cyclically reduced roots, identifying only rotation and inversion.
void shortLaws(Basis &b,const string &s=""){
  if(!s.empty() && (s.front()^32)!=s.back()){
    bool least=true;
    for(const string &u:{s,inverseWord(s)})
      for(size_t j=0;j<u.size();j++)if((u+u).substr(j,u.size())<s)least=false;
    if(least)impose(b,logarithm(pw(spell(s),5)));
  }
  if(s.size()<5)for(char c:string("abAB"))
    if(s.empty()||(s.back()^32)!=c)shortLaws(b,s+c);
}

// The root prefix has weight d. A Newton grid through degree 11
// suffices for first differences through degree 12.
struct Sample {
  Basis &through8,&central;
  int visits=0;
  void sample(const E &g,int d,int j,int budget){
    E l=logarithm(pw(g,5));
    through8.add(project(l));
    for(int t:{0,1})central.add(project(delta(l,t)));
    visits++;
    for(int i=j;i<int(gen.size());i++){
      int cost=gen[i].e.wt()-d;
      if(cost>budget)break;
      assert(cost>0);
      E x=g;
      for(int k=1;k<=4 && k*cost<=budget;k++){
        x=x*gen[i].e;
        sample(x,d,i+1,budget-k*cost);
      }
    }
  }
};
