#define main square_program
#include "Square.cpp"
#undef main
#define LIBRARY_ONLY
#define cap unusedCap
#define best unusedBest
#define roots unusedRoots
#include "Pairs.cpp"
#undef roots
#undef best
#undef cap
#include <set>
#include <map>
string canonical(const string&s){
 string t=s;
 for(int i=1;i<s.size();i++)t=min(t,s.substr(i)+s.substr(0,i));
 return t;
}
set<string> literalMoves(const string& s){
 set<string> children;
 int n=s.size();string d=s+s;
 for(int p=1;2*p<n;p++)for(int i=0;i<n;++i){
   int k=2*p+1;
   if(d.compare(i,k-p,d,i+p,k-p)!=0)continue;
   string r=d.substr(i,p);
   string v=r+r+r+r+r;
   for(;k<=min(n,5*p)&&d[i+k-1]==v[k-1];++k){
     auto z=cyc(inv(v.substr(k))+d.substr(i+k,n-k));
     if(z.size()<=cap)children.insert(canonical(z));
   }
 }
 return children;
}
int main(int argc,char**argv){
 cap=atoi(argv[1]);freeGrowth=1;limit=400000;best=0;
 string t,s,w;
 q.reserve(limit+1);q.push_back({});
 unsigned samples=0;map<string,int> ids;
 unsigned index=0;
 while(cin>>t>>s>>w){
  if(index++%503!=0||w.size()>cap)continue;
  B a=0,b=0;
  for(int j=w.size()-1;j>=0;--j){a=(a<<1)|(w[j]&1); b=(b<<1)|((w[j]>>5)&1);}
  q.resize(1);q.push_back({a,b,unsigned(w.size()),0,0,0,0,0,0});
  expand(1);assert(!stopped);
  set<string> actual;
  for(unsigned j=2;j<q.size();j++){
    auto r=q[j];actual.insert(canonical(show(unpack(r))));
    I h=((I(r.a)^I(r.b>>64))*0x9E3779B97F4A7C15ULL+(I(r.b)^I(r.a>>64)))*0xC2B2AE3D27D4EB4FULL+r.top;
    h^=h>>23;h*=0xC2B2AE3D27D4EB4FULL;h^=h>>34;
    table[h&(L-1)]=0;
  }
  assert(literalMoves(w)==actual);++samples;
 }
 cout<<"Checked "<<samples<<" child sets with direct free reduction, cap "<<cap<<endl;
}
