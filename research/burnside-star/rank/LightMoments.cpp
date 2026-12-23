// research/burnside-star/rank/LightMoments.cpp
// codex-2127, #768. Degree twelve with four separate triples of light columns.
constexpr bool retainLastPairs=false;
#include "LightSpace.hpp"

const int offsets[]={2,3,4,3}, signs[]={4,1,4,4};
using Moments=array<int,12>;
V light[12];

void model(Basis &q){
  buildColumns(q);
  for(int i=0;i<4;i++){
    int bit=i/2;
    V v=powerVector(q,spell(types[i][0])),w=powerVector(q,spell(types[i][1]));
    assert(degree[lead(v)]>=8&&degree[lead(w)]>=8);
    for(int j=0;j<3;j++){
      light[3*i+j]=v;
      assert(helpers.add(v));
      V t=v;
      for(int k=0;k<offsets[i];k++)t=plusTimes(t,shift(t,bit));
      assert(w==plusTimes({},t,signs[i]));
      assert(shift(v,1-bit)==V{}&&shift(w,1-bit)==V{});
      v=shift(v,bit);
      w=shift(w,bit);
    }
    assert(v==V{}&&w==V{});
  }
}

// Solve for the light part by deleting one column at a time.
Moments solve(const Span &h){
  Span all=h;
  for(const V &v:light)assert(all.add(v));
  assert(all.reduce(target)==V{});
  Moments u{};
  V r=target;
  for(int i=0;i<12;i++){
    Span b=h;
    for(int k=i+1;k<12;k++)b.add(light[k]);
    V c=b.reduce(light[i]),z=b.reduce(r);
    int j=lead(c);
    assert(j<m);
    u[i]=z[j]*rec[c[j]]%5;
    r=plusTimes(r,light[i],5-u[i]);
  }
  assert(h.reduce(r)==V{});
  return u;
}

void triples(int d,int e){
  set<Moments> output;
  map<int,int> costs;
  auto [tested,passed]=scanTriples(d,e,[&](const Span &h){
    auto u=solve(h);
    output.insert(u);
    costs[2+(u[2]?3:1)+(u[8]?4:0)+(u[11]?4:0)]++;
  });
  cout<<output.size()<<" light vectors"<<endl;
  assert(tested==8800&&passed==6250&&output.size()==115);
  assert((costs==map<int,int>{{5,200},{7,370},{9,1630},{11,830},{13,3220}}));
  for(auto [k,num]:costs)cout<<"cost "<<k<<" on "<<num<<" triples"<<endl;
  set<pair<int,int>> pairs;
  for(const auto &u:output){
    int q=u[2],r=u[5],s=u[8],t=u[11];
    assert((u==Moments{4,4,q,0,1,r,0,0,s,0,0,t}));
    assert((2*q+r-2*s-t-2)%5==0);
    if(!s&&!t)pairs.emplace(q,r);
  }
  assert((pairs==set<pair<int,int>>{{1,0},{3,1},{4,4}}));
}
void fixed(const Basis &q){
  E u=bracket("aaabab"),v=bracket("aababb");
  E x=A*B*u,y=A*inv(B)*u;
  E z=A*inv(B)*bracket("abb")*pw(bracket("abbb"),3)*u*pw(v,3);
  Span h;
  for(const E &w:{x,y,z})normal(h,powerVector(q,w));
  assert((solve(h)==Moments{4,4,4,0,1,4,0,0,3,0,0,4}));
  cout<<"Fixed classes verified"<<endl;
}
void unrestricted(const Basis &q){
  E h=bracket("ab");
  assert(powerVector(q,h)==V{});
  for(string w:{"aaab","aabb","abbb"})
    assert(heavy.reduce(powerVector(q,h*bracket(w)))==V{});
  assert(heavy.piv.size()==23);
  V a=heavy.reduce(light[0]),b=heavy.reduce(light[3]);
  Span test;
  assert(test.add(a)&&test.add(b));
  assert(heavy.reduce(target)==plusTimes({},a,4));
  for(int i=0;i<6;i++){
    V u=heavy.reduce(light[i]);
    assert(i%3==0||u==V{});
    assert(heavy.reduce(light[6+i])==plusTimes({},u,4));
  }
  cout<<"Mass constraints verified with zero-vector roots"<<endl;
}
int main(){
  setup();
  while(len[coords.back()]>12)coords.pop_back();
  nc=coords.size();
  Basis q;model(q);
  prepare(q,1);prepare(q,4);
  unrestricted(q);
  fixed(q);
  triples(1,4);triples(4,1);
}
