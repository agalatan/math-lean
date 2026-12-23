// research/burnside-star/rank/LightMoments.cpp
// codex-2127, #768. Degree twelve with four separate triples of light columns.
#include "../../burnside-5/code/shear/ExceptionalModel.hpp"

constexpr int m=52;
#include "DiagonalSpace.hpp"

const string J="aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
const string types[4][2]={
  {"ABBaB","ABaBB"},{"ABBab","ABabb"},{"AABAb","AAbAB"},{"AABab","AAbaB"}
};
const int offsets[]={2,3,4,3}, signs[]={4,1,4,4};
using Moments=array<int,12>;
V target;
V light[12];
Span helpers,heavy,differences;
set<V> lines[5];

E powerLog(const E &h){return logarithm(pw(h,5));}
V powerVector(const Basis &q,const E &h){return projectQ(q,powerLog(h));}
string canonical(const string &x){
  string w=x;
  for(const auto &s:{x,inverseWord(x)})for(size_t i=0;i<s.size();i++)
    w=min(w,(s+s).substr(i,s.size()));
  return w;
}
void imposeShort(Basis &q,const string &w=""){
  if(!w.empty()&&(w.front()^32)!=w.back()&&canonical(w)==w){
    E v=powerLog(spell(w));
    int bit=-1;
    for(int i=0;i<4;i++)for(auto &u:types[i])if(u==w)bit=i/2;
    if(bit<0)impose(q,v);
    else{
      for(int j=0;j<3;j++){
        impose(q,delta(v,1-bit));
        v=delta(v,bit);
      }
      impose(q,v);
    }
  }
  if(w.size()<5)for(char c:string("abAB"))
    if(w.empty()||(w.back()^32)!=c)imposeShort(q,w+c);
}
void model(Basis &q){
  imposeShort(q);
  cout<<"after short laws "<<nc-q.depth()<<endl;
  assert(nc-q.depth()==54);
  for(int s:{1,4}){
    E h=prefix(s,0,0),l=powerLog(h);
    for(const W &w:gen)if(7<=w.e.wt()&&w.e.wt()<=8){
      E u=powerLog(h*w.e);
      for(int j=2;j<N;j++)u.a[j]=(u.a[j]+5-l.a[j])%5;
      impose(q,u);
    }
  }
  initAction(q);
  target=projectQ(q,logarithm(spell(J)));
  assert(degree[lead(target)]>=8);
  assert(count(degree,degree+m,6)==4);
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

V point(const V &v){
  int i=lead(v);
  return i==m?v:plusTimes({},v,rec[v[i]]);
}
void prepare(const Basis &q,int s){
  for(int i=0;i<5;i++)for(int j=0;j<5;j++){
    E h=prefix(s,i,j);
    V v=powerVector(q,h);
    Span changes;
    for(int k=0;k<m;k++)if(degree[k]==6){
      int code=coords[cols[k]];
      const auto it=find_if(gen.begin(),gen.end(),[&](const W &w){return w.e.f()==code;});
      assert(it!=gen.end());
      changes.add(plusTimes(powerVector(q,h*it->e),v,4));
    }
    for(const V &u:translates(v,changes)){
      assert(degree[lead(u)]>=8);
      lines[s].insert(point(u));
    }
  }
  cout<<"slope "<<s<<" projective choices including zero "<<lines[s].size()<<endl;
  assert(lines[s].size()==156&&lines[s].count(V{}));
  for(const auto &v:lines[s]){
    normal(heavy,v);
    for(int bit:{0,1})normal(differences,shift(v,bit));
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
  Span head=differences;
  head.extend(helpers);
  map<V,V> reduced;
  for(int s:{d,e})for(auto v:lines[s])reduced[v]=head.reduce(v);
  V j=head.reduce(target);
  set<Moments> output;
  map<int,int> costs;
  int tested=0,passed=0;
  for(const auto &y:lines[e])for(const auto &z:lines[e])if(y<=z){
    Span two;
    two.add(reduced[y]);two.add(reduced[z]);
    V r=two.reduce(j);
    for(const auto &x:lines[d]){
      // Modulo helpers and all differences, three vectors suffice.
      if(r!=V{}&&point(two.reduce(reduced[x]))!=point(r))continue;
      tested++;
      Span h;
      for(const auto &a:{x,y,z})normal(h,a);
      Span all=h;all.extend(helpers);
      if(all.reduce(target)!=V{})continue;
      passed++;
      auto u=solve(h);
      output.insert(u);
      costs[2+(u[2]?3:1)+(u[8]?4:0)+(u[11]?4:0)]++;
    }
  }
  cout<<"singleton slope "<<d<<": "<<tested<<" tested, "<<passed<<" pass, "
      <<output.size()<<" light vectors"<<endl;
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
