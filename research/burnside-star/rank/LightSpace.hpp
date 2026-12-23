// research/burnside-star/rank/LightSpace.hpp
// codex-2127, #768 and #773. Two degree-twelve tests on the same triples.
#pragma once
#include "../../burnside-5/code/shear/ExceptionalModel.hpp"

constexpr int m=retainLastPairs?55:52;
#include "DiagonalSpace.hpp"

const string J="aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
const string types[4][2]={
  {"ABBaB","ABaBB"},{"ABBab","ABabb"},{"AABAb","AAbAB"},{"AABab","AAbaB"}
};
V target;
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
void imposeShort(Basis &q,size_t limit,const string &w=""){
  if(!w.empty()&&(w.front()^32)!=w.back()&&canonical(w)==w){
    E v=powerLog(spell(w));
    int bit=-1;
    for(int i=0;i<4;i++)for(auto &u:types[i])if(u==w)bit=i/2;
    if(retainLastPairs){
      if(bit!=1)impose(q,v);
    }else if(bit<0)impose(q,v);
    else{
      for(int j=0;j<3;j++){
        impose(q,delta(v,1-bit));
        v=delta(v,bit);
      }
      impose(q,v);
    }
  }
  if(w.size()<limit)for(char c:string("abAB"))
    if(w.empty()||(w.back()^32)!=c)imposeShort(q,limit,w+c);
}
void buildColumns(Basis &q){
  imposeShort(q,5);
  cout<<"after short laws "<<nc-q.depth()<<endl;
  assert(nc-q.depth()==(retainLastPairs?59:54));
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
  for(int i=2;i<4;i++)for(const string &w:types[i])
    assert(degree[lead(powerVector(q,spell(w)))]>=8);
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
  assert(lines[s].size()==(retainLastPairs?531:156)&&lines[s].count(V{}));
  for(const auto &v:lines[s]){
    normal(heavy,v);
    for(int bit:{0,1})normal(differences,shift(v,bit));
  }
}

template<class Accept>
pair<int,int> scanTriples(int d,int e,Accept accept){
  Span head=differences;
  head.extend(helpers);
  map<V,V> reduced;
  for(int s:{d,e})for(auto v:lines[s])reduced[v]=head.reduce(v);
  map<V,vector<V>> fibres;
  for(const V &x:lines[d])fibres[point(reduced[x])].push_back(x);
  V j=head.reduce(target);
  int tested=0,passed=0;
  for(const auto &y:lines[e])for(const auto &z:lines[e])if(y<=z){
    Span two;
    two.add(reduced[y]);two.add(reduced[z]);
    auto test=[&](const V &x){
      tested++;
      Span h;
      for(const auto &a:{x,y,z})normal(h,a);
      Span all=h;all.extend(helpers);
      if(all.reduce(target)!=V{})return;
      passed++;
      accept(h);
    };
    if(two.reduce(j)==V{}){
      for(const V &x:lines[d])test(x);
    }else{
      // The singleton must lie on a line through j + span(y,z).
      // No two distinct translates are proportional in this case.
      for(const V &v:translates(j,two)){
        auto it=fibres.find(point(v));
        if(it!=fibres.end())for(const V &x:it->second)test(x);
      }
    }
  }
  cout<<"singleton slope "<<d<<": "<<tested<<" tested, "<<passed<<" pass"<<endl;
  return {tested,passed};
}
