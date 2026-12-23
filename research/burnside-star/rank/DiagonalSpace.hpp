// research/burnside-star/rank/DiagonalSpace.hpp
// codex-2127, #768. Each verifier sets m to the dimension through degree twelve.
#pragma once
using V=array<unsigned char,m>;
vector<int> cols;
int degree[m+1];
int lead(const V &v){
  for(int i=0;i<m;i++)if(v[i])return i;
  return m;
}
V plusTimes(V x,const V &y,int t=1){
  for(int i=0;i<m;i++)x[i]=(x[i]+t*y[i])%5;
  return x;
}
struct Span {
  V rows[m]{};
  vector<int> piv;
  V reduce(V x)const{
    for(int i:piv)if(x[i]){
      int t=5-x[i];
      for(int j=i;j<m;j++)x[j]=(x[j]+t*rows[i][j])%5;
    }
    return x;
  }
  bool add(V x){
    x=reduce(x);
    int i=lead(x);
    if(i==m)return false;
    rows[i]=plusTimes({},x,rec[x[i]]);
    piv.insert(lower_bound(piv.begin(),piv.end(),i),i);
    return true;
  }
  void extend(const Span &b){for(int i:b.piv)add(b.rows[i]);}
};

// Log coordinates on D5/D13 in the chosen quotient.
V projectQ(const Basis &q,const E &l){
  Row r=project(l);
  for(int i=0;i<nc && len[coords[i]]<=12;i++)if(r[i]&&!q.b[i].empty()){
    int t=5-r[i];
    for(int j=i;j<nc && len[coords[j]]<=12;j++)r[j]=(r[j]+t*q.b[i][j])%5;
  }
  V v{};
  for(int j=0;j<m;j++)v[j]=r[cols[j]];
  return v;
}
V diff[m][2];
V shift(const V &x,int bit){
  V v{};
  for(int i=0;i<m;i++)if(x[i])v=plusTimes(v,diff[i][bit],x[i]);
  return v;
}
void normal(Span &s,const V &x){
  if(s.add(x))for(int bit:{0,1})normal(s,shift(x,bit));
}
void initAction(const Basis &q){
  for(int j=0;j<nc;j++)if(q.b[j].empty()&&len[coords[j]]<=12)cols.push_back(j);
  assert(cols.size()==m);
  degree[m]=13;
  for(int i=m-1;i>=0;i--){
    int k=coords[cols[i]];
    degree[i]=len[k];
    string w;
    for(int j=len[k]-1;j>=0;j--)w+="ab"[(k>>j)&1];
    E l=logarithm(lyndon(w)?bracket(w):pw(bracket(w.substr(0,w.size()/5)),5));
    V x=projectQ(q,l);
    assert(lead(x)==i && x[i]==1);
    // Solve the unitriangular system for Ad_a-1 and Ad_b-1.
    for(int bit:{0,1}){
      V v=projectQ(q,delta(l,bit));
      for(int j=i+1;j<m;j++)if(x[j])v=plusTimes(v,diff[j][bit],5-x[j]);
      assert(degree[lead(v)]>degree[i]);
      diff[i][bit]=v;
    }
  }
}

set<V> translates(const V &v,const Span &s){
  set<V> images{v};
  for(int k:s.piv){
    auto previous=images;
    for(const V &x:previous)for(int t=1;t<=4;t++)
      images.insert(plusTimes(x,s.rows[k],t));
  }
  return images;
}

E prefix(int slope,int i,int j){
  return A*pw(B,slope)*pw(bracket("abb"),i)*pw(bracket("abbb"),j);
}
