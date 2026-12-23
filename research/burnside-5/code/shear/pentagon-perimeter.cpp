// codex-8e3d, #758. Signed fifth powers in the S150 quotient Q, outside Lean.
#include "ExceptionalModel.hpp"

using Cell=pair<string,int>;
E powerLog(const string &s){return logarithm(pw(spell(s),5));}
bool in(Basis &b,const E &l){return !b.independent(project(l));}
void plusTimes(E &z,const E &v,int m){
  for(int j=2;j<N;j++)z.a[j]=(z.a[j]+m*v.a[j])%5;
}

// Pair search through 11 in all directions. At 13 retain just the b-line
// (S166). Rotate and invert only after testing for ordinary proper powers.
set<string> types;
void visit(const string &w,int x,int y){
  int size=w.size();
  if(((6<=size&&size<=11)||(size==13&&x%5==0&&y%5))&&(w+w).find(w,1)==w.size()){
    string least=w;
    for(const auto &u:{w,inverseWord(w)})
      for(size_t i=0;i<u.size();++i)
        least=min(least,(u+u).substr(i,u.size()));
    types.insert(least);
  }
  for(int i:{1,-1,2,-2})for(int k:{1,-1,2,-2})if(size+abs(i)+abs(k)<=13)
    visit(w+string(abs(i),i>0?'a':'A')+string(abs(k),k>0?'b':'B'),x+i,y+k);
}

// Reduce log rows against the short laws, retaining just the non-pivots.
string normal(const Basis &q,const E &l){
  Row r=project(l);
  string v;
  for(int j=0;j<nc;j++){
    if(q.b[j].empty()){v+=char('0'+r[j]);continue;}
    if(r[j]){
      int t=5-r[j];
      for(int k=j;k<nc;k++)r[k]=(r[k]+t*q.b[j][k])%5;
    }
  }
  assert(int(v.size())==logOrder(q)-8);
  return v;
}
// Right conjugation J^v = v^-1 J v.
using State=pair<int,int>;
map<string,State> orbit(const Basis &q,const E &j){
  map<State,E> rows;
  map<string,State> lookup;
  vector<State> todo{{0,0}};
  rows[{0,0}]=j;
  lookup[normal(q,j)]={0,0};
  for(size_t i=0;i<todo.size();i++){
    auto [p,z]=todo.at(i);
    for(char c:string("ab")){
      State s=c=='a'?State{(p+1)%5,z}:State{p,(z+p+2)%5};
      E l=ad(c=='a'?inv(A):inv(B),rows.at(todo[i]));
      string r=normal(q,l);
      if(rows.count(s))assert(lookup.at(r)==s);
      else {
        assert(!lookup.count(r));
        rows[s]=l;lookup[r]=s;todo.push_back(s);
      }
    }
  }
  assert(rows.size()==25&&lookup.size()==25);
  return lookup;
}
void exact(Basis &q,const E &j){
  const string y1="AABAAbaaBaabb",y2="AABAAbbaaBaab";
  auto lookup=orbit(q,j);
  Basis h=q,d=q;
  impose(h,j);
  for(int t:{0,1})impose(d,delta(j,t));
  int count=0,passes=0;
  map<string,int> hits;
  for(const auto &s:types)if(s.size()==13){
    count++;
    E l=powerLog(s);
    if(!in(h,l)||in(d,l))continue;
    int success=0;
    for(int k:{1,-1,2,-2}){
      E u;
      plusTimes(u,l,5+k);
      string r=normal(q,u);
      if(lookup.count(r)){
        auto [p,z]=lookup.at(r);
        cout<<s<<" exponent "<<k<<" state "<<p<<","<<z<<endl;
        success++;
        if(abs(k)==1)hits[s]=k;
      }
    }
    assert(success==1);
    passes++;
  }
  cout<<"Types at 13 "<<count<<", good closures "<<passes<<", exact signed fifths "<<hits.size()<<endl;
  assert(count==3044&&passes==22&&hits.size()==2);
  assert(hits.at(y1)==1&&hits.at(y2)==-1);
  assert((lookup.at(normal(q,powerLog(y1)))==State{3,4}));
  assert((lookup.at(normal(q,powerLog(inverseWord(y2))))==State{2,1}));
  assert(normal(q,ad(spell("ABA"),powerLog(y1)))==normal(q,j));
  assert(normal(q,ad(spell("aaB"),powerLog(inverseWord(y2))))==normal(q,j));
}
vector<int> weights;
int degree(string v){
  auto i=v.find_first_not_of('0');
  return i==string::npos?15:weights.at(i);
}
E op(const E &x,const E &t){
  E z=ad(t,x);
  plusTimes(z,x,4);
  return z;
}

// [x,y]=x^-1 y^-1 x y, left-nested. Check both this convention
// and the left-conjugation difference used for the S166 law.
void counter(Basis &q){
  for(int j=0;j<nc;j++)if(q.b[j].empty())weights.push_back(len[coords[j]]);
  auto wt=[&](const E &x){return degree(normal(q,logarithm(x)));};
  E u=spell("AABBAbaB"),g=A*B,m=pw(g,-3)*u,l=pw(u,5);
  assert(m.wt()==2&&m.a[5]==2&&comm(m,g).wt()==3);
  assert(wt(pw(spell("AABBab"),5))==8);
  assert(wt(l)==10);
  E v=comm(l,g),t=comm(l,B),r=comm(t,g);
  cout<<"[l,g] "<<wt(v)<<", [l,g,g] "<<wt(comm(v,g))
      <<", [[m,g],l] "<<wt(comm(comm(m,g),l))<<endl;
  cout<<"[l,b] "<<wt(t)<<", [l,b,g] "<<wt(r)
      <<", [l,b,g,g] "<<wt(comm(r,g))<<endl;
  E x=logarithm(l),y=op(x,g),z=op(op(x,B),g);
  auto deg=[&](const E &a){return degree(normal(q,a));};
  assert(wt(v)==12&&wt(comm(v,g))==14&&wt(comm(comm(m,g),l))==14);
  assert(wt(t)==11&&wt(r)==12&&wt(comm(r,g))==14);
  assert(deg(y)==12&&deg(op(y,g))==14&&deg(z)==12&&deg(op(z,g))==14);
  E left=inv(l)*g*l*inv(g);
  assert(wt(pw(left,3)*inv(comm(m,l)))==12);
  assert(wt(pw(left,3)*inv(comm(l,m)))>=13);
  // pi(ABBabb)=0. Thus the S166 equality implies J is in the product
  // (ker pi)^5 [Q,K], despite being outside each individual factor.
  assert(normal(q,powerLog("ABaBAbaB"))==normal(q,powerLog("ABBabb")));
  cout<<"Left differences g, gg, bg, bgg "<<deg(y)<<" "<<deg(op(y,g))<<" "<<deg(z)<<" "<<deg(op(z,g))<<endl;
}


// Left conjugators in Q for the surviving signed types.
const map<Cell,string> witness={
  {{"AABabab",-1},"babbaabbab"}, {{"AAbabaB",1},"baabbbabb"},
  {{"AAbABAbAbb",-1},"aaaabaaaabbabaa"}, {{"AAbbAbABAb",1},"aabababbabbbab"},
  {{"AABaBab",-1},"bbbbabaabbbb"}, {{"AAbaBaB",1},"bbabbabbbaa"},
  {{"AABAbABABB",1},"babbaaababbba"}, {{"AABBABAbAB",-1},"aaabbababbab"}
};

// Log coordinates in Q are 48 bytes, each holding an element of F5.
using V=array<int,48>;
V vec(const Basis &q,const E &e){
  string r=normal(q,e);
  assert(r.size()==48);
  V v{};
  for(int i=0;i<48;i++)v[i]=r[i]-'0';
  return v;
}
void addScaled(V &r,const V &s,int k){
  for(int i=0;i<48;i++)r[i]=(r[i]+k*s[i])%5;
}
struct Span {
  vector<int> piv;
  vector<V> basis;
  bool insert(V r){
    for(size_t i=0;i<piv.size();i++)addScaled(r,basis[i],5-r[piv[i]]);
    for(int j=0;j<48;j++)if(r[j]){
      int f=rec[r[j]];
      for(int &x:r)x=x*f%5;
      piv.push_back(j);
      basis.push_back(r);
      return true;
    }
    return false;
  }
};
// Keep actual log representatives of independent rows so each elementary
// conjugation difference can be computed once with the Magnus arithmetic.
struct Action {
  const Basis &q;
  Span span;
  vector<E> rep;
  vector<V> images[2];
  explicit Action(const Basis &p):q(p){}
  void learn(E x){
    V r=vec(q,x);
    for(size_t i=0;i<span.piv.size();i++){
      int t=r[span.piv[i]];
      if(!t)continue;
      addScaled(r,span.basis[i],5-t);
      plusTimes(x,rep[i],5-t);
    }
    if(!span.insert(r))return;
    int f=rec[r[span.piv.back()]];
    for(auto &t:x.a)t=int(t)*f%5;
    assert(vec(q,x)==span.basis.back());
    rep.push_back(x);
  }
  void finish(){
    for(size_t i=0;i<rep.size();i++)for(int k:{0,1}){
      E d=delta(rep[i],k);
      images[k].push_back(vec(q,d));
      learn(d);
    }
  }
  V diff(V r,int k) const {
    V out{};
    for(size_t i=0;i<span.piv.size();i++){
      int t=r[span.piv[i]];
      if(!t)continue;
      addScaled(out,images[k][i],t);
      addScaled(r,span.basis[i],5-t);
    }
    assert(r==V{});
    return out;
  }
  Span differences(const V &v) const {
    Span s;
    for(int k:{0,1})s.insert(diff(v,k));
    for(size_t i=0;i<s.basis.size();i++)for(int k:{0,1})
      s.insert(diff(s.basis[i],k));
    return s;
  }
  set<V> conjugates(const V &v) const {
    set<V> seen{v};
    vector<V> todo{v};
    for(size_t i=0;i<todo.size();i++)for(int k:{0,1}){
      V r=todo[i];
      addScaled(r,diff(r,k),1);
      if(seen.insert(r).second)todo.push_back(r);
    }
    return seen;
  }
};

void twoLaws(const Action &action,const Basis &q,const E &j){
  E x=powerLog("AAbbaBB"),y=powerLog("ABaBAbaB");
  E check=j;
  for(string g:{"bba","bb"})plusTimes(check,ad(spell(g),x),4);
  for(string g:{"BB","Babba"})plusTimes(check,ad(spell(g),x),1);
  plusTimes(check,y,3);
  assert(vec(q,check)==V{});
  V v=vec(q,x),w=vec(q,y),target=vec(q,j);
  auto xs=action.conjugates(v),js=action.conjugates(target);
  assert(xs.size()==15625&&js.size()==25&&action.conjugates(w).size()==1);
  Span dx=action.differences(v);
  for(int k=0;k<5;k++){
    V r=target;addScaled(r,w,5-k);
    Span test=dx;
    assert(test.insert(r)==(k!=2));
  }
  for(V r:js){
    addScaled(r,w,3);addScaled(r,v,1);
    assert(!xs.count(r));
  }
  cout<<"Two laws require six cells. Direct witness verified."<<endl;
}

void several(Basis &q,const E &j){
  Action action(q);
  Basis central=q;
  for(const auto &s:types)if(s.size()<=7){
    E x=powerLog(s);
    action.learn(x);
    for(int t:{0,1})impose(central,delta(x,t));
  }
  action.finish();
  assert(action.rep.size()==22&&logOrder(central)==44);
  twoLaws(action,q,j);
  array<int,12> sizes{};
  map<string,vector<Cell>> by;
  map<Cell,V> values;
  map<Cell,string> key;
  for(const auto &s:types)if(s.size()<=11){
    E x=powerLog(s);
    V u=vec(q,x);
    for(int t:{0,1}){
      E d=delta(x,t);
      assert(in(central,d)&&action.diff(u,t)==vec(q,d));
    }
    ++sizes.at(s.size());
    string v=normal(central,x);
    for(int sign:{1,-1}){
      Cell cell{s,sign};
      by[v].push_back(cell);
      key[cell]=v;
      values[cell]=u;
      for(char &c:v)c='0'+(5-(c-'0'))%5;
      for(int &c:u)c=(5-c)%5;
    }
  }
  assert((sizes==array<int,12>{0,0,0,0,0,0,32,80,193,468,1150,2880}));

  // Subtract the fixed signed values. Each displacement belongs to
  // the span of the iterated differences of that particular fifth.
  V target=vec(q,j);
  map<string,Span> cache;
  auto passes=[&](const vector<Cell> &cells){
    V r=target;
    Span span;
    for(const auto &c:cells){
      const V &w=values.at(c);
      addScaled(r,w,4);
      if(!cache.count(c.first))cache[c.first]=action.differences(w);
      for(const auto &row:cache.at(c.first).basis)span.insert(row);
    }
    return !span.insert(r);
  };
  auto sub=[](string v,const string &u){
    for(size_t i=0;i<v.size();i++)v[i]='0'+(v[i]+5-u[i])%5;
    return v;
  };
  string goal=normal(central,j);
  array<int,6> pairs{};
  array<int,5> triples{},survivors{};
  array<int,2> atEight{},passEight{};
  int hits=0;
  auto orbitJ=action.conjugates(target);
  assert(orbitJ.size()==25);
  map<Cell,set<V>> orbits;
  auto orbitOf=[&](const Cell &c)->const set<V>&{
    if(!orbits.count(c))orbits[c]=action.conjugates(values.at(c));
    return orbits.at(c);
  };
  vector<Cell> small;
  for(const auto &[x,kx]:key)if(x.first.size()<=10)small.push_back(x);
  for(const auto &[x,kx]:key){
    string v=sub(goal,kx);
    if(by.count(v))for(const auto &y:by.at(v)){
      int sum=x.first.size()+y.first.size();
      if(x>y||sum>17)continue;
      ++pairs.at(sum-12);
      if(!passes({x,y}))continue;
      assert(sum==17&&min(x.first.size(),y.first.size())==7);
      E check=j;
      for(const auto &c:{x,y})
        plusTimes(check,ad(spell(witness.at(c)),powerLog(c.first)),5-c.second);
      assert(in(q,check));
      cout<<"Pair "<<x.first<<" "<<x.second<<" "<<y.first<<" "<<y.second<<endl;
      hits++;
    }
    // Sort triples in the same lexicographic order, allowing repeats.
    if(x.first.size()>10)continue;
    for(const auto &y:small){
      int firstTwo=x.first.size()+y.first.size();
      if(firstTwo>16||x>y)continue;
      string w=sub(v,key.at(y));
      if(!by.count(w))continue;
      for(const auto &z:by.at(w)){
        int sum=firstTwo+z.first.size();
        if(y>z)continue;
        if(sum>22){
          if(max({x.first.size(),y.first.size(),z.first.size()})>8)continue;
          ++atEight.at(sum-23);
        }else ++triples.at(sum-18);
        if(!passes({x,y,z}))continue;
        if(sum>22)++passEight.at(sum-23);
        else ++survivors.at(sum-18);
        // Conjugate the equation so the first cell is fixed.
        const auto &oy=orbitOf(y),&oz=orbitOf(z);
        for(V r:orbitJ){
          addScaled(r,values.at(x),4);
          for(const auto &s:oy){
            V t=r;
            addScaled(t,s,4);
            assert(!oz.count(t));
          }
        }
      }
    }
  }
  assert((pairs==array<int,6>{1,0,2,90,325,1002})&&hits==8);
  assert((triples==array<int,5>{21,48,119,1490,6589}));
  assert((survivors==array<int,5>{0,0,0,8,16}));
  assert((atEight==array<int,2>{200,259}&&passEight==array<int,2>{32,0}));
  cout<<"No triples with roots through eight."<<endl;
  cout<<"Eight pairs at 17, no triples through 22."<<endl;
}
int main(){
  setup();
  nc=int(coords.size());
  Basis q;shortLaws(q);
  assert(nc==2533&&logOrder(q)==56);
  E j=logarithm(spell("aabABABaBBabAbABababABBABaBabAABabbabAbbAB"));
  visit("",0,0);
  counter(q);
  several(q,j);
  exact(q,j);
}
