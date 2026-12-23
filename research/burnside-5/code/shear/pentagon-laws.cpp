// codex-8e3d, #752. J2 in the finite partial model Q of S150, outside Lean.
#include "ExceptionalModel.hpp"

// X_{s t} = delta_t(X_s), delta_t(v) = t v t^{-1} - v on log K.
E diff(E x,const string &s){
  for(char c:s){
    assert(c=='a'||c=='b');
    x=delta(x,c=='b');
  }
  return x;
}
void plusTimes(E &z,const E &v,int m){
  for(int j=2;j<N;j++)z.a[j]=(z.a[j]+m*v.a[j])%5;
}
E powerLog(const string &s){return logarithm(pw(spell(s),5));}
bool in(Basis &b,const E &l){return !b.independent(project(l));}

void twoLaws(Basis &q,const E &j){
  E x=powerLog("AAbbaBB"),y=powerLog("ABaBAbaB");
  Basis d10=modDegree(q,10),d11=modDegree(q,11);
  Basis d12=modDegree(q,12),d13=modDegree(q,13),d14=modDegree(q,14);
  assert(in(d10,x)&&!in(d11,x)&&in(d12,y)&&!in(d13,y));
  E l;
  plusTimes(l,diff(x,"bb"),4);
  plusTimes(l,diff(x,"bba"),2);
  for(string s:{"baab","bbaa","bbab"})plusTimes(l,diff(x,s),1);
  assert(in(d12,l)&&!in(d13,l));
  assert(in(d13,delta(l,0))&&!in(d14,delta(l,0)));
  assert(in(d14,delta(l,1)));
  plusTimes(l,y,2);
  plusTimes(l,j,4);
  assert(in(q,l));
  cout<<"Two laws 7 and 8. Exact equality. First contribution has a-difference in degree 13."<<endl;
}

// Cyclic reduction in C5*C5 never increases signed letter length.
// Keep alternating syllables with exponents +-1,+-2, up to rotation,
// inversion and removal of proper powers.
set<string> types;
void visit(const string &w,int x,int y){
  if(!w.empty()&&x%5==0&&y%5&&(w+w).find(w,1)==w.size()){
    string least=w;
    for(const string &u:{w,inverseWord(w)})
      for(size_t i=0;i<u.size();i++)least=min(least,(u+u).substr(i,u.size()));
    types.insert(least);
  }
  for(int i:{1,-1,2,-2})for(int k:{1,-1,2,-2})if(w.size()+abs(i)+abs(k)<=12)
    visit(w+string(abs(i),i>0?'a':'A')+string(abs(k),k>0?'b':'B'),x+i,y+k);
}
// ad(g,l) computes g(1+l)g^{-1}-1, also valid for an additive log.
E diffDirection(E l,const E &g){
  for(int j=0;j<4;j++){
    E v=ad(g,l);
    plusTimes(v,l,4);
    l=v;
  }
  return l;
}
void threshold(Basis &q,const E &j){
  Basis d8=modDegree(q,8),d9=modDegree(q,9);
  Basis d12=modDegree(q,12),d13=modDegree(q,13),d14=modDegree(q,14);
  assert(in(d12,j)&&!in(d13,j));
  assert(!in(d14,delta(j,0))&&in(d14,delta(j,1)));

  // S150 grids for K D9, [K,Q] D13 and (ker pi)^5.
  E extra=powerLog("AABBab");
  assert(in(d8,extra)&&!in(d9,extra));
  Basis roots=d9,central=d13,zeros=q;
  roots.add(project(extra));
  Sample sample{roots,central};
  for(int t=0;t<6;t++){
    E g=t==5?B:A*pw(B,t);
    sample.sample(g,1,0,6);
    assert(in(d13,diffDirection(extra,g)));
  }
  assert(gen[0].s=="ab");
  sample.sample(gen[0].e,2,1,1);
  assert(logOrder(roots)==22&&logOrder(central)==44&&sample.visits==807);
  Mat zero;
  grid(gen[0].e,1,2,0,zero);
  zeros.add(zero);
  assert(zero.size()==72&&logOrder(zeros)==50);
  assert(!in(zeros,j)&&!in(central,j));

  // H = normal closure of J. Check the sharper lift error for direction b.
  Basis h=q,derived=q;
  impose(h,j);
  for(int t:{0,1})impose(derived,delta(j,t));
  assert(h.depth()==q.depth()+4&&derived.depth()==q.depth()+3);
  assert(!in(derived,j));
  int count=0;
  for(const auto &v:gen)if(v.s.size()==9){
    assert(in(derived,diff(logarithm(v.e),"bbbb")));
    count++;
  }
  assert(count==56);
  for(int i=0;i<5;i++)for(int k=0;k<5;k++){
    E u=B*pw(bracket("aab"),i)*pw(bracket("abb"),k);
    assert(in(derived,diffDirection(extra,u)));
  }
  cout<<"C8 lift errors in [H,Q] for all 25 normalized degree-three prefixes and "
      <<count<<" degree-nine generators."<<endl;

  visit("",0,0);
  array<int,13> counts{};
  for(const auto &s:types){
    E l=powerLog(s);
    assert(!in(h,l)||in(derived,l));
    counts.at(s.size())++;
  }
  assert((counts==array<int,13>{0,0,0,0,1,4,2,12,34,88,170,444,1127}));
  const string witness="AABAAbaaBaabb";
  assert(witness.size()==13);
  E w=powerLog(witness);
  assert(in(h,w)&&!in(derived,w));
  Basis test=q;
  impose(test,w);
  assert(in(test,j));
  cout<<"Excluded all "<<types.size()<<" b-line types through 12. Witness in Q "
      <<witness<<" at 13."<<endl;
}
// Distinct single laws, each with arbitrary conjugates, through length 7.
// Work modulo D13. The short laws are already in the basis.
map<string,int> small;
void collect(const string &w,int x,int y){
  if(w.size()>=6&&(w[0]^32)!=w.back()&&(w+w).find(w,1)==w.size()){
    string least=w;
    for(const string &u:{w,inverseWord(w)})
      for(size_t i=0;i<u.size();i++)least=min(least,(u+u).substr(i,u.size()));
    if(x%5||y%5)small[least]=x%5==0;
  }
  if(w.size()<7)for(char c:string("abAB"))if(w.empty()||(w.back()^32)!=c)
    collect(w+c,x+(c=='a')-(c=='A'),y+(c=='b')-(c=='B'));
}
void checkPairs(Basis &q,const E &j){
  collect("",0,0);
  Basis d13=modDegree(q,13);
  vector<Mat> laws[2];
  for(const auto &[s,bline]:small){
    int h=d13.depth();
    impose(d13,powerLog(s));
    Mat span;
    while(d13.depth()>h){
      span.push_back(d13.b[d13.piv.back()]);
      d13.pop(d13.depth()-1);
    }
    laws[bline].push_back(span);
  }
  assert(laws[1].size()==30&&laws[0].size()==174);
  for(const auto &v:laws[1]){
    int h=d13.depth();
    d13.add(v);
    for(const auto &w:laws[0]){
      int depth=d13.depth();
      d13.add(w);
      assert(!in(d13,j));
      d13.pop(depth);
    }
    d13.pop(h);
  }
  cout<<"Root types 6 or 7, b-line "<<laws[1].size()<<", other nonzero lines "
      <<laws[0].size()<<". No pair works modulo D13."<<endl;
}
int main(){
  setup();
  nc=int(coords.size());
  Basis q;
  shortLaws(q);
  assert(nc==2533&&logOrder(q)==56);
  E j=logarithm(spell("aabABABaBBabAbABababABBABaBabAABabbabAbbAB"));
  twoLaws(q,j);
  threshold(q,j);
  checkPairs(q,j);
}
