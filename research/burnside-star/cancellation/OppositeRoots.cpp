// research/burnside-star/cancellation/OppositeRoots.cpp
// codex-c94b, #747. S150 coordinates, signed lengths before powering.
#include "../../burnside-5/code/shear/ExceptionalModel.hpp"

E conjBy(const E &x, const E &y) { return inv(y)*x*y; }
E law(const E &x, const E &p) { return comm(x,conjBy(x,conjBy(x,p))); }
E opposite(const E &x, const E &y) { return law(x,y*x*pw(y,-2)*inv(x)*y); }

vector<string> roots;
void six(const string &s=""){
  if(s.size()==6){
    if((s.front()^32)==s.back())return;
    for(const string &t:{s,inverseWord(s)})
      for(int i=0;i<6;i++)if((t+t).substr(i,6)<s)return;
    roots.push_back(s);
    return;
  }
  for(char c:string("abAB"))
    if(s.empty()||(s.back()^32)!=c)six(s+c);
}

// Quotient vector space after all roots of length at most five.
Row reduceQ(const Basis &q,Row v){
  Row out;
  for(int j=0;j<nc;j++){
    if(q.b[j].empty()){out.push_back(v[j]);continue;}
    if(v[j]){
      int t=5-v[j];
      for(int i=j;i<nc;i++)v[i]=(v[i]+t*q.b[j][i])%5;
    }
  }
  assert(out.size()==48);
  return out;
}
int side(const string &s){
  int i=0,j=0;
  for(char c:s){
    i+=(c=='a')-(c=='A');
    j+=(c=='b')-(c=='B');
  }
  if(i*j==0){assert(i==0 && j==0);return 0;}
  return i*j>0?1:-1;
}

int main(){
  setup();
  nc=int(coords.size());
  assert(nc==2533);
  Basis q;
  shortLaws(q);
  assert(logOrder(q)==56);
  six();
  assert(roots.size()==66);
  const string C="AABaab",D="ABBabb",Z="AABABaB";
  map<string,Mat> spaces;
  Basis both=q;
  int same=0,opposed=0;
  for(const auto &s:roots){
    Basis t=q;
    E l=logarithm(pw(spell(s),5));
    impose(t,l);
    if(t.depth()==q.depth())continue;
    for(int j=q.depth();j<t.depth();j++)
      spaces[s].push_back(reduceQ(q,t.b[t.piv[j]]));
    if(s==C||s==D){assert(side(s)==0 && spaces[s].size()==1);continue;}
    int sig=side(s);
    assert(sig!=0 && spaces[s].size()==10);
    if(sig==1)++same;
    else ++opposed;
    impose(both,l);
  }
  assert(same==10 && opposed==10 && spaces.size()==22);
  assert(logOrder(both)==36);
  cout<<"Root types "<<roots.size()<<", effective "<<spaces.size()<<endl;

  E d=pw(spell(C),5),e=pw(spell(D),5),z=pw(spell(Z),5);
  assert(both.independent(logrow(d)) && !both.independent(logrow(d*e)));
  for(const E &v:{d,z})for(const E &g:{A,B})
    assert(!both.independent(logrow(comm(v,g))));
  Basis sixLaws=both;
  impose(sixLaws,logarithm(d));
  assert(logOrder(sixLaws)==35);
  Basis seven=sixLaws;
  impose(seven,logarithm(z));
  assert(logOrder(seven)==34);
  assert(!both.independent(logrow(pw(d,5))));
  assert(!both.independent(logrow(pw(z,5))));
  cout<<"Log orders "<<logOrder(q)<<" "<<logOrder(both)<<" "
      <<logOrder(sixLaws)<<" "<<logOrder(seven)<<endl;

  // Independent reflection only. The inverted mark is not assumed to descend.
  Basis refl=sixLaws;
  E x=opposite(A,B),y=opposite(inv(A),inv(B));
  impose(refl,logarithm(x));
  assert(logOrder(refl)==25);
  assert(refl.independent(logrow(y)));
  assert(!refl.independent(logrow(y*pw(z,-2))));
  cout<<"Independent reflection has charge 2"<<endl;

  Mat tests;
  vector<int> charges;
  E b=conjBy(A,B),u=bracket("aabbab"),v=bracket("abbbbb"),w=bracket("aabbabb");
  for(int p=1;p<=4;p++)for(int r=1;r<=4;r++){
    E g=pw(b,p),f=pw(A,r);
    array<E,3> templates={g*f*g*f*pw(g,-2),pw(g,-2)*f*g*f*g,
                          g*f*pw(g,-2)*inv(f)*g};
    int t=p*r%5;
    array<int,3> lambda={(2*t+2*t*t)%5,(3*t+t*t)%5,(3*t+4*t*t)%5};
    array<int,3> mu={p*p*t%5,4*p*p*t%5,3*p*p*t%5};
    for(int i=0;i<3;i++){
      E h=law(A,templates[i]);
      assert(q.independent(logrow(h)));
      assert(!both.independent(logrow(h*pw(d,-lambda[i]))));
      Row row=reduceQ(q,logrow(h));
      tests.push_back(row);
      charges.push_back(lambda[i]);
      auto power=[](int j){return (j+2)%5-2;};
      E root=A*pw(u,power(4*lambda[i]+2*mu[i]))*pw(v,power(3*lambda[i]))
              *pw(w,power(4*lambda[i]+mu[i]));
      assert(!q.independent(logrow(pw(root,5)*inv(h))));
    }
  }
  assert(count(charges.begin(),charges.end(),0)==12);
  cout<<"48 direct single-fifth checks passed"<<endl;

  // From here on only the 48 nonpivot coordinates of Q are used.
  nc=48;
  Basis all,plus,minus;
  for(const auto &[s,m]:spaces){
    all.add(m);
    if(side(s)>=0)plus.add(m);
    if(side(s)<=0)minus.add(m);
  }
  assert(all.depth()==21 && plus.depth()==16 && minus.depth()==16);
  for(const auto &h:tests)
    assert(!all.independent(h) && plus.independent(h) && minus.independent(h));

  int pairs=0, triples=0;
  for(const auto &[s,m]:spaces)if(side(s)==1)
    for(const auto &[t,l]:spaces)if(side(t)==-1){
      Basis pair;
      pair.add(m);
      pair.add(l);
      ++pairs;
      for(int i=0;i<48;i++)assert(pair.independent(tests[i])==(charges[i]!=0));
      for(const auto &[r,basis]:spaces)if(r!=s && r!=t){
        Basis triple=pair;
        triple.add(basis);
        if(r==C)++triples;
        for(int i=0;i<48;i++)
          assert(triple.independent(tests[i])==(r!=C && charges[i]!=0));
      }
    }
  assert(pairs==100 && triples==100);
  cout<<"Pairs "<<pairs<<", three-type supports for nonzero charge "<<triples<<endl;
  Basis omitted;
  auto visit=[&](auto &go,map<string,Mat>::const_iterator it,int left)->int{
    if(!left){
      bool hit=!omitted.independent(tests[2]);
      for(int i=0;i<48;i++)if(charges[i])assert(omitted.independent(tests[i])!=hit);
      return hit;
    }
    int depth=omitted.depth(),total=0;
    for(auto j=it;j!=spaces.end();++j)if(j->first!=C){
      omitted.add(j->second);
      total+=go(go,next(j),left-1);
      omitted.pop(depth);
    }
    return total;
  };
  assert(visit(visit,spaces.cbegin(),4)==0);
  assert(visit(visit,spaces.cbegin(),5)==32);
  cout<<"Without "<<C<<", no four-type hits and 32 five-type hits"<<endl;
}
