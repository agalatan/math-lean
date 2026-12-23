// codex-8e3d, #693. See ../../notes/EXCEPTIONALNORMS.md.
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
E norm(int i,int k){
  E q,h=comm(A,B);
  for(int t=0;t<5;t++){
    int e=(2-i-t*k+25)%5-2;
    q=q*A*pw(h,e);
  }
  return q;
}
struct Target{
  E word;
  int offset;
  string digits;
};
map<string,Target> targets(){
  // Rows at fixed stride k. Columns j in increasing order with i omitted.
  const string data[4][4]={
    {"4113","1201","1324","4422"},
    {"3403","3212","2411","2034"},
    {"3244","3121","2002","2243"},
    {"1342","4404","4331","1033"}
  };
  map<string,Target> out;
  for(int k=1;k<=4;k++){
    int i=(3*(k-1))%5,col=0;
    for(int j=0;j<5;j++)if(j!=i){
      string name=to_string(i)+to_string(k)+to_string(j);
      out[name]={comm(norm(i,k),norm(j,k)),(j-i+5)%5,data[k-1][col++]};
    }
  }
  out["short"]={spell("AABAbaBAbaBabABabaBabABabABAAbAABAbaaBAbaBabaBAbaBaabaBabAABabABAbaBAb"),
                4,"2411"};
  return out;
}

int main(){
  setup();
  nc=int(coords.size());
  assert(nc==2533);
  Basis q;
  shortLaws(q);
  assert(logOrder(q)==56);
  Basis d9=modDegree(q,9), d12=modDegree(q,12);
  Basis d13=modDegree(q,13), d14=modDegree(q,14);
  Basis central=d13, roots=d9, zeros=q;
  assert(logOrder(d9)==23);
  E extra=logarithm(pw(spell("AABBab"),5));
  assert(!modDegree(q,8).independent(project(extra)) && d9.independent(project(extra)));
  roots.add(project(extra));
  Sample sample{roots,central};
  for(int t=0;t<6;t++){
    E g=t==5?B:A*pw(B,t);
    sample.sample(g,1,0,6);
    // Difference four ignores all but the degree-eight initial form mod D13.
    E l=extra;
    for(int j=0;j<4;j++){
      E v=ad(g,l);
      for(int i=2;i<N;i++)l.a[i]=(v.a[i]+5-l.a[i])%5;
    }
    assert(!d13.independent(project(l)));
  }
  assert(gen[0].s=="ab");
  sample.sample(gen[0].e,2,1,1);
  assert(logOrder(roots)==22 && logOrder(central)==44 && sample.visits==807);
  Mat zero;
  grid(gen[0].e,1,2,0,zero);
  zeros.add(zero);
  assert(zero.size()==72 && logOrder(zeros)==50);
  cout<<"samples through degree 11 "<<sample.visits<<", zero-vector grid "<<zero.size()
      <<", central quotient log order "<<logOrder(central)<<endl;

  map<string,Target> tests=targets();
  assert(tests.size()==17);
  // Degree-eight errors for each projective direction.
  assert(logOrder(modDegree(q,8))==18);
  E c=comm(A,B);
  for(int j=0;j<=5;j++){
    E g=j==5?B:A*pw(B,j);
    assert(!q.independent(fifth(g)));
    Basis coin=central,brackets=q;
    for(const auto &h:gen)if(h.e.wt()==8){
      E z=pw(g*h.e,5);
      assert(!d12.independent(logrow(z)));
      coin.add(logrow(z));
      brackets.add(logrow(comm(z,c)));
    }
    assert(coin.depth()==central.depth()+1 && brackets.depth()==q.depth()+1);
    for(const auto &[name,t]:tests){
      assert(coin.independent(logrow(t.word))==(j!=0));
      assert(brackets.independent(logrow(comm(t.word,g)))==(j!=0));
    }
  }
  E g=A*bracket("abb")*inv(bracket("abbb")), h=g*bracket("ababbabb");
  Basis pair=q;
  impose(pair,logarithm(pw(g,5)));
  assert(pair.depth()==q.depth()+10);
  impose(pair,logarithm(pw(h,5)));
  assert(pair.depth()==q.depth()+11);
  for(const auto &[name,t]:tests)assert(!pair.independent(logrow(t.word)));
  cout<<"Only the a direction passes both class-seven tests. Common pair verified."<<endl;
  Basis control=q;
  for(string s:{"bbaBBAbAAbaBaaBAbabaBABAbAbaBaBAbaabaBAABA",
                "bbaBABAbAAbaBaBAbabaBAABAbAbaBBAbaabaBaaBA"}){
    Basis b=q;
    E l=logarithm(spell(s));
    impose(b,l);impose(control,l);
    assert(b.depth()==q.depth()+4);
    for(const auto &[name,t]:tests)assert(b.independent(logrow(t.word)));
  }
  int joint=0;
  E x=bracket("aabbab"),y=bracket("aabaabb"),z=bracket("aabbabb"),u=bracket("aababb");
  for(const auto &[name,t]:tests){
    E l=logarithm(t.word);
    assert(!d12.independent(project(l)) && central.independent(project(l)));
    assert(zeros.independent(project(l)));
    joint+=control.independent(project(l));
    Basis diff=q;
    for(int bit:{0,1}){
      Row r=project(delta(l,bit));
      assert(!d14.independent(r));
      diff.add(r);
    }
    assert(diff.depth()==q.depth()+2);
    Basis orbit=q;
    impose(orbit,l);
    assert(orbit.depth()==q.depth()+3);
    for(const auto &[other,v]:tests)
      assert(orbit.independent(logrow(v.word))==(v.offset!=t.offset));

    auto e=[&digits=t.digits](int i){return int(digits.at(i)-'0');};
    E r=A*pw(x,e(0))*pw(y,e(1))*pw(z,e(2));
    E s=spell("Bab")*pw(u,e(3));
    E defect=pw(r,5)*pw(s,5)*inv(t.word);
    assert(defect.wt()>=5 && !q.independent(logrow(defect)));
    cout<<name<<" "<<t.digits<<" verified"<<endl;
  }
  assert(joint==17);
  cout<<"survive both controls imposed jointly "<<joint<<endl;
  cout<<"All 17 partial-model tests passed."<<endl;
}
