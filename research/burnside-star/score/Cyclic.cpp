// codex-2f29, task #209. Character check at cyclic cost six.
// The enumeration, Magnus differences and normal-closure solver below
// are adapted from codex-8e3d, ../rank/Phases.cpp. Assertions required.
constexpr int n=14;
#include <Magnus.hpp>
#include <set>
using Words=set<string>;
char flip(char c){return c>='a'?char(c-'a'+'A'):char(c-'A'+'a');}
bool first(char c){return c=='a'||c=='A';}
Words types[8];
void listWords(const string &s=""){
  int k=int(s.size());
  // Alternating nontrivial syllables of signed cost 1 or 2.
  if(k && first(s.front())!=first(s.back())){
    string z;
    for(auto it=s.rbegin();it!=s.rend();++it)z+=flip(*it);
    string best=s;
    bool proper=false;
    for(const string &u:{s,z})for(int j=0;j<k;j++){
      if(j && u==s && (u+u).substr(j,k)==s)proper=true;
      if(first(u[j])&&!first(u[(j+k-1)%k]))best=min(best,(u+u).substr(j,k));
    }
    if(!proper)types[k].insert(best);
  }
  for(char c:string("abAB"))if(!k||first(s.back())!=first(c))
    for(int j=1;k+j<=7 && j<=2;j++)listWords(s+string(j,c));
}
E spell(const string &s){
  E z;
  for(char c:s){
    assert(c=='a'||c=='b'||c=='A'||c=='B');
    z=z*(c=='a'?A:c=='b'?B:c=='A'?inv(A):inv(B));
  }
  return z;
}
// Work with full logarithms and project only for linear independence tests.
E logarithm(E g){
  assert(g.wt()>=5 && !g.a[0]);
  E p=dotp(g,g);
  for(int i=2;i<N;i++)g.a[i]=(g.a[i]+2*p.a[i])%5;
  return g;
}
E difference(const E &x,int a){
  // y(1+Z) = Zx-xZ, for Z=X or Y.
  E y;
  for(int k=2;k<N;k++){
    int bit=1<<(len[k]-1);
    int val=(int(bool(k&bit))==a)?x.a[(k&(bit-1))+bit]:0;
    if((k&1)==a)val-=x.a[k>>1]+y.a[k>>1];
    y.a[k]=(val+10)%5;
  }
  return y;
}
Row project(const E &x){
  Row r;
  r.reserve(coords.size()+1);
  for(int i:coords)r.push_back(x.a[i]);
  r.push_back(0);
  return r;
}
void impose(Basis &b,const E &l){
  if(!b.independent(project(l),true))return;
  if(l.wt()<n){
    impose(b,difference(l,0));
    impose(b,difference(l,1));
  }
}
void law(Basis &b,const E &g){impose(b,logarithm(pw(g,5)));}

E v[4];
Mat graph(int axis){
  Group g;
  for(int j=1;j<=3;j++)for(int i=0;i<5;i++){
    E h=ad(pw(v[0],i),v[j]);
    h.a[0]=(j==3?(5-i)%5:j==axis?i:0);
    g.add(h);
  }
  g.close();assert(!g.bad);
  Mat rows;
  for(auto &e:g.b)if(e.wt()>=5)rows.push_back(logrow(e));
  cout<<"axis "<<axis<<", group size exponent "<<g.b.size()<<", high rows "<<rows.size()<<endl;
  return rows;
}
bool works(Basis& b,const Mat& m){
  int d=b.depth();b.add(m);
  Row tag(nc);tag.back()=1;
  bool ok=b.independent(tag);
  b.pop(d);
  return ok;
}
int main(){
  setup();nc=int(coords.size())+1;assert(nc==2534);
  listWords();
  E L=ad(A,B),C=ad(inv(A),B);
  for(int i=0;i<4;i++)v[i]=pw(C,-i)*pw(B,-i)*L*pw(B,i-1)*pw(C,i+1);
  Mat firstProfile=graph(1),secondProfile=graph(2);
  Basis b;
  law(b,A);law(b,B);
  for(int k=2;k<=6;k++){
    for(auto &q:types[k])law(b,spell(q));
    cout<<k<<" "<<types[k].size()<<" "<<2541-b.depth()<<" "
        <<works(b,firstProfile)<<" "<<works(b,secondProfile)<<endl;
  }
  assert(2541-b.depth()==35&&works(b,firstProfile)&&!works(b,secondProfile));
  int before=b.depth();
  int kills=0;
  for(auto &q:types[7]){
    const E root=spell(q);
    law(b,root);
    bool kill=!works(b,firstProfile);
    assert(b.depth()==before+int(kill));
    if(kill){cout<<" "<<q;kills++;}
    b.pop(before);
  }
  cout<<"\n"<<kills<<" of "<<types[7].size()<<endl;
}
