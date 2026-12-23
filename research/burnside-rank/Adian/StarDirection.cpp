// Adapted from score/Cyclic.cpp and code/StarMoments.cpp (codex-2127).
// codex-2f29, task #209. Character check at cyclic cost six.
// The enumeration, Magnus differences and normal-closure solver below
// are adapted from codex-8e3d, ../rank/Phases.cpp. Assertions required.
constexpr int n=12;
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
Mat h[3]; Row w[6];
void targets(){
 E L=ad(A,B),C=ad(inv(A),B);
 for(int i=0;i<4;i++)v[i]=pw(C,-i)*pw(B,-i)*L*pw(B,i-1)*pw(C,i+1);
 for(int k=0;k<3;k++){
   Group g;
   for(int i=0;i<4;i++)if(i!=k+1)g.add(v[i]);
   g.close();
   for(const auto& e:g.b)if(e.wt()>=5)h[k].push_back(logrow(e));
   for(int s=0;s<2;s++){
      E a=pw(v[k+1],s?-1:1);
      E y=inv(a)*v[0]*a*inv(v[0]);
      while(y.wt()<5){
        int i=g.pivot[y.f()];assert(i>=0);
        y=y*pw(g.bi[i],y.a[y.f()]);
      }
      w[2*k+s]=logrow(y);
   }
   cout<<"K "<<k+1<<" low "<<g.b.size()-h[k].size()<<" high "<<h[k].size()<<endl;
 }
}
int decode(Basis& b,bool print=false){
 int m=0;
 for(int k=0;k<3;k++){
   int d=b.depth();b.add(h[k]);
   if(print)cout<<" K"<<k+1<<"+"<<b.depth()-d;
   for(int s=0;s<2;s++)if(b.independent(w[2*k+s]))m|=(1<<(2*k+s));
   b.pop(d);
 }
 return m;
}
int main(int argc,char**argv){
 assert(argc==2); int k=stoi(argv[1]);assert(k>=0&&k<=6);
 setup();nc=int(coords.size())+1; listWords();targets();
 Basis b;if(k){law(b,A);law(b,B);}
 for(int i=2;i<=k;i++){
   for(auto s:types[i])law(b,spell(s));
   int m=decode(b,true);cout<<" short "<<i<<" rank "<<b.depth()<<" test "<<m<<endl;
 }
 Mat rows[7];int d=b.depth();
 for(int i=6;i>=0;i--){
    E g=i==6?comm(A,B):i==5?B:A*pw(B,i);
    int l=i==6?2:1, k=0;
    while(k<int(gen.size())&&int(gen[k].s.size())<l+2)k++;
    int count=0;
    auto recgen=[&](auto &&self,const E &t,int start,int cost)->void{
       law(b,t);count++;
       for(int a=start;a<int(gen.size());a++){
          int z=int(gen[a].s.size())-l;if(cost+z>n-5*l)break;
          E u=t;
          for(int r=1;r<=4&&cost+r*z<=n-5*l;r++){u=u*gen[a].e; self(self,u,a+1,cost+r*z);}
       }
    };
    recgen(recgen,g,k,0);
    for(int j=d;j<b.depth();j++)rows[i].push_back(b.b[b.piv[j]]);
    cout<<"line "<<i<<" rank "<<b.depth()<<" samples "<<count<<" test "<<decode(b)<<endl;
    if(i!=6)b.pop(d);else d=b.depth();
 }
 int tests[64];
 for(int z=0;z<64;z++){
   for(int i=0;i<6;i++)if(z&(1<<i))b.add(rows[i]);
   int t=decode(b);
   assert((t&3)==0||(t&3)==3);assert((t&60)==0||(t&60)==60);tests[z]=t;
   b.pop(d);
 }

 for(int q:{1,4}){
   cout<<"cut "<<k<<(q==1?" p":" qr")<<" maximal";
   for(int z=0;z<64;z++)if(tests[z]&q){
     bool good=true;
     for(int i=1;i<64;i*=2)if(!(z&i)&&(tests[z|i]&q))good=false;
     if(good)cout<<" "<<z;
   }
   cout<<endl;
 }
}
