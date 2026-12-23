// research/burnside-star/cancellation/RowFifteen.cpp
// codex-c94b, #747. Check the first degree beyond the S150 truncation.
constexpr int n=15;
#include <Magnus.hpp>

// Linear conjugation difference. Treat l as a positive-degree polynomial.
// For g=1+Z the coefficients solve delta*g=Z*l-l*Z, as in ExceptionalModel.hpp.
E difference(const E &l,int bit){
  E d;
  for(int j=2;j<N;j++){
    int half=1<<(len[j]-1);
    int v=(int(bool(j&half))==bit)?l.a[(j&(half-1))+half]:0;
    if((j&1)==bit)v-=l.a[j>>1]+d.a[j>>1];
    d.a[j]=(v+10)%5;
  }
  return d;
}
void closeRow(Basis &b,const E &l){
  Row v;
  v.reserve(nc);
  for(int j:coords)v.push_back(l.a[j]);
  if(!b.independent(std::move(v),true))return;
  if(l.wt()<n)for(int t:{0,1})closeRow(b,difference(l,t));
}

// Enumerate even noncanonical freely reduced words, independently of shortLaws.
int words=0;
void enumerateRoots(Basis &b,const E &u,int k=0,char last=0){
  if(k){
    ++words;
    E z=pw(u,5);
    assert(z.wt()>=5);
    E square=dotp(z,z),cube=dotp(square,z);
    for(int j=2;j<N;j++)z.a[j]=(z.a[j]+2*square.a[j]+2*cube.a[j])%5;
    closeRow(b,z);
  }
  if(k==5)return;
  for(char c:string("abAB"))if((last^32)!=c)
    enumerateRoots(b,u*(c=='a'?A:c=='b'?B:c=='A'?inv(A):inv(B)),k+1,c);
}
int main(){
  setup();
  nc=int(coords.size());
  assert(nc==4717);
  Basis b;
  enumerateRoots(b,E{});
  assert(words==484 && b.depth()==4669);
  cout<<words<<" words, "<<nc<<" columns, rank "<<b.depth()
      <<", log order "<<8+nc-b.depth()<<endl;
}
