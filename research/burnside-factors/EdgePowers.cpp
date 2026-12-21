// codex-8e3d, #373. Truncated fifth powers on four lines.
constexpr int n=11;
#include "../burnside-star/code/Magnus.hpp"
E word(string s){
 E z;
 for(char c:s){
  E a=(c=='a'||c=='A')?A:B;
  z=z*((c=='a'||c=='b')?a:inv(a));
 }
 return z;
}

Mat marks, fixedArea[6][5], full[7];
int tested=0;
void labels(Basis &b,int mask){
 if(!mask){
  tested++;
  for(const Row &r:marks)assert(b.independent(r));
  return;
 }
 int i=__builtin_ctz(mask),dep=b.depth();
 for(int h=0;h<5;h++){
  b.add(fixedArea[i][h]);
  labels(b,mask^(1<<i));
  b.pop(dep);
 }
}

void discriminants(){
 // Three nonzero scales, not necessarily distinct labels.
 int triples=0;
 for(int u=1;u<=4;u++)for(int v=1;v<=4;v++){
  int w=(10-u-v)%5;
  if(!w)continue;
  for(int i=0;i<125;i++){
   int a=i%5,b=i/5%5,c=i/25;
   int m=(u*a+v*b+w*c)%5;
   if(!m)continue;
   int p=(u*a*a+v*b*b+w*c*c)%5,q=(u*a*a*a+v*b*b*b+w*c*c*c)%5;
   assert((4*q*m-3*p*p)%5!=0);
   triples++;
  }
 }
 assert(triples==1200);
 for(int i=0;i<125;i++){
  int a=i%5,b=i/5%5,c=i/25,zeros=0,squares=0;
  for(int t=0;t<6;t++){
   int r=t==5?c:(a+b*t+c*t*t)%5;
   zeros+=r==0;
   squares+=r==1||r==4;
  }
  assert(squares<5||zeros>0);
 }
 cout<<triples<<" triples and 125 homogeneous quadratics checked.\n";
}
// #379. Through degree ten, the five b-translates suffice for ker exp_a.
// Find the quotient on which all five conjugations have the same action.
// Then allow arbitrary higher differences at the first-moment test.
void firstMoment(E x){
 assert(nc==221);
 vector<E> current={x};
 vector<E> generators;
 for(int i=0;i<5;i++)generators.push_back(ad(pw(A,i),B));
 Mat errors,columns={logrow(x)};
 for(int d=1;d<=4;d++){
  vector<E> next;
  for(const E &z:current)for(const E &g:generators){
   E y=comm(z,g);
   next.push_back(y);
   auto v=logrow(y);
   if(next.size()==1)columns.push_back(v);
   for(int k=0;k<nc;k++)v[k]=(v[k]+4*columns[d][k])%5;
   errors.push_back(v);
  }
  current=std::move(next);
 }
 assert(errors.size()==780);
 int cases=0;
 for(int s=0;s<64;s++)if(__builtin_popcount(s)==4){
  Basis b;
  b.add(full[6]);
  for(int j=0;j<6;j++)if(s>>j&1)b.add(full[j]);
  assert(b.depth()==184);
  b.add(errors);
  bool vertical=s&32;
  assert(b.depth()==(vertical?187:190));
  for(int j=0;j<=4;j++){
   bool independent=b.independent(columns[j],true);
   assert(independent==(j<(vertical?2:3)));
  }
  cases++;
 }
 assert(cases==15);
 cout<<"15 four-direction models have ranks 2 (vertical) or 3 (no vertical).\n";
 // These rows carry no root tag. Use them on every label test below.
 full[6].insert(full[6].end(),errors.begin(),errors.end());
 for(int d=2;d<=4;d++)full[6].push_back(columns[d]);
 marks.push_back(columns[1]);
}

int main(){
 setup();
 const string J="aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
 E x=word(J);
 assert(x.wt()==6);
 // EdgeWords.py checks all three spellings by free reduction.
 E p=word("aabABaabABBAbbAbabaBAA"),m=word("ABaBBabbaBAA");
 E r=word("aaBaBABBAbaaBAbABAbaBaabABBABaBabAABabbabAbAA");
 for(E q:{p,m,r}){
  E y=comm(x,q);
  assert(y.wt()>=7);
  marks.push_back(logrow(y));
 }
 assert(gen[0].s=="ab"&&coords.size()==407);
 for(int i=0;i<6;i++)grid(i==5?B:A*pw(B,i),0,1,0,full[i]);
 grid(gen[0].e,1,2,0,full[6]);
 for(int d:{6,7,8,11}){
  nc=count_if(coords.begin(),coords.end(),[&](int i){return len[i]<=d;});
  int count=0;
  for(int s=0;s<64;s++)if(__builtin_popcount(s)==4){
   Basis b;
   b.add(full[6]);
   for(int i=0;i<6;i++)if(s>>i&1)b.add(full[i]);
   assert(b.depth()==(d==6?8:d==7?20:d==8?43:364));
   int start=(s&32)?7:6;
   assert(b.independent(logrow(x))==(d>=start));
   if(d==start+1){
    assert(b.independent(logrow(comm(x,A)),true));
    assert(b.independent(logrow(comm(x,B)),true));
   }
   if(d==11){b.add(marks);assert(b.depth()==367);}
   count++;
  }
  assert(count==15);
  cout<<"Degree "<<d<<": 15 supports checked.\n";
 }
 // A cost of one leaves five units of interpolation budget for the
 // higher coordinates. Only keep degrees through ten (221 columns).
 nc=count_if(coords.begin(),coords.end(),[](int i){return len[i]<=10;});
 assert(nc==221);
 firstMoment(x);
 for(int i=0;i<6;i++)for(int k=0;k<5;k++){
  E q=(i==5?B:A*pw(B,i))*pw(gen[0].e,k);
  grid(q,1,1,1,fixedArea[i][k]);
  assert(fixedArea[i][k].size()==32);
 }
 auto tagged=[](Row v,int u){
  v.resize(nc);
  v.back()=u;
  return v;
 };
 nc++;
 for(int l=1;l<=3;l++)for(int j=0;j<=5-l;j++){
  Basis b;
  for(auto &z:full[6])b.add(tagged(z,0));
  for(auto &z:marks)b.add(tagged(z,0));
  for(int i=0;i<6;i++)for(int k=0;k<5;k++){
   int u=(i==5?int(j==5-l):1);
   if(i!=5)for(int a=0;a<j;a++)u=u*i%5;
   for(int a=0;a<l;a++)u=u*(k+3*i)%5;
   for(auto &z:fixedArea[i][k])b.add(tagged(z,u));
  }
  Row tag(nc);tag.back()=1;
  assert(b.independent(tag));
 }
 cout<<"12 moment equations checked.\n";
 nc--;
 for(int i=0;i<6;i++)for(int s=0;s<32;s++)
  if(!(s>>i&1)&&__builtin_popcount(s)==3){
   Basis b;
   b.add(full[6]);
   for(int a=0;a<6;a++)if(a!=i&&!(s>>a&1))b.add(full[a]);
   labels(b,s);
  }
 assert(tested==3750);
 Basis b;
 b.add(full[6]);b.add(full[5]);
 labels(b,31);
 assert(tested==6875);
 cout<<tested<<" restricted spans exclude the three targets and the first moment.\n";
 discriminants();
}
