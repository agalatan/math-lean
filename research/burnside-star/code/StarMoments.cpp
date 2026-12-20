// research/burnside-star/code/StarMoments.cpp
// codex-2127, research only.
// c++ -O3 -std=c++17 StarMoments.cpp -o check && ./check
// Calculations over F_5, except the GL(4,11) check. See StarMoments.md.
#include <functional>
#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#include <utility>
using namespace std;
constexpr int n=12, N=2<<n;
int len[N];
// a[0] holds the extra additive character, a[1] is unused.
// Entries 2 to N-1 are the nonconstant part of a truncated Magnus unit.
struct E{
 unsigned char a[N]={};
 int f() const{int i=2;while(i<N&&!a[i])i++;return i;}
 int wt()const{return len[f()<N?f():0];}
};
E A,B;
E operator*(E const&x,E const&y){
 E r;
 r.a[0]=(x.a[0]+y.a[0])%5;
 int m=y.f();
 unsigned short d[N]={};
 for(int i=2;i<N;i++)d[i]=x.a[i]+y.a[i];
 for(int i=x.f();i<N&&len[i]+len[m<N?m:0]<=n;i++)if(x.a[i]){
  int end=N>>len[i];
  for(int j=m;j<end;j++) if(y.a[j])d[((i-1)<<len[j])+j]+=x.a[i]*y.a[j];
 }
 for(int j=2;j<N;j++)r.a[j]=d[j]%5;
 return r;
}
E inv(E const&x){
 E y;y.a[0]=(5-x.a[0])%5;
 int m=x.f();
 for(int i=m;i<N;i++){
 int v=x.a[i];
 for(int k=1;k<len[i];k++)v+=x.a[i>>k]*y.a[(i&((1<<k)-1))+(1<<k)];
 y.a[i]=(5-v%5)%5;
 }
 return y;
}
E pw(E x,int k){
 if(k<0)return pw(inv(x),-k);
 E y;
 for(;k;k>>=1){if(k&1)y=y*x;if(k>1)x=x*x;}
 return y;
}
E comm(E const&x,E const&y){return inv(y*x)*(x*y);}
E ad(E const&x,E const&y){return x*y*inv(x);}
int rec[5]={0,1,3,2,4};
// A triangular generating sequence, with the extra tag ordered last.
// An independent new pivot enlarges the sequence. A pure nonzero tag
// means a relation contradicting lambda. Closure enforces powers and swaps.
struct Group{
 vector<E> b,bi;vector<int> pivot;bool bad=0;
 Group(){pivot.assign(N,-1);}
 bool add(E x){
  while(1){
   int i=x.f();
   if(i==N){if(x.a[0])bad=1;return false;}
   if(pivot[i]<0){
    E q=pw(x,rec[x.a[i]]);
    pivot[i]=b.size();b.push_back(q);bi.push_back(inv(q));return true;
   }
   int j=pivot[i];
   while(x.a[i])x=x*bi[j];
  }
 }
 void close(){
  for(int i=0;i<int(b.size())&&!bad;i++){
   int w=b[i].wt();
   if(5*w<=n)add(pw(b[i],5));
   for(int j=0;j<i&&!bad;j++)if(w+b[j].wt()<=n)add(comm(b[i],b[j]));
  }
 }
};

// Monomial ids use the leading bit as a sentinel. X=0, Y=1.
using Row=vector<unsigned char>;
vector<int> coords;
using Mat=vector<Row>;
// Ordinary row operations in log coordinates. The last coordinate
// is a tag. A zero projected vector with nonzero tag sets bad.
struct Space {
 Mat basis;
 bool bad=false;
 int rank=0;
 Space(){basis.resize(coords.size());}
 void add(Row r){
  int nc=coords.size();
  for(int j=0;j<nc;j++)if(r[j]){
    auto &b=basis[j];int t=r[j];
    if(b.empty()){
      for(int k=j;k<=nc;k++)r[k]=r[k]*rec[t]%5;
      b=move(r);rank++;return;
    }
    t=5-t;
    for(int k=j;k<=nc;k++)r[k]=(r[k]+t*b[k])%5;
  }
  if(r[nc])bad=true;
 }
};

struct W{string s;E e;};
vector<W> gen;
// Ordinary concatenation of positive augmentation terms (constant coefficient 0).
E dotp(E const&x,E const&y){
 E r;
 int m=y.f();
 unsigned short d[N]={};
 for(int i=x.f();i<N&&len[i]+len[m<N?m:0]<=n;i++)if(x.a[i]){
  int end=N>>len[i];
  for(int j=m;j<end;j++) if(y.a[j])d[((i-1)<<len[j])+j]+=x.a[i]*y.a[j];
 }
 for(int j=2;j<N;j++)r.a[j]=d[j]%5;
 return r;
}
Row logrow(E const&x){
 Row v(coords.size()+1);
 int j=0;for(int k:coords)v[j++]=x.a[k];
 v.back()=x.a[0];
 E r=x;
 for(int i=2;i*x.wt()<=n;i++){
  r=dotp(r,x);j=0;int t=i%2?rec[i]:5-rec[i];
  for(int k:coords){v[j]=(v[j]+t*r.a[k])%5;j++;}
 }
 return v;
}
bool lyndon(const string &s){
 for(size_t i=1;i<s.size();i++)if(s>=s.substr(i))return false;
 return true;
}
E bracket(const string&s){
 if(s.size()==1)return s=="a"?A:B;
 for(size_t i=1;i<s.size();i++)if(lyndon(s.substr(i)))return comm(bracket(s.substr(0,i)),bracket(s.substr(i)));
 abort();
}
void setup(){
 len[0]=100;
 for(int i=1;i<N;i++)len[i]=31-__builtin_clz(i);
 A.a[2]=1;B.a[3]=1;
 for(int i=2;i<N;i++){
  string w;for(int j=len[i]-1;j>=0;j--)w+=((i>>j)&1)?'b':'a';
  bool ordinary=lyndon(w),fifth=false;
  string v=w.substr(0,w.size()/5);
  if(!v.empty()&&w==v+v+v+v+v)fifth=lyndon(v);
  if(!ordinary&&!fifth)continue;
  if(len[i]>=5)coords.push_back(i);
  if(len[i]>=2&&len[i]<=n-4){
   E g=ordinary?bracket(w):pw(bracket(v),5);
   assert(g.f()==i && g.a[i]==1);
   gen.push_back({w,g});
  }
 }
}
E delta;
vector<Row> words(){
 E L=ad(A,B),R=ad(inv(A),B),V[5];
 for(int i=0;i<5;i++)V[i]=pw(R,-i)*pw(B,-i)*L*pw(B,i-1)*pw(R,i+1);
 // b_i, c_i, d_i in slots 1,2,3.
 E u[5][4];
 Group h;
 for(int i=0;i<5;i++)for(int j=1;j<=3;j++){
   E v=ad(pw(V[0],i),V[j]);u[i][j]=v;v.a[0]=(i*(2-j)+5)%5;h.add(v);
 }
 delta=inv(u[4][1])*u[0][3]*inv(u[1][2])*u[3][2]
        *u[0][2]*inv(u[0][3])*u[0][1]*inv(u[4][2]);
 assert(delta.wt()>=6);
 h.close();
 assert(!h.bad);
 Mat parts;
 for(auto &e:h.b)if(e.wt()>=5)parts.push_back(logrow(e));
 cerr<<"U="<<h.b.size()<<" intersection="<<parts.size()<<"\n";
 return parts;
}

// F5 row echelon basis with rollback for repeated membership tests.
// Unlike Space, this ignores the tag. nc may be a prefix of coords.
int nc;
struct Basis {
 Mat b;
 vector<int> piv;
 Basis(): b(nc){}
 bool independent(Row r,bool insert=false){
   for(int j=0;j<nc;j++)if(r[j]){
     int t=r[j];auto &v=b[j];
     if(v.empty()){
       if(!insert)return true;
       for(int l=j;l<nc;l++)r[l]=r[l]*rec[t]%5;
       piv.push_back(j);v=move(r);return true;
     }
     t=5-t;
     for(int l=j;l<nc;l++)r[l]=(r[l]+v[l]*t)%5;
   }
   return false;
 }
 void add(const Row &r){independent(r,true);}
 void add(const Mat &m){for(const auto &r:m)add(r);}
 int depth()const{return int(piv.size());}
 void pop(int k){while(depth()>k){b[piv.back()].clear();piv.pop_back();}}
};
Row target;
Mat kernel;                 // span of tag-zero differences
Mat full[6],tails[6][5],zeroRoots;
Row prefix[6][5];
void plusEq(Row &v,const Row &w,int c){
 c=(c%5+5)%5;
 for(size_t j=0;j<v.size();j++)v[j]=(v[j]+c*w[j])%5;
}
Row fifth(const E &x){
 E s=dotp(x,x);
 return logrow(dotp(dotp(s,s),x));
}
// The initial prefix is fixed. Sample the other root exponents on the
// weighted downward-closed grid. The first call supplies the origin.
void grid(const E &x,int start,int d,int cost,Mat &samples){
 samples.push_back(fifth(x));
 for(int i=start;i<int(gen.size());i++){
  int w=int(gen[i].s.size())-d;
  if(cost+w>n-5*d)break;
  E y=x;
  for(int k=1;k<=4&&cost+k*w<=n-5*d;k++){
   y=y*gen[i].e;
   grid(y,i+1,d,cost+k*w,samples);
  }
 }
}
void prepare(){
 setup();
 assert(coords.size()==742 && gen.front().s=="ab");
 auto parts=words();
 assert(parts.size()==68);
 target=logrow(delta); // symbolic tag of delta is 1
 for(Row r:parts){
  int t=r.back();r.back()=0;plusEq(r,target,-t);
  kernel.push_back(move(r));
 }
 for(int i=0;i<6;i++)for(int a=0;a<5;a++){
   E x=(i==5?B:A*pw(B,i))*pw(gen[0].e,a);
   Mat raw;
   grid(x,1,1,0,raw);
   assert(raw.size()==157);
   prefix[i][a]=raw.front();
   full[i].push_back(raw.front());
   for(size_t k=1;k<raw.size();k++){
     plusEq(raw[k],raw[0],-1);
     tails[i][a].push_back(raw[k]);
     full[i].push_back(move(raw[k]));
   }
 }
 grid(gen[0].e,1,2,0,zeroRoots);
 assert(zeroRoots.size()==9);
}
int pow5(int a,int k){int s=1;while(k-->0)s=s*a%5;return s;}
void basic(){
 // Work modulo all within-prefix differences. The tags below depend
 // only on the prefix, so one reduction suffices for all 14 tests.
 Space common;
 for(const auto &r:kernel)common.add(r);
 common.add(target);
 for(const auto &r:zeroRoots)common.add(r);
 for(int i=0;i<6;i++)for(int a=0;a<5;a++)
   for(const auto &r:tails[i][a])common.add(r);
 for(int r=0;r<=3;r++)for(int j=0;j<=4-r;j++){
   Space s=common;
   for(int i=0;i<6;i++)for(int a=0;a<5;a++){
     Row p=prefix[i][a];
     p.back()=i==5?0:pow5(i,j)*pow5(a,r)%5;s.add(move(p));
   }
   assert(!s.bad);
 }
 cout<<"Verified 14 moment equations."<<endl;
 // Test all sets of four lines. To speed up the many tests, first
 // replace each full family by a triangular basis of its span.
 for(int i=0;i<6;i++){
   Space s;for(const auto &r:full[i])s.add(r);
   assert(s.rank==272);
   full[i].clear();for(auto &r:s.basis)if(!r.empty())full[i].push_back(move(r));
 }
 nc=coords.size();
 for(int x=0;x<6;x++)for(int y=x+1;y<6;y++){
   Basis b;b.add(zeroRoots);b.add(kernel);
   for(int i=0;i<6;i++)if(i!=x&&i!=y)b.add(full[i]);
   assert(b.independent(target));
 }
 cout<<"Verified all 15 masks of size four."<<endl;
}
// For each listed line every root has the same quadratic label and
// their scalars sum to zero. The other included lines are unrestricted.
int mono(Basis &b,const vector<int> &lines,size_t k=0){
 if(k==lines.size()){
   assert(b.independent(target));
   return 1;
 }
 int d=b.depth(),num=0;
 for(int a=0;a<5;a++){
   b.add(tails[lines[k]][a]);num+=mono(b,lines,k+1);b.pop(d);
 }
 return num;
}
void monochrome(){
 int num=0;
 for(int omit=0;omit<5;omit++)for(int free=0;free<5;free++)if(omit!=free){
   Basis b;b.add(zeroRoots);b.add(kernel);b.add(full[5]);b.add(full[free]);
   vector<int> lines;
   for(int i=0;i<5;i++)if(i!=omit&&i!=free)lines.push_back(i);
   num+=mono(b,lines);
 }
 assert(num==2500);
 cout<<"Verified "<<num<<" choices with four finite slopes."<<endl;
 Basis b;b.add(zeroRoots);b.add(kernel);b.add(full[5]);
 num=mono(b,{0,1,2,3,4});assert(num==3125);
 cout<<"Verified "<<num<<" choices with five finite slopes."<<endl;
}
// The exceptional mass on a triple of distinct labels has nonsquare
// discriminant. Enumerate the weights after normalizing moment one.
void triples(){
 int num=0;
 for(int m=0;m<3125;m++){
  int k=m,nz=0,x[4]={};
  for(int i=0;i<5;i++){
    int u=k%5;k/=5;nz+=(u!=0);
    for(int j=0;j<4;j++)x[j]=(x[j]+u*pow5(i,j))%5;
  }
  if(nz!=3||x[0]!=0||x[1]!=1)continue;
  int disc=(4*x[3]+2*x[2]*x[2])%5;
  assert(disc==2||disc==3);num++;
 }
 assert(num==20);
}
void pairs(){
 // Work only through degree 11. For each slope the normalized
 // quadratic labels add to c+e*t and their difference is +-h.
 nc=0;for(int k:coords)nc+=len[k]<=11;
 assert(nc==407);
 int checks=0;
 for(int c=0;c<5;c++)for(int e=0;e<5;e++)for(int h=1;h<=2;h++){
  Basis b;b.add(zeroRoots);b.add(kernel);
  Row diff(target.size());
  for(int i=0;i<5;i++){
    int p=(3*(c+e*i+h))%5,q=(3*(c+e*i+5-h))%5;
    assert((p+5-q)%5==h);
    b.add(tails[i][p]);b.add(tails[i][q]);
    plusEq(diff,prefix[i][p],rec[h]);plusEq(diff,prefix[i][q],-rec[h]);
  }
  int depth=b.depth();
  // lambda has been normalized to 1. mu != 0 is moment one.
  for(int mu=1;mu<=4;mu++){
    Row goal=target;plusEq(goal,diff,-mu);
    assert(b.independent(goal));checks++;
    for(int a=0;a<5;a++){
      b.add(tails[5][a]);
      for(int u=1;u<=4;u++){
        Row r=goal;plusEq(r,prefix[5][a],-u);
        assert(b.independent(r));checks++;
      }
      b.pop(depth);
    }
  }
 }
 assert(checks==4200);
 cout<<"Verified "<<checks<<" tests with five pairs."<<endl;
}
// Extra test for a fixed delta with six pairs and no zero-vector root.
void deltaPairs(){
 nc=0;for(int k:coords)nc+=len[k]<=10;
 assert(nc==221);
 int checks=0;
 for(int c=0;c<5;c++)for(int e=0;e<5;e++)for(int h=1;h<=2;h++){
   Basis b;Row diff(target.size());
   for(int i=0;i<5;i++){
     int p=(3*(c+e*i+h))%5,q=(3*(c+e*i+5-h))%5;
     b.add(tails[i][p]);b.add(tails[i][q]);
     plusEq(diff,prefix[i][p],rec[h]);plusEq(diff,prefix[i][q],-rec[h]);
   }
   int depth=b.depth();
   for(int a=0;a<5;a++)for(int t=a;t<5;t++){
     b.add(tails[5][a]);b.add(tails[5][t]);
     for(int mu=1;mu<=4;mu++)for(int u=1;u<=4;u++){
       Row r=target;plusEq(r,diff,-mu);
       plusEq(r,prefix[5][a],-u);plusEq(r,prefix[5][t],u);
       assert(b.independent(r));checks++;
     }
     b.pop(depth);
   }
 }
 assert(checks==12000);
 cout<<"Verified "<<checks<<" tests for delta with six pairs."<<endl;
}
// Triangular representation modulo 11 for the case without vertical
// roots or zero vectors. All matrices here have order dividing 55.
struct M{
 int a[4][4]={};
 M(){for(int i=0;i<4;i++)a[i][i]=1;}
 M operator*(const M &b)const{
   M c;
   for(int i=0;i<4;i++)for(int j=0;j<4;j++){
     int t=0;for(int k=0;k<4;k++)t+=a[i][k]*b.a[k][j];
     c.a[i][j]=t%11;
   }
   return c;
 }
 M exp(int k)const{
    M y,x=*this;
    for(k=(k%55+55)%55;k;k>>=1){if(k%2)y=y*x;x=x*x;}
    return y;
 }
};
void deltaMissingVertical(){
 M a,b;
 a.a[0][0]=4;a.a[1][1]=5;a.a[2][2]=9;
 for(int i=0;i<3;i++)b.a[i][i+1]=1;
 M L=a*b*a.exp(-1),C=a.exp(-1)*b*a,v[5];
 for(int i=0;i<5;i++)v[i]=C.exp(-i)*b.exp(-i)*L*b.exp(i-1)*C.exp(i+1);
 auto g=[&](int i,int j,int s=1){return v[0].exp(i)*v[j].exp(s)*v[0].exp(-i);};
 M m=g(4,1,-1)*g(0,3)*g(1,2,-1)*g(3,2)*g(0,2)*g(0,3,-1)*g(0,1)*g(4,2,-1);
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)assert(m.a[i][j]==(i==j)+8*(i==0&&j==3));
 cout<<"Verified the GL(4,11) obstruction."<<endl;
}
int main(){
 prepare();basic();triples();pairs();deltaPairs();deltaMissingVertical();
 nc=coords.size();monochrome();
 cout<<"All checks passed. The unrestricted Burnside question remains open."<<endl;
}
