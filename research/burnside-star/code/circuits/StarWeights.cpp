// research/burnside-star/code/circuits/StarWeights.cpp
// codex-2127 · research only, task #189
// Exact certificate of the three slope identities. Adapted from
// agalatan/math-lean @ 69ef47b, research/burnside-star/code/StarMoments.cpp.
// Run g++ -O3 -std=c++17 StarWeights.cpp -o weights && ./weights
// Optional arguments are words in aAbB. --dual prints the three linear forms.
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
constexpr int n=11, N=2<<n;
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

vector<Row> words(){
 E L=ad(A,B),R=ad(inv(A),B),V[5];
 for(int i=0;i<5;i++)V[i]=pw(R,-i)*pw(B,-i)*L*pw(B,i-1)*pw(R,i+1);
 // b_i, c_i, d_i in slots 1,2,3.

 Group h;
 for(int i=0;i<5;i++)for(int j=1;j<=3;j++){
   E v=ad(pw(V[0],i),V[j]);v.a[0]=(i*(2-j)+5)%5;h.add(v);
 }
 h.close();
 assert(h.b.size()==49);
 assert(!h.bad);
 Mat parts;
 for(auto &e:h.b)if(e.wt()>=5)parts.push_back(logrow(e));
 cerr<<"U="<<h.b.size()<<" intersection="<<parts.size()<<"\n";
 return parts;
}

// Keep the original equations to check the solution against each of them.
int D;
Mat eqs;
Row place(Row const&r,int block,int value=0){
 Row y(3*D+1);
 copy(r.begin(),r.begin()+D,y.begin()+D*block);
 y.back()=value;
 return y;
}
void vanish(Row const&r){for(int i=0;i<3;i++)eqs.push_back(place(r,i));}
int scalar(Row const& r,Row const& v,int off=0){
 int t=0;for(int j=0;j<D;j++)t+=r[j]*v[off+j];return t%5;
}
Row solve(bool quiet=false){
 int m=3*D,rank=0;
 Mat b(m);
 for(Row r:eqs){
  for(int j=0;j<m;j++)if(r[j]){
   int t=r[j];auto& u=b[j];
   if(u.empty()){
    if(t!=1)for(int k=j;k<=m;k++)r[k]=r[k]*rec[t]%5;
    u=move(r);rank++;break;
   }
   for(int k=j;k<=m;k++)r[k]=(r[k]+(5-t)*u[k])%5;
  }
 }
 Row v(m);
 for(int j=m-1;j>=0;j--)if(!b[j].empty()){
  int t=0;for(int k=j+1;k<m;k++)t+=v[k]*b[j][k];
  v[j]=(5+b[j].back()-t%5)%5;
 }
 for(auto&r:eqs){
  int t=0;for(int j=0;j<m;j++)t+=v[j]*r[j];
  assert(t%5==r.back());
 }
 if(!quiet)cout<<"Verified "<<eqs.size()<<" equations in "<<m<<" coordinates, rank "<<rank<<"."<<endl;
 return v;
}
E lg(E x){
 // Input x means (1+x) in filtration >=5.
 E y=dotp(x,x);
 for(int i=2;i<N;i++)x.a[i]=(x.a[i]+2*y.a[i])%5;
 return x;
}
Row flat(const E&x){
 Row r;for(int k:coords)r.push_back(x.a[k]);r.push_back(0);return r;
}
E diff(E x,const E& y){for(int i=2;i<N;i++) x.a[i]=(x.a[i]+5-y.a[i])%5;return x;}
E difad(const E&g,const E&x){
 E a=diff(dotp(g,x),dotp(x,g)),d=dotp(a,inv(g));
 for(int i=2;i<N;i++)a.a[i]=(a.a[i]+d.a[i])%5;
 return a;
}
E fifthLog(const E&x){
 auto u=dotp(x,x);
 return lg(dotp(dotp(u,u),x));
}
// Check directly that A, B and gen give ordered coordinates through degree 7.
// Every carry and swap must collect into strictly higher filtration.
void checkCoordinates(){
 vector<E> b={A,B},bi;
 for(auto &g:gen)b.push_back(g.e);
 int top=1<<8;
 vector<int> pivot(top,-1);
 for(int j=0;j<int(b.size());j++){
  int i=b[j].f();
  assert(i<top && b[j].a[i]==1 && pivot[i]<0);
  assert(!j || b[j-1].f()<i);
  pivot[i]=j;
  bi.push_back(inv(b[j]));
 }
 auto collect=[&](E u,int w){
   while(u.f()<top){
    int i=u.f(),j=pivot[i];assert(j>=0 && len[i]>w);
    u=pw(bi[j],u.a[i])*u;
    assert(u.f()>i);
   }
 };
 for(int i=0;i<int(b.size());i++){
  collect(pw(b[i],5),b[i].wt());
  for(int j=0;j<i;j++)if(b[i].wt()+b[j].wt()<=7)
   collect(comm(b[i],b[j]),b[i].wt());
 }
 cout<<"Verified "<<b.size()<<" ordered root coordinates through degree 7."<<endl;
}
vector<E> lower;
E V[5];
int points[7]={};
Mat samples[7];
Mat conjugates;
void sample(const E&x,int slope){
 points[slope]++;
 auto z=fifthLog(x);Row r=flat(z);samples[slope].push_back(r);
 conjugates.push_back(flat(difad(A,z)));
 conjugates.push_back(flat(difad(B,z)));
 if(slope>=5)vanish(r);
 else for(int j=1;j<=2;j++){
  Row y=place(r,j);int c=j==1?slope:slope*slope%5;
  for(int i=0;i<D;i++)y[i]=(5-c)*r[i]%5;
  eqs.push_back(move(y));
 }
 for(int j=0;j<4;j++)vanish(flat(difad(V[j],z)));
}
void grid(const E &x,int start,int d,int cost,int slope){
 sample(x,slope);
 for(int i=start;i<int(gen.size());i++){
  int w=int(gen[i].s.size())-d;
  if(cost+w>n-5*d)break;
  E y=x;
  for(int k=1;k<=4&&cost+k*w<=n-5*d;k++){
   y=y*gen[i].e;
   grid(y,i+1,d,cost+k*w,slope);
  }
 }
}
// Iterated conjugation differences of orders 0 to 6 span the orbit.
void orbit(E const&x,int k){
 vanish(flat(x));if(k==0)return;
 orbit(difad(A,x),k-1);orbit(difad(B,x),k-1);
}
int main(int argc,char**argv){
 setup();checkCoordinates();D=coords.size();assert(D==407&&gen[0].s=="ab");
 E L=ad(A,B),R=ad(inv(A),B);
 for(int i=0;i<5;i++)V[i]=pw(R,-i)*pw(B,-i)*L*pw(B,i-1)*pw(R,i+1);
 auto parts=words();assert(parts.size()==46);
 for(auto &r:parts)for(int j=0;j<3;j++)eqs.push_back(place(r,j,j==2?r.back():0));
 vanish(flat(fifthLog(V[0])));
 for(int i=0;i<6;i++){
  E u=i==5?B:A*pw(B,i);
  orbit(fifthLog(u),6);
  for(int a=0;a<5;a++){
   E x=u*pw(gen[0].e,a);
   lower.push_back(fifthLog(x));
   grid(x,1,1,0,i);
  }
 }
 grid(gen[0].e,1,2,0,6);
 // Degrees 5 and 6 alone determine each commutator up to degree 11.
 for(int i=0;i<30;i++)for(int j=0;j<i;j++)
  vanish(flat(diff(dotp(lower[i],lower[j]),dotp(lower[j],lower[i]))));
 cout<<"Grid sizes";for(int k:points)cout<<" "<<k;cout<<endl;
 Row dual=solve();
 assert(conjugates.size()==4566);
 for(int j=0;j<3;j++){
  for(auto &r:conjugates)assert(scalar(r,dual,D*j)==0);
  cout<<"Verified 4566 conjugation differences on form "<<j<<"."<<endl;
 }
 // On the logarithm span of fifth powers these auxiliary forms equal
 // the slope scalars, which are linear in the degree-five part there.
 for(int slope=1;slope<5;slope++){
  eqs.clear();
  for(auto &r:parts)eqs.push_back(place(r,0));
  for(int j=0;j<7;j++)for(auto&r:samples[j])eqs.push_back(place(r,0,j==slope));
  solve(true);
 }
 cout<<"Verified four scalar characters on nonzero finite slopes."<<endl;
 // A few nonzero checks, one on every finite slope.
 for(int i=0;i<5;i++){
  bool seen=false;
  for(auto &g:gen)seen|=scalar(flat(fifthLog(A*pw(B,i)*g.e)),dual)!=0;
  assert(seen);
 }
 for(int i=1;i<argc;i++){
  string w=argv[i];
  if(w=="--dual"){
   for(int j=0;j<3;j++){
    cout<<"form "<<j;
    for(int k=0;k<D;k++)if(dual[j*D+k])cout<<" "<<coords[k]<<":"<<int(dual[j*D+k]);
    cout<<endl;
   }
   continue;
  }
  E x;
  for(char c:w){
   assert(string("abAB").find(c)!=string::npos);
   E u=c=='a'||c=='A'?A:B;
   x=x*((c=='a'||c=='b')?u:inv(u));
  }
  Row r=flat(fifthLog(x));
  int s=x.a[2],t=x.a[3]*rec[s]%5,z=scalar(r,dual);
  assert((s||z==0)&&scalar(r,dual,D)==t*z%5&&scalar(r,dual,2*D)==t*t*z%5);
  cout<<w<<" slope "<<(s?to_string(t):"excluded")<<" weight "<<z<<endl;
 }
}
