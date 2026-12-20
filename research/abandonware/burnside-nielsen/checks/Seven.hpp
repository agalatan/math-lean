//  Burnside-Nielsen/Seven.hpp
// Requires Key.cpp in the same folder.
#define main key_main
#include "Key.cpp"
#undef main
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <cmath>
#include <cstring>


#ifdef NDEBUG
#error Run with assertions enabled
#endif
namespace Seven {
using ::W;
int pow5[15]={1};
W inv(const W& v){W w{};for(int i=18;i;i--)for(int k=v[i];k&&k<5;k++)append(w,i);return w;}
W bracket(const W& u,const W& v){return mul(mul(inv(u),inv(v)),mul(u,v));}
void setup(){
 table();overlaps();W w{};fifth(w);assert(tests==2312);
 for(int i=1;i<=14;i++)pow5[i]=5*pow5[i-1];
 for(auto& row:tail)for(auto& t:row)t.erase(remove_if(t.begin(),t.end(),[](int j){return j>18;}),t.end());
}
struct Matrix{
 int a[19][19]{};
 Matrix operator*(const Matrix& m) const{
  Matrix t{};
  for(int i=4;i<=18;i++)for(int j=4;j<=18;j++){
   int u=0;
   for(int k=4;k<=18;k++)u+=a[i][k]*m.a[k][j];
   t.a[i][j]=u%5;
  }
  return t;
 }
};
Matrix action(int idx){
 W x=gen(1),y=gen(2);
 if(idx==2)y=mul(y,x);
 if(idx==3)x=mul(x,gen(2,4));
 Matrix t{};
 W v[19];v[1]=x;v[2]=y;
 for(int k=3;k<=18;k++){
  bool found=false;
  for(int j=2;j<k;j++)for(int i=1;i<=2&&i<j;i++)
   if(tail[j][i]==vector<int>{k})v[k]=bracket(v[j],v[i]),found=true;
  assert(found);
 }
 for(int i=4;i<=18;i++){
  W u=v[i];
  if(idx<2)u=mul(mul(gen(idx+1,4),u),gen(idx+1));
  if(idx==4)u=inv(u);
  for(int j=1;j<=18;j++){
   assert(wt[j]>=wt[i]||!u[j]);t.a[i][j]=u[j];
  }
 }
 return t;
}
struct E{
 int a,b,c,d,e;
 E step(int i)const{
  if(i==2)return E{a,(a+b)%5,c,(c+d)%5,e};
  if(i==3)return E{(a+5-b)%5,b,(c+5-d)%5,d,e};
  return E{a,b,c,d,1-e};
 }
 int id()const{return a+5*b+25*c+125*d+625*e;}
};
Matrix X,Y;
vector<Matrix> group;
void init(){
 setup();
 X=action(0);Y=action(1);
 Matrix g[5]={{},{},action(2),action(3),action(4)};
 Matrix I{};for(int j=4;j<=18;j++)I.a[j][j]=1;
 bool used[1250]={};
 vector<E> q{{1,0,0,1,0}};used[q[0].id()]=true;
 group.push_back(I);
 for(unsigned j=0;j<q.size();j++)for(int t=2;t<=4;t++){
  auto e=q[j].step(t);
  if(!used[e.id()]){used[e.id()]=true;q.push_back(e);group.push_back(g[t]*group[j]);}
 }
 assert(group.size()==240);
}
W dec(int u,int a,int b){
 W w{};
 for(int i=a;i<=b;i++,u/=5)w[i]=u%5;
 return w;
}
int enc(const W& v,int a,int b){int x=0;for(int j=b;j>=a;j--)x=5*x+v[j];return x;}
W act(const Matrix& t,const W& v,int a){
 W w{};
 for(int i=a;i<=18;i++)for(int j=a;j<=18;j++)w[i]=(w[i]+t.a[i][j]*v[j])%5;
 return w;
}
int value(const W& z,int j,int i){int a=0;for(int k:tail[j][i])a+=z[k];return a%5;}
int type(const W& z){return value(z,6,5)||value(z,7,5)?6:value(z,5,4)?5:4;}
constexpr int M=625;
uint16_t sum[M][M];
struct Fast{
 int maps[3][M][3]{};
 Fast(const Matrix& t,const W& z,int a){
  for(int l=0;l<3;l++)for(int i=0;i<M;i++){
   W v=dec(i,a+4*l,min(14,a+4*l+3));
   if(!l)for(int j=15;j<=18;j++)v[j]=z[j];
   auto w=act(t,v,a);
   for(int k=0;k<3;k++)maps[l][i][k]=enc(w,a+4*k,min(14,a+4*k+3));
  }
 }
 int operator()(int i)const{
  auto x=maps[0][i%M],y=maps[1][i/M%M],z=maps[2][i/(M*M)];
  auto f=[&](int j){return sum[sum[x[j]][y[j]]][z[j]];};
  return f(0)+M*(f(1)+M*f(2));
 }
};
vector<W> reps[7];
void orbits(int r){
 int a=r==4?4:6,N=pow5[15-a];
 for(int i=0;i<M;i++)for(int j=0;j<M;j++){
  int s=0;for(int p=1;p<M;p*=5)s+=((i/p+j/p)%5)*p;
  sum[i][j]=s;
 }
 bool done[625]={};
 long long count=0;
 for(int u=0;u<625;u++){
  W z=dec(u,15,18);
  if(done[u]||((r==6)!=(type(z)==6)))continue;
  vector<Fast> ops;
  ops.emplace_back(X,z,a);ops.emplace_back(Y,z,a);
  int orbit=0;
  for(unsigned j=0;j<group.size();j++){
   int v=enc(act(group[j],z,15),15,18);
   if(!done[v])orbit++,done[v]=true;
   if(v==u&&j&&(u||j<=3))ops.emplace_back(group[j],z,a);
  }
  assert(!u||orbit*(ops.size()-1)==240);
  vector<bool> seen(N);
  vector<int> q;
  for(int i=0;i<N;i++)if(!seen[i]){
   auto w=dec(i,a,14);for(int j=15;j<=18;j++)w[j]=z[j];
   if(type(w)!=r)continue;
   reps[r].push_back(w);
   q.clear();q.push_back(i);seen[i]=true;
   for(unsigned j=0;j<q.size();j++)for(auto& op:ops){
    int h=op(q[j]);assert(h>=0&&h<N);
    if(!seen[h])seen[h]=true,q.push_back(h);
   }
   count+=long(orbit)*q.size();
  }
  fprintf(stderr,"r=%d, top=%d, orbit=%d, operators=%zu, representatives=%zu\n",r,u,orbit,ops.size(),reps[r].size());fflush(stderr);
 }
 assert(count==(r==4?pow5[12]:r==5?4*pow5[10]:24*pow5[11]));
}
void image(const W& z,int size,int rank){
  vector<W> vs{z};
  for(unsigned j=0;j<vs.size();j++)for(auto& t:{X,Y}){
   auto v=act(t,vs[j],4);if(find(vs.begin(),vs.end(),v)==vs.end())vs.push_back(v);
  }
  W rows[19]={};int c=0;
  for(auto v:vs)for(int j=4;j<=18;j++)if(v[j]){
   int h=v[j];
   if(rows[j][j])for(int k=j;k<=18;k++)v[k]=(v[k]+(5-h)*rows[j][k])%5;
   else{
    int iv=1;while(h*iv%5!=1)iv++;
    for(int k=j;k<=18;k++)rows[j][k]=v[k]*iv%5;
    c++;break;
   }
  }
  assert(int(vs.size())==size && c==rank);
}
}
