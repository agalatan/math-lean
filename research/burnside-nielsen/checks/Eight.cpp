//  Burnside-Nielsen/Eight.cpp
#define SEVEN_NO_MAIN
#include "Seven.cpp"
namespace Eight {
using ::W;
W inv(const W& v){W w{};for(int i=22;i;i--)for(int k=v[i];k&&k<5;k++)append(w,i);return w;}
W bracket(const W& u,const W& v){return mul(mul(inv(u),inv(v)),mul(u,v));}
void setup(){
 table();
 for(auto& row:tail)for(auto& t:row)t.erase(remove_if(t.begin(),t.end(),[](int j){return j>22;}),t.end());
}
struct A{
 W v[23];
 W act(const W& z)const{
  W w{};
  for(int i=5;i<=22;i++)if(i!=6)for(int j=5;j<=22;j++)w[i]=(w[i]+v[i][j]*z[j])%5;
  return w;
 }
};
A action(int mode,string word=""){
 W x=gen(1),y=gen(2);
 for(char c:word){
  if(c=='a')y=mul(y,x);
  else x=mul(x,inv(y));
 }
 A t{};
 W* v=t.v;v[1]=x;v[2]=y;
 for(int k=3;k<=22;k++){
  bool found=false;
  for(int j=2;j<k;j++)for(int i=1;i<=2&&i<j;i++)
   if(tail[j][i]==vector<int>{k})v[k]=bracket(v[j],v[i]),found=true;
  assert(found);
 }
 for(int i=1;i<=22;i++){
  if(mode==1||mode==2)v[i]=mul(mul(gen(mode,4),v[i]),gen(mode));
  if(mode==3)v[i]=inv(v[i]);
  if(mode>=0&&i>=5&&i!=6)assert(!v[i][1]&&!v[i][2]&&!v[i][3]&&!v[i][4]&&!v[i][6]);
 }
 return t;
}
W dec(int u,int a,int b){W v{};for(int j=a;j<=b;j++,u/=5)v[j]=u%5;return v;}
int enc(const W& v,int a,int b){int x=0;for(int j=b;j>=a;j--)x=5*x+v[j];return x;}
bool minimal(const W& z){
 vector<W> basis{z};
 int dim=1;
 for(int d=7;d>=1;d--){
  W row[23]={};
  for(auto& v:basis)for(int s=1;s<=2;s++){
   W w{};
   for(int i=1;i<=22;i++)if(wt[i]==d){
    if(i==1&&s==2)w[i]=4*v[3]%5;
    for(int t:tail[i][s])w[i]=(w[i]+v[t])%5;
   }
   for(int j=1;j<=22;j++)if(int f=w[j]){
    if(row[j][j])for(int k=j;k<=22;k++)w[k]=(w[k]+(5-f)*row[j][k])%5;
    else{
     int u=1;while(f*u%5!=1)u++;
     for(int k=j;k<=22;k++)row[j][k]=u*w[k]%5;
     break;
    }
   }
  }
  basis.clear();
  for(int i=1;i<=22;i++)if(row[i][i])basis.push_back(row[i]);
  dim+=basis.size();
  if(z==gen(19)){
   int masks[]={0,6,8,48,192,512,6144,32768};
   int mask=0;for(auto& v:basis)for(int i=1;i<=22;i++)if(v[i])mask|=1<<i;
   assert(mask==masks[d]);
  }
 }
 assert(dim>=12);
 return dim==12;
}
void rankCheck(){
 A a=action(-1,"a"),b=action(-1,"b");
 vector<W> q;
 for(int i=1;i<5;i++)q.push_back(gen(19,i));
 for(unsigned j=0;j<q.size();j++)for(auto *m:{&a,&b}){
  W t=m->act(q[j]);
  for(int i=1;i<19;i++)t[i]=0;
  if(find(q.begin(),q.end(),t)==q.end())q.push_back(t);
 }
 assert(q.size()==24);
 for(int i=1;i<625;i++){
  auto z=dec(i,19,22);
  assert(minimal(z)==(find(q.begin(),q.end(),z)!=q.end()));
 }
}
constexpr int B[]={5,7,8,9,10,11,12,13,15,19};
constexpr int N=9765625,K=3125;
struct Fast{
 int maps[2][K][2]{};
 Fast(const A& t){
  for(int l=0;l<2;l++)for(int i=0;i<K;i++){
   W v{};for(int k=0,p=1;k<5;k++,p*=5)v[B[5*l+k]]=i/p%5;
   W w=t.act(v);
   for(int h=5;h<=22;h++)if(w[h])assert(find(begin(B),end(B),h)!=end(B));
   for(int h=0;h<2;h++)for(int k=0,p=1;k<5;k++,p*=5)maps[l][i][h]+=p*w[B[5*h+k]];
  }
 }
 int operator()(int i)const{
  auto x=maps[0][i%K],y=maps[1][i/K];int a=0;
  for(int h=0;h<2;h++)for(int p=1;p<K;p*=5)a+=p*(h?K:1)*((x[h]/p+y[h]/p)%5);
  return a;
 }
};
vector<W> reps;
void orbits(){
 vector<Fast> ops;
 ops.emplace_back(action(1));ops.emplace_back(action(2));ops.emplace_back(action(3));
 ops.emplace_back(action(0,"b"));ops.emplace_back(action(0,"baaabbba"));
 vector<bool> seen(N);
 vector<int> q;
 int count=0;
 for(int i=N/5;i<N;i++)if(!seen[i]){
  W w{};for(int k=0,p=1;k<10;k++,p*=5)w[B[k]]=i/p%5;
  reps.push_back(w);
  q.clear();q.push_back(i);seen[i]=true;
  for(unsigned j=0;j<q.size();j++)for(auto& op:ops){
   int h=op(q[j]);assert(h>=N/5&&h<N);
   if(!seen[h])seen[h]=true,q.push_back(h);
  }
  count+=q.size();
 }
 assert(count==4*N/5);
 fprintf(stderr,"%d characters, %zu representatives\n",count,reps.size());
}
}
int main(){
 using namespace Eight;
 setup();rankCheck();orbits();assert(reps.size()==470);
 Compressed::directions();
 auto& run=Compressed::big;
 vector<W> t,invT;
 for(int i=0;i<3125;i++){
  W v=dec(i,1,4);v[6]=i/625;
  t.push_back(v);invT.push_back(inv(v));
 }
 for(int i=0;i<3125;i++)for(int s=0;s<2;s++){
  W v=t[i];append(v,s+1);
  int j=run.perm[s][i]=enc(v,1,4)+625*v[6];
  W u=mul(v,invT[j]);
  for(int h:{1,2,3,4,6})assert(!u[h]);
  for(int k=0;k<10;k++)run.ph[s][i][4+k]=u[B[k]];
 }
 for(auto& z:reps){
  W w{};
  for(int k=0;k<10;k++)w[4+k]=z[B[k]];
  run.generate(w);
  assert(run.linear(2,149,100));
 }
 puts("Class eight minimal quotients pass K <= 1.49 L");
}
