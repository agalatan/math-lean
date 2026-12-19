// Audit18.cpp
#define main wrappedSphereMain
#include "Sphere.cpp"
#undef main
int main(){
 setup();mt19937 rnd(3243);
 for(int r=0;r<5000;r++){
  P p{};for(int j=1;j<=18;j++)p[j]=rnd()%5;
  int i=rnd()%4;
  E pred=step(pack(p),i);
  for(int j=0;j<((i&1)?4:1);j++)ins(p,i<2?1:2);
  E real=pack(p);
  assert(real.lo==pred.lo&&equal(real.d,real.d+16,pred.d));
 }
 cerr<<"5000 arbitrary normal forms, class seven agree\n";
 int cnt=0;
 for(;cnt<100000;){
  int n=24+rnd()%19;vector<int>w;
  for(int j=0;j<n;j++){
    int c=rnd()%4;
    if(j&&w[j-1]==(c^1)){--j;continue;}
    if(j>1&&w[j-1]==w[j-2]&&w[j-1]==c){--j;continue;}
    w.push_back(c);
  }
  if(w[0]==(w[n-1]^1))continue;
  if(w[0]==w[n-1]&&(w[1]==w[0]||w[n-2]==w[0]))continue;
  bool doubled=false;
  for(int j=0;j<n;j++)if(w[j]==w[(j+1)%n])doubled=true;
  vector<int>best;
  for(int i=0;i<n;i++)for(int s:{1,-1}){
    if(doubled&&w[i]!=w[(i-s+n)%n])continue;
    int a=w[i],b=w[(i+s+n)%n];assert((a>>1)!=(b>>1));
    int table[4];table[a]=0;table[a^1]=1;table[b]=2;table[b^1]=3;
    vector<int>z;for(int j=0;j<n;j++)z.push_back(table[w[(i+s*j+n)%n]]);
    if(!best.size()||z<best)best=z;
  }
  assert(best[0]==0&&best[1]==2);
  if(doubled)assert(best[n-1]==0&&best[n-2]>=2);
  else assert(best[n-1]>=2);
  U first=0;for(int i=0;i<21;i++)first=4*first+best[i];
  assert(minimal(first));
  bool actual=false;
  for(int k=1;5*k<42;k++){
   int m=5*k/2+1;bool per=true;
   for(int j=21-m;j<21-k;j++)if(best[j]!=best[j+k])per=false;
   actual|=per;
  }
  assert(cut(first,21)==actual);
  cnt++;
 }
 cerr<<cnt<<" random reduced words, all normalized starts accepted by minimal, cuts exact\n";
}
