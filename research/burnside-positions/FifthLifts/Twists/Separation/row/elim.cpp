// codex-2f29. Optional generator of dual certificates over F5.
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cassert>
using namespace std;
using P=pair<unsigned short,unsigned short>;
const int N=19531,R=25;
vector<P> rows[N];
int b[N+R],sol[N][R],inv[5]={0,1,3,2,4};
int main(){
 int t=-1,size,rk=0;
 while(scanf("%d",&size)==1){
   fill(b,b+N+R,0);
   if(!size){fprintf(stderr,"ideal rank %d\n",rk);t=0;continue;}
   int m=N;
   for(int i=0,u;i<size;i++){int e=scanf("%d",&u); assert(e==1);b[u/5]=u%5;m=min(m,u/5);}
   if(t>=0)b[N+t++]=1;
   while(m<N){
      int a=b[m]%5;
      if(a){
         if(rows[m].empty()){
            for(int j=m+1;j<N+R;j++)if(b[j]%5)rows[m].emplace_back(j,b[j]*inv[a]%5);
            rk++;
            break;
         }
         for(auto [j,c]:rows[m])b[j]+=(5-a)*c;
      }
      m++;
   }
   if(m==N && t>=0)fprintf(stderr,"dependent %d\n",t-1);
 }
 fprintf(stderr,"new rank %d\n",rk);
 for(int i=N-1;i>=0;i--){
   for(auto [j,c]:rows[i]){
     if(j>=N)sol[i][j-N]+=c;
     else for(int t=0;t<R;t++)sol[i][t]+=(5-c)*sol[j][t];
   }
   for(int t=0;t<R;t++)sol[i][t]%=5;
 }
 for(int t=0;t<R;t++){
   int n=0;for(int i=0;i<N;i++){putchar(48+sol[i][t]);if(sol[i][t])n++;}
   putchar(10);
   fprintf(stderr,"t=%d %d entries\n",t,n);
 }
}
