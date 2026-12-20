// codex-2f29. Remaining placements after the support argument in Double.md.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <cstdio>
#include <cassert>
#include <algorithm>
long long patterns[6],trials[6],solutions[6];
int a(int x){return 5*(x/5)+(x+1)%5;}
int label[10],cnt[5],pos[10],cycle[5][5];
bool works(){
 for(int k=1;k<=4;k++){
   int seen=0;
   for(int i=0;i<10;i++)if(!(seen>>i&1)){
     int j=i,t=0;
     do{
       seen|=1<<j;
       int p=pos[j],l=label[j];
       do{
         p=(p+k)%5;
         if(++t>5)return false;
       }while(cycle[l][p]<0);
       j=a(cycle[l][p]);
     }while(j!=i);
     if(t!=5)return false;
   }
 }
 return true;
}
void coordinates(int i,int s){
 if(i==10){
   trials[s]++;
   if(works()){
     assert(s==5);
     for(int j=0;j<5;j++){
       assert(pos[j]==0 && pos[j+5]==1);
       assert(label[j]==j && label[j+5]==(label[5]+5-j)%5);
     }
     if(solutions[s]++<5){
       for(int j=0;j<10;j++)std::printf("%d",label[j]);
       std::printf(" ");
       for(int j=0;j<10;j++)std::printf("%d",pos[j]);
       std::printf("\n");
     }
   }
   return;
 }
 int l=label[i];
 bool first=cycle[l][0]<0;
 for(int p=0;p<5;p++){
    if(cycle[l][p]>=0) continue;
    if(!first && l==0 && cycle[l][1]<0 && p!=1)continue;
    pos[i]=p; cycle[l][p]=i;
    coordinates(i+1,s);
    cycle[l][p]=-1;
    if(first)break;
 }
}
void parts(int i,int s){
 if(i==10){
    for(int k=0;k<s;k++)if(cnt[k]<2)return;
    patterns[s]++;
    coordinates(0,s);return;
 }
 for(int z=0;z<=s && z<5;z++){
   if(i%5 && z==label[i-1])continue;
   if(i%5==4 && z==label[i-4])continue;
   label[i]=z;cnt[z]++;
   parts(i+1,std::max(s,z+1));
   cnt[z]--;
 }
}
int main(){
 for(auto &c:cycle)std::fill(c,c+5,-1);
 parts(0,0);
 assert(trials[2]==0 && trials[3]==115200 && trials[4]==585600 && trials[5]==75520);
 assert(solutions[5]==5);
 for(int i=2;i<=5;i++)std::printf("%d %lld %lld %lld\n",i,patterns[i],trials[i],solutions[i]);
}
