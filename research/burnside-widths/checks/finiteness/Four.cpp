// Four.cpp
#include "p34.h"
#ifdef NDEBUG
#error Run with assertions enabled
#endif
int fixedCount=0,allCount=0;
void rec(P a,string path,int d){
 assert(a!=P{});
 if(d==4){
   allCount++;
   bool fixed=c(a,x)==P{};
   assert(fixed==(path[7]=='H'));
   fixedCount+=fixed;
   return;
 }
 for(int j:{1,2})for(int i:{1,2}){
  P v=powp(a,i),t=powp(x,j),w=iv(t)*v*t;
  for(int z=0;z<3;z++){
   auto b=z==0?iv(v)*w:z==1?v*iv(w):v*powp(w*v,2);
   rec(b,path+" "+to_string(j)+to_string(i)+"DPH"[z],d+1);
  }
 }
}
int main(){
 init();
 rec(y,"",0);
 assert(fixedCount==6912 && allCount==20736);
 cout<<fixedCount<<" of "<<allCount<<" fixed, all nontrivial. Criterion verified.\n";
}
