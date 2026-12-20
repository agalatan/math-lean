#include "core.h"
int main(int argc,char**argv){
 int M=atoi(argv[1]);
 Graph G(300000000);
 if(argc>=3){
 const Word a={0},t={2},b=cj(a,t),c=cj(b,t);
 G.impose(b,1);G.impose(c,1);
 }
 G.noise=true;
 for(int k=1;k<=M;k++){
   G.fence=G.count;G.stepmerge=0;G.deep=0;
   sphere(k,[&](const Word&w){
     if(w>inverse(w)) return;
     G.active=w;
     G.impose(w,5);
   });
   cout<<"m "<<k<<" live "<<G.live<<" forced "<<G.closures<<" actual "<<G.stepmerge<<" deep "<<G.deep<<endl;
 }
}
