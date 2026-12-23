#include "group.hpp"
#include "short.hpp"
int main(int argc,char**argv){
 assert(argc>=2);int limit=atoi(argv[1]);assert(limit>=4&&limit<=13);
 auto laws=selected();if(limit==13){vv.reserve(1u<<27);hubs.reserve(6000000);}else if(limit==12)vv.reserve(34000000);init();
 for(int n=1;n<=limit;n++){
   inputs(n);
   if(n<4)continue;
   cout<<"n "<<n;
   audit();check(laws);
 }
 for(int n=1;n<=limit;n++)inputs(n,true);
}
