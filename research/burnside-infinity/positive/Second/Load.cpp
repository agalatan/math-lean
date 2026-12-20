// codex-2f29. Class-two relative extension. Export all root images and the two words.
#define AS_LIBRARY
#include "Tower.cpp"
int main(int argc,char**argv){
 assert(argc==2);PC p;
 ifstream in(argv[1]);in>>p.n;assert(p.n==91);
 p.d=p.n*(p.n+1)/2;p.h.assign(p.d,W{});
 int i,j,l,k;
 while(in>>i>>j>>l)while(l--){in>>k;p.h[id(i,j)].push_back(k);}
 for(int i=1;i<=p.n;i++)for(int j=max(i,35);j<=p.n;j++)if(p.h[id(i,j)].size()){
   assert(i<=2||(i==j&&(i==35||i==36)));
   assert(j<68&&p.h[id(i,j)][0]>=68);
 }
 auto a=p.col(word(U)).x,b=p.col(word(V)).x;
 assert(equal(a.begin(),a.begin()+35,b.begin()));
 cout<<"U "<<str(a,35)<<"\nV "<<str(b,35)<<endl;
 for(int k=1;k<=9;k++)for(auto&r:roots(k)){
   auto z=p.col(word(r+r+r+r+r)).x;
   assert(str(z,1).substr(0,34)==string(34,'0'));
   cout<<r<<" "<<str(z,35)<<endl;
 }
}
