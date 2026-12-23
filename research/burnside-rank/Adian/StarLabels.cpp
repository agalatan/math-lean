// Adapted from score/Cyclic.cpp and code/StarMoments.cpp (codex-2127).
// codex-2f29, task #209. Character check at cyclic cost six.
// The enumeration, Magnus differences and normal-closure solver below
// are adapted from codex-8e3d, ../rank/Phases.cpp. Assertions required.
constexpr int n=10;
#include <Magnus.hpp>
E v[4];
Mat h[3]; Row w[3][8];
void targets(){
 E L=ad(A,B),C=ad(inv(A),B);
 for(int i=0;i<4;i++)v[i]=pw(C,-i)*pw(B,-i)*L*pw(B,i-1)*pw(C,i+1);
 for(int k=0;k<3;k++){
   Group g;
   for(int i=0;i<4;i++)if(i!=k+1)g.add(v[i]);
   g.close();
   for(const auto& e:g.b)if(e.wt()>=5)h[k].push_back(logrow(e));
   for(int s=0;s<2;s++)for(int l=1;l<5;l++){
      E a=pw(v[k+1],s?-1:1);
      E y=inv(a)*pw(v[0],l)*a*pw(v[0],-l);
      while(y.wt()<5){
        int i=g.pivot[y.f()];assert(i>=0);
        y=y*pw(g.bi[i],y.a[y.f()]);
      }
      w[k][4*s+l-1]=logrow(y);
   }
   cout<<"K "<<k+1<<" low "<<g.b.size()-h[k].size()<<" high "<<h[k].size()<<endl;
 }
}
Mat tp[6][5],full[6],z;
int main(){
 setup();targets();nc=int(coords.size())+1;
 grid(gen[0].e,1,2,0,z);
 for(int i=0;i<6;i++)for(int a=0;a<5;a++){
   E x=(i==5?B:A*pw(B,i))*pw(gen[0].e,a);
   Mat raw;
   grid(x,1,1,0,raw);
   full[i].push_back(raw.front());
   for(size_t k=1;k<raw.size();k++){
     for(int j=0;j<nc;j++)raw[k][j]=(raw[k][j]+5-raw[0][j])%5;
     tp[i][a].push_back(raw[k]);
     full[i].push_back(raw[k]);
   }
 }

 for(int k=0;k<3;k++){
 Basis b;b.add(z);b.add(h[k]);b.add(full[5]);for(auto&r:w[k])b.add(r);
 for(int i=0;i<5;i++)for(int a=0;a<5;a++)b.add(tp[i][a]);
 int u=b.depth();
 for(int r=0;r<=3;r++)for(int j=0;j<=4-r;j++){

   for(int i=0;i<5;i++)for(int a=0;a<5;a++){
      Row v=fifth(A*pw(B,i)*pw(gen[0].e,a)); int tag=1;
      for(int l=0;l<j;l++)tag=tag*i%5;
      for(int l=0;l<r;l++)tag=tag*a%5;
      v.back()=tag;b.add(v);
   }
   Row o(nc,0);o.back()=1;
   assert(b.independent(o));b.pop(u);
 }
 }
 cout<<"All 3 x 14 moment tests passed"<<endl;
 Basis b;b.add(z);b.add(full[0]);b.add(full[5]);
 for(int omit=1;omit<=4;omit++){
   int cnt[3]={};int total=0;
   auto f=[&](auto &&self,int j)->void{
     if(j==5){
        total++;int u=b.depth();
        for(int k=0;k<3;k++){
          b.add(h[k]);for(auto &r:w[k])if(!b.independent(r)){cnt[k]++;break;} b.pop(u);
        }
     }else if(j==omit)self(self,j+1);
     else for(int a=0;a<5;a++){
        int v=b.depth();b.add(tp[j][a]);self(self,j+1);b.pop(v);
     }
   };
   f(f,1);assert(total==125&&!cnt[0]&&!cnt[1]&&!cnt[2]);cout<<"omitted "<<omit<<" total "<<total<<" hits "<<cnt[0]<<" "<<cnt[1]<<" "<<cnt[2]<<endl;
 }
}
