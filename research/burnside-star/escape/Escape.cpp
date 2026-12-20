#include "Projection.hpp"
using Turns=array<I,8>;
unique_ptr<Turns[]> jump;
int points;
void table(){
 lim=pow5(tail); points=lim*125;
 jump.reset(new Turns[points]);
 for(int h=0;h<125;h++) for(int g:{1,2}){
    V t{};t[g]=1;
    auto image=[&](int s){return norm(mul(lift(h,s),t));};
    V base=image(0);
    int h2=head(base);
    W off=digits(base),M[MAXT];
    for(int k=0;k<tail;k++){
      auto v=image(pow5(k));assert(head(v)==h2);
      M[k]=digits(v);
      for(int l=0;l<tail;l++)M[k][l]+=5-off[l];
    }
    int k0=tail/2,nl=pow5(k0),nh=pow5(tail-k0);
    vector<W> lo(nl,off),hi(nh);
    auto fillblock=[&](vector<W>& tab,int start,int stop){
      for(int i=0;i<int(tab.size());i++) {
        int z=i;
        for(int j=start;j<stop;j++,z/=5)
          for(int l=0;l<tail;l++)tab[i][l]+=z%5*M[j][l];
      }
    };
    fillblock(lo,0,k0);fillblock(hi,k0,tail);
    int slot=(g-1)*4;
    for(int j=0;j<nh;j++)for(int i=0;i<nl;i++){
       W x=lo[i]; for(int k=0;k<tail;k++) x[k]+=hi[j][k];
       jump[h*lim+(j*nl+i)][slot]=h2*lim+code(x);
    }
    for(int i=0;i<5;i++){
       int z=(unsigned(h*7919+149*i)*1000003u)%lim;
       auto v=image(z);assert(int(jump[h*lim+z][slot])==head(v)*lim+code(digits(v)));
    }
 }
#ifdef _OPENMP
 #pragma omp parallel for schedule(static)
#endif
 for(int i=0;i<points;i++)for(int x:{0,4}){
    I a=i;
    for(int j=1;j<=4;j++){a=jump[a][x];if(j>=2)jump[i][x+j-1]=a;}
    assert(jump[a][x]==I(i));
 }
}
struct Edge{I sum=0;uint16_t deg=0;};
unique_ptr<Edge[]> E;
unique_ptr<uint8_t[]> ball;
vector<I> B;
long long cols=0,pairs0=0,deleted=0;
constexpr I target=0xffffffffu;
void makeTarget(){
 map<I,int> m;
 for(int i=18;i<=20;i++){
   const auto& z=word[i];
   I e=0;
   for(int a=0;a<5;a++)for(auto t:z){m[e]+=(t<4?-1:1);e=jump[e][t];}
   assert(!e);
 }
 for(auto [e,w]:m)if(w%5)active.push_back({e,(w%5+5)%5});
}
int ro;
template<bool initial> bool walk(I id,Line& row){
 row.clear();
 if(id==target){row=active;return true;}
 auto [t,p]=rotations[id%ro];
 I e0=B[id/ro],e=e0;
 auto& z=word[t]; int n=z.size(),j=p;
 for(int k=0;k<5*n;k++){
   if(initial&&((e<e0&&ball[e])||(e==e0&&j<p)))return false;
   int t0=z[j];
   row.push_back({e,t0<4?4:1});e=jump[e][t0];
   if(++j==n)j=0;
 }
 assert(e==e0);
 // Quotient coincidences can occur. Reduce the signed chain modulo 5.
 for(size_t i=0;i<row.size();){
   for(size_t j=i+1;j<row.size();)if(row[i].first==row[j].first){
     row[i].second=(row[i].second+row[j].second)%5;
     row[j]=row.back();row.pop_back();
   }else j++;
   if(!row[i].second){row[i]=row.back();row.pop_back();}else i++;
 }
 return !row.empty();
}
void loadGraph(int radius){
 ball.reset(new uint8_t[points]());
 B={0};ball[0]=1;
 size_t prev=0;
 for(int r=1;r<=radius;r++){
   auto end=B.size();
   for(size_t i=prev;i<end;i++)for(int t:{0,3,4,7}){
     I e=jump[B[i]][t];if(!ball[e]){ball[e]=1;B.push_back(e);}
   }
   prev=end;
 }
 ro=rotations.size();
 cout<<"ball "<<B.size()<<" phases "<<ro<<endl;
 assert(B.size()*ro<target);
 E.reset(new Edge[points]());
 for(auto [e,v]:active)E[e]={target,1};
 // Distinct phase-equivalent columns need only one representative.
#ifdef _OPENMP
 #pragma omp parallel reduction(+:cols,pairs0)
#endif
 {
   Line row;row.reserve(32);
#ifdef _OPENMP
   #pragma omp for schedule(dynamic,64)
#endif
   for(int i=0;i<(int)B.size();i++)for(int j=0;j<ro;j++){
     I id=I(i)*I(ro)+I(j);
     if(!walk<true>(id,row))continue;
     cols++;pairs0+=row.size();
     for(auto [e,v]:row){
#ifdef _OPENMP
       #pragma omp atomic update
#endif
       E[e].sum^=id;
#ifdef _OPENMP
       #pragma omp atomic update
#endif
       E[e].deg++;
     }
   }
 }
 cout<<"passive "<<cols<<" pairs "<<pairs0<<" target "<<active.size()<<endl;
}
bool peel(){
 vector<I> stack;
 Line row;row.reserve(32);
 for(I i=0;i<I(points);i++){
   if(E[i].deg!=1)continue;
   stack.push_back(i);
   while(!stack.empty()){
     I x=stack.back();stack.pop_back();
     if(!E[x].deg)continue;
     assert(E[x].deg==1);
     I id=E[x].sum;
     if(id==target){cout<<"forced-zero "<<x<<" after "<<deleted<<endl;return true;}
     assert(walk<false>(id,row));
     for(auto [e,v]:row){
        assert(E[e].deg>0);
        E[e].sum^=id;
        if(--E[e].deg==1)stack.push_back(e);
     }
     assert(!E[x].deg&&E[x].sum==0);
     deleted++;
   }
 }
 long long core=0,nonzero=0;
 for(int i=0;i<points;i++)if(E[i].deg){core+=E[i].deg;nonzero++;}
 cout<<"core "<<(cols-deleted)<<" pairs "<<core<<" edges "<<nonzero<<endl;
 return false;
}
int main(int argc,char**argv){
 assert(argc>=3);
 last=atoi(argv[1]);int r=atoi(argv[2]);assert(last>=9&&last<=18&&r>=0);
 readTable();basis();roots();
 table();makeTarget();
 cout<<"PC "<<last<<" edges "<<points<<" radius "<<r<<" cpu "<<clock()/1e6<<endl;
 loadGraph(r);
 bool yes=peel();
 if(last==18&&r==13){
   assert(B.size()==867970 && ro==76 && active.size()==57);
   assert(cols==28584934 && pairs0==669759290 && deleted==28148825 && yes);
 }
 if(last==13&&r==9)assert(yes);
 cout<<(yes?"SEPARATED":"CORE")<<" cpu "<<clock()/1e6<<endl;
}
