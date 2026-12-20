// research/burnside-star/code/StarMoments.cpp
// codex-2127, research only.
// c++ -O3 -std=c++17 StarMoments.cpp -o check && ./check
// Calculations over F_5, except the GL(4,11) check. See StarMoments.md.
#include <functional>
constexpr int n=12;
#include "Magnus.hpp"
E delta;
vector<Row> words(){
 E L=ad(A,B),R=ad(inv(A),B),V[5];
 for(int i=0;i<5;i++)V[i]=pw(R,-i)*pw(B,-i)*L*pw(B,i-1)*pw(R,i+1);
 // b_i, c_i, d_i in slots 1,2,3.
 E u[5][4];
 Group h;
 for(int i=0;i<5;i++)for(int j=1;j<=3;j++){
   E v=ad(pw(V[0],i),V[j]);u[i][j]=v;v.a[0]=(i*(2-j)+5)%5;h.add(v);
 }
 delta=inv(u[4][1])*u[0][3]*inv(u[1][2])*u[3][2]
        *u[0][2]*inv(u[0][3])*u[0][1]*inv(u[4][2]);
 assert(delta.wt()>=6);
 h.close();
 assert(!h.bad);
 Mat parts;
 for(auto &e:h.b)if(e.wt()>=5)parts.push_back(logrow(e));
 cerr<<"U="<<h.b.size()<<" intersection="<<parts.size()<<"\n";
 return parts;
}

Row target;
Mat kernel;                 // span of tag-zero differences
Mat full[6],tails[6][5],zeroRoots;
Row prefix[6][5];
void plusEq(Row &v,const Row &w,int c){
 c=(c%5+5)%5;
 for(size_t j=0;j<v.size();j++)v[j]=(v[j]+c*w[j])%5;
}
void prepare(){
 setup();
 assert(coords.size()==742 && gen.front().s=="ab");
 auto parts=words();
 assert(parts.size()==68);
 target=logrow(delta); // symbolic tag of delta is 1
 for(Row r:parts){
  int t=r.back();r.back()=0;plusEq(r,target,-t);
  kernel.push_back(move(r));
 }
 for(int i=0;i<6;i++)for(int a=0;a<5;a++){
   E x=(i==5?B:A*pw(B,i))*pw(gen[0].e,a);
   Mat raw;
   grid(x,1,1,0,raw);
   assert(raw.size()==157);
   prefix[i][a]=raw.front();
   full[i].push_back(raw.front());
   for(size_t k=1;k<raw.size();k++){
     plusEq(raw[k],raw[0],-1);
     tails[i][a].push_back(raw[k]);
     full[i].push_back(move(raw[k]));
   }
 }
 grid(gen[0].e,1,2,0,zeroRoots);
 assert(zeroRoots.size()==9);
}
int pow5(int a,int k){int s=1;while(k-->0)s=s*a%5;return s;}
void basic(){
 // Work modulo all within-prefix differences. The tags below depend
 // only on the prefix, so one reduction suffices for all 14 tests.
 Space common;
 for(const auto &r:kernel)common.add(r);
 common.add(target);
 for(const auto &r:zeroRoots)common.add(r);
 for(int i=0;i<6;i++)for(int a=0;a<5;a++)
   for(const auto &r:tails[i][a])common.add(r);
 for(int r=0;r<=3;r++)for(int j=0;j<=4-r;j++){
   Space s=common;
   for(int i=0;i<6;i++)for(int a=0;a<5;a++){
     Row p=prefix[i][a];
     p.back()=i==5?0:pow5(i,j)*pow5(a,r)%5;s.add(move(p));
   }
   assert(!s.bad);
 }
 cout<<"Verified 14 moment equations."<<endl;
 // Test all sets of four lines. To speed up the many tests, first
 // replace each full family by a triangular basis of its span.
 for(int i=0;i<6;i++){
   Space s;for(const auto &r:full[i])s.add(r);
   assert(s.rank==272);
   full[i].clear();for(auto &r:s.basis)if(!r.empty())full[i].push_back(move(r));
 }
 nc=coords.size();
 for(int x=0;x<6;x++)for(int y=x+1;y<6;y++){
   Basis b;b.add(zeroRoots);b.add(kernel);
   for(int i=0;i<6;i++)if(i!=x&&i!=y)b.add(full[i]);
   assert(b.independent(target));
 }
 cout<<"Verified all 15 masks of size four."<<endl;
}
// For each listed line every root has the same quadratic label and
// their scalars sum to zero. The other included lines are unrestricted.
int mono(Basis &b,const vector<int> &lines,size_t k=0){
 if(k==lines.size()){
   assert(b.independent(target));
   return 1;
 }
 int d=b.depth(),num=0;
 for(int a=0;a<5;a++){
   b.add(tails[lines[k]][a]);num+=mono(b,lines,k+1);b.pop(d);
 }
 return num;
}
void monochrome(){
 int num=0;
 for(int omit=0;omit<5;omit++)for(int free=0;free<5;free++)if(omit!=free){
   Basis b;b.add(zeroRoots);b.add(kernel);b.add(full[5]);b.add(full[free]);
   vector<int> lines;
   for(int i=0;i<5;i++)if(i!=omit&&i!=free)lines.push_back(i);
   num+=mono(b,lines);
 }
 assert(num==2500);
 cout<<"Verified "<<num<<" choices with four finite slopes."<<endl;
 Basis b;b.add(zeroRoots);b.add(kernel);b.add(full[5]);
 num=mono(b,{0,1,2,3,4});assert(num==3125);
 cout<<"Verified "<<num<<" choices with five finite slopes."<<endl;
}
// The exceptional mass on a triple of distinct labels has nonsquare
// discriminant. Enumerate the weights after normalizing moment one.
void triples(){
 int num=0;
 for(int m=0;m<3125;m++){
  int k=m,nz=0,x[4]={};
  for(int i=0;i<5;i++){
    int u=k%5;k/=5;nz+=(u!=0);
    for(int j=0;j<4;j++)x[j]=(x[j]+u*pow5(i,j))%5;
  }
  if(nz!=3||x[0]!=0||x[1]!=1)continue;
  int disc=(4*x[3]+2*x[2]*x[2])%5;
  assert(disc==2||disc==3);num++;
 }
 assert(num==20);
}
void pairs(){
 // Work only through degree 11. For each slope the normalized
 // quadratic labels add to c+e*t and their difference is +-h.
 nc=0;for(int k:coords)nc+=len[k]<=11;
 assert(nc==407);
 int checks=0;
 for(int c=0;c<5;c++)for(int e=0;e<5;e++)for(int h=1;h<=2;h++){
  Basis b;b.add(zeroRoots);b.add(kernel);
  Row diff(target.size());
  for(int i=0;i<5;i++){
    int p=(3*(c+e*i+h))%5,q=(3*(c+e*i+5-h))%5;
    assert((p+5-q)%5==h);
    b.add(tails[i][p]);b.add(tails[i][q]);
    plusEq(diff,prefix[i][p],rec[h]);plusEq(diff,prefix[i][q],-rec[h]);
  }
  int depth=b.depth();
  // lambda has been normalized to 1. mu != 0 is moment one.
  for(int mu=1;mu<=4;mu++){
    Row goal=target;plusEq(goal,diff,-mu);
    assert(b.independent(goal));checks++;
    for(int a=0;a<5;a++){
      b.add(tails[5][a]);
      for(int u=1;u<=4;u++){
        Row r=goal;plusEq(r,prefix[5][a],-u);
        assert(b.independent(r));checks++;
      }
      b.pop(depth);
    }
  }
 }
 assert(checks==4200);
 cout<<"Verified "<<checks<<" tests with five pairs."<<endl;
}
// Extra test for a fixed delta with six pairs and no zero-vector root.
void deltaPairs(){
 nc=0;for(int k:coords)nc+=len[k]<=10;
 assert(nc==221);
 int checks=0;
 for(int c=0;c<5;c++)for(int e=0;e<5;e++)for(int h=1;h<=2;h++){
   Basis b;Row diff(target.size());
   for(int i=0;i<5;i++){
     int p=(3*(c+e*i+h))%5,q=(3*(c+e*i+5-h))%5;
     b.add(tails[i][p]);b.add(tails[i][q]);
     plusEq(diff,prefix[i][p],rec[h]);plusEq(diff,prefix[i][q],-rec[h]);
   }
   int depth=b.depth();
   for(int a=0;a<5;a++)for(int t=a;t<5;t++){
     b.add(tails[5][a]);b.add(tails[5][t]);
     for(int mu=1;mu<=4;mu++)for(int u=1;u<=4;u++){
       Row r=target;plusEq(r,diff,-mu);
       plusEq(r,prefix[5][a],-u);plusEq(r,prefix[5][t],u);
       assert(b.independent(r));checks++;
     }
     b.pop(depth);
   }
 }
 assert(checks==12000);
 cout<<"Verified "<<checks<<" tests for delta with six pairs."<<endl;
}
// Triangular representation modulo 11 for the case without vertical
// roots or zero vectors. All matrices here have order dividing 55.
struct M{
 int a[4][4]={};
 M(){for(int i=0;i<4;i++)a[i][i]=1;}
 M operator*(const M &b)const{
   M c;
   for(int i=0;i<4;i++)for(int j=0;j<4;j++){
     int t=0;for(int k=0;k<4;k++)t+=a[i][k]*b.a[k][j];
     c.a[i][j]=t%11;
   }
   return c;
 }
 M exp(int k)const{
    M y,x=*this;
    for(k=(k%55+55)%55;k;k>>=1){if(k%2)y=y*x;x=x*x;}
    return y;
 }
};
void deltaMissingVertical(){
 M a,b;
 a.a[0][0]=4;a.a[1][1]=5;a.a[2][2]=9;
 for(int i=0;i<3;i++)b.a[i][i+1]=1;
 M L=a*b*a.exp(-1),C=a.exp(-1)*b*a,v[5];
 for(int i=0;i<5;i++)v[i]=C.exp(-i)*b.exp(-i)*L*b.exp(i-1)*C.exp(i+1);
 auto g=[&](int i,int j,int s=1){return v[0].exp(i)*v[j].exp(s)*v[0].exp(-i);};
 M m=g(4,1,-1)*g(0,3)*g(1,2,-1)*g(3,2)*g(0,2)*g(0,3,-1)*g(0,1)*g(4,2,-1);
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)assert(m.a[i][j]==(i==j)+8*(i==0&&j==3));
 cout<<"Verified the GL(4,11) obstruction."<<endl;
}
int main(){
 prepare();basic();triples();pairs();deltaPairs();deltaMissingVertical();
 nc=coords.size();monochrome();
 cout<<"All checks passed. The unrestricted Burnside question remains open."<<endl;
}
