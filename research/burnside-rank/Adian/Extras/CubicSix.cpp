// Cubic descent. Uses the StarMoments grid and collector by codex-2127.
constexpr int n=10;
#include <Magnus.hpp>
#include <array>
using T=array<E,3>;
Mat h;Row y;
void targets(){
  T p={A*B,A*B*A,A*B*B*A},q=p;
 for(int k=0;k<=4;k++){
    T D;for(int y=0;y<3;y++)D[y]=p[(2-k%3+y)%3]*q[(3-k%3+y)%3];
    E u=D[0]*inv(D[1]),v=D[1]*inv(D[2]),r=comm(comm(v,u),u);

       if(k==3){
          Group g;for(auto a:p)for(auto b:q)g.add(a*b);g.close();
          cout<<"H "<<g.b.size()<<endl;
          Group cur=g;
          for(int l=2;l<=4;l++){
            Group nest;
            for(auto a:cur.b)for(auto b:g.b){
              if(a.wt()+b.wt()<=n)nest.add(comm(a,b));
            }
            for(int j=0;j<int(nest.b.size());j++){
              for(auto &b:g.b)if(nest.b[j].wt()+b.wt()<=n)nest.add(comm(nest.b[j],b));
            }
            nest.close();cur=nest;
            cout<<"L "<<l<<" "<<cur.b.size()<<endl;
          }
          for(auto a:cur.b){assert(a.wt()>=5);h.push_back(logrow(a));}

       }
    if(k==3){assert(r.wt()>=5);y=logrow(r);}
    if(k==4){Basis b;b.add(h);Row z=logrow(r);for(int i=0;i<nc;i++)z[i]=(z[i]+10-2*y[i])%5;assert(!b.independent(z));cout<<"transition passed"<<endl;}
    T a,b;for(int i=0;i<3;i++){a[i]=p[i]*q[(i+1)%3]*p[(i+2)%3];b[i]=q[(i+2)%3]*p[(i+1)%3]*q[i];}p=a;q=b;
 }
}

Mat tp[6][5],full[6],z;
int main(){
 setup();nc=int(coords.size())+1;targets();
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

 {
 Basis b;b.add(z);b.add(h);b.add(full[5]);b.add(y);
 for(int i=0;i<5;i++)for(int a=0;a<5;a++)b.add(tp[i][a]);
 int u=b.depth();
 for(int r=0;r<=3;r++)for(int j=0;j<=3-r;j++){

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

 Basis b;b.add(z);b.add(full[0]);b.add(full[5]);b.add(h);
 cout<<"all ten moments passed"<<endl;
 for(int i=1;i<=4;i++){
    int u=b.depth();
    b.add(full[i]);assert(b.independent(y));b.pop(u);
 }
 cout<<"four one-line tests passed"<<endl;
 for(int i=1;i<=4;i++)for(int j=i+1;j<=4;j++){
    int u=b.depth();
    for(int a=0;a<5;a++)for(int c=0;c<5;c++){
       b.add(tp[i][a]);b.add(tp[j][c]);assert(b.independent(y));b.pop(u);
    }
 }
 cout<<"150 pair tests passed"<<endl;
 int hits=0;
 for(int a=0;a<5;a++)for(int c=0;c<5;c++){
   int u=b.depth();
   Row t(nc,0);
   for(int i=1;i<=4;i++){
      int l=(a+c*i)%5;
      b.add(tp[i][l]);
      Row r=fifth(A*pw(B,i)*pw(gen[0].e,l));
      for(int j=0;j<nc;j++)t[j]=(t[j]+r[j])%5;
   }
   b.add(t);
   if(!b.independent(y))hits++;
   b.pop(u);
 }
 assert(hits==0);cout<<"25 affine tests passed"<<endl;
}
