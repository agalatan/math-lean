// Seven mixed occurrences. Adapted from CubicSix by codex-2f29. Uses the StarMoments grid and collector by codex-2127.
constexpr int n=10;
#include <Magnus.hpp>
#include <array>
#include <cstdlib>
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

using I=vector<int>;
using U=unsigned long long;
constexpr int limit=6;
int off;
void add(Row&x,const Row&v,int t){
 t=(t%5+5)%5;if(!t)return;
 for(int i=0;i<nc;i++)x[i]=(x[i]+v[i]*t)%5;
}
void reduce(Row&x,const Basis&b){
 for(int i=0;i<nc;i++)if(x[i]&&!b.b[i].empty())add(x,b.b[i],-x[i]);
}
// Solve sum_j x_j columns[j] = rhs modulo a known space.
template<class F> void solve(const Basis& b,Mat columns,Row rhs,F cb){
 reduce(rhs,b);
 for(auto &r:columns)reduce(r,b);
 const int d=int(columns.size());
 I sol(d),pivot(d,-1),free;
 Mat data(nc,Row(d+1));
 for(int i=0;i<nc;i++){
   for(int j=0;j<d;j++)data[i][j]=columns[j][i];
   data[i][d]=rhs[i];
 }
 int pos=0;
 for(int i=0;i<d;i++){
    int k=pos;
    while(k<nc&&!data[k][i])k++;
    if(k==nc){free.push_back(i);continue;}
    swap(data[pos],data[k]);
    auto &v=data[pos];int h=rec[v[i]];
    for(auto &a:v)a=a*h%5;
    for(int j=0;j<nc;j++)if(j!=pos&&data[j][i]){
       int s=5-data[j][i];
       for(int l=i;l<=d;l++)data[j][l]=(data[j][l]+s*v[l])%5;
    }
    pivot[i]=pos++;
 }
 for(int j=pos;j<nc;j++)if(data[j][d])return;
 auto walk=[&](auto &&self,int j)->void{
    if(j==int(free.size())){
       for(int i=0;i<d;i++)if(pivot[i]>=0){
         auto &v=data[pivot[i]];int t=v[d];
         for(auto k:free)t+=(5-v[k])*sol[k];
         sol[i]=t%5;
       }
       cb(sol);return;
    }
    for(int x=0;x<5;x++){sol[free[j]]=x;self(self,j+1);}
 };
 walk(walk,0);
}
struct Label{
 Row zero,lin[5],cross[2][5];
 Mat high,nonlin;
 void load(E q){
   zero=fifth(q);
   for(int i=1;i<int(gen.size());i++){
     Row z=fifth(q*gen[i].e);
     add(z,zero,-1);
     if(i>=6)high.push_back(z);
     else lin[i-1]=z;
   }
   for(int i=0;i<2;i++)for(int j=i;j<5;j++){
      Row v=fifth(q*gen[i+1].e*gen[j+1].e);
      add(v,zero,-1);add(v,lin[i],-1);add(v,lin[j],-1);
      cross[i][j]=v; nonlin.push_back(v);
   }
 }
} lab[20];
Mat allValues(Label&u){
 Mat a=u.high;
 for(auto &x:u.lin)a.push_back(x);
 a.insert(a.end(),u.nonlin.begin(),u.nonlin.end());
 a.push_back(u.zero);
 return a;
}
void setupLabels(){
 setup();nc=int(coords.size())+1;targets();
 Basis b;b.add(h);Mat axis;
 grid(gen[0].e,1,2,0,axis);
 for(auto t:{A*pw(B,off),B})grid(t,0,1,0,axis);
 b.add(axis);
 assert(b.independent(y));cout<<"base "<<b.depth()<<endl;
 for(int j=0;j<20;j++)lab[j].load(A*pw(B,(off+1+j/5)%5)*pw(gen[0].e,j%5));
 int d=b.depth();
 for(auto &u:lab)b.add(allValues(u));
 assert(!b.independent(y));
 I piv(b.piv.begin()+d,b.piv.end());
 // Keep the pivot columns only after reducing modulo the base.
 auto erase=[&](Row &x){
    reduce(x,b);Row z;for(int i:piv)z.push_back(x[i]);x=z;
 };
 b.pop(d);erase(y);
 for(auto &u:lab){
   for(auto &x:u.high)erase(x);
   for(auto &x:u.nonlin)erase(x);
   for(auto &x:u.lin)erase(x);
   for(auto &m:u.cross)for(auto &x:m)if(!x.empty())erase(x);
   erase(u.zero);
 }
 nc=int(y.size());assert(nc==70);
 cout<<"residual "<<nc<<endl;
}
U checked[8],admit[8],lifted[8],tried[8],pruned[8];
I choice;
Basis pre;
bool matched;
void tail(const I& weights,const I& coeff,Row r,Basis& b){
 int n=int(choice.size());
 I order;
 int singleton=-1;
 for(int k=0;k<n;k++){
   if(weights[k])order.push_back(k);
   else if(n==3&&count_if(choice.begin(),choice.end(),[&](int p){return p/5==choice[k]/5;})==1)singleton=k;
 }
 for(int k=0;k<n;k++)if(!weights[k]&&k!=singleton)order.push_back(k);
 if(singleton!=-1)order.push_back(singleton);
 assert(int(order.size())==n);
 auto walk=[&](auto &&self,int pos,Row x)->void{
    if(pos==n){
       tried[n]++;
       if(!b.independent(x)){
          cout<<"HIT "<<n<<" ";
          for(int k:choice)cout<<k<<" ";cout<<"mass ";
          for(int k:weights)cout<<k<<" ";cout<<"beta ";
          for(int k:coeff)cout<<k<<" ";cout<<endl;
          matched=true;
       }
       return;
    }
    int j=order[pos];
    const Label &u=lab[choice[j]];
    if(pos==n-1&&!weights[j]){
      int d=b.depth();
      for(int k=2;k<5;k++){b.add(u.lin[k]);for(int i=0;i<2;i++)b.add(u.cross[i][k]);}
      if(coeff[2*j] || coeff[2*j+1])b.add(u.nonlin);
      bool skip=b.independent(x);
      b.pop(d);
      if(skip){pruned[n]++;return;}
    }
    int s=weights[j],vx=coeff[2*j],vy=coeff[2*j+1];
    auto append=[&](int t,int p,int q,Row&z){
       add(z,u.cross[0][0],-t*p*(p-1)/2);
       add(z,u.cross[0][1],-t*p*q);
       add(z,u.cross[1][1],-t*q*(q-1)/2);
       for(int i=2;i<5;i++){
           Row v=u.lin[i];
           add(v,u.cross[0][i],p);add(v,u.cross[1][i],q);b.add(v);
       }
    };
    int d=b.depth();
    if(s){
       append(s,vx*rec[s]%5,vy*rec[s]%5,x);self(self,pos+1,x);b.pop(d);
    }else{
       for(int t=1;t<=((vx||vy)?2:1);t++)for(int p=0;p<5;p++)for(int q=0;q<5;q++){
           Row z=x;
           append(t,p,q,z);
           if(vx||vy)append(5-t,(p+(5-vx)*rec[t])%5,(q+(5-vy)*rec[t])%5,z);
           else z=x;
           self(self,pos+1,z);b.pop(d);
           if(matched)return;
       }
    }
 };
 walk(walk,0,r);
}
void test(){
 const int n=int(choice.size());
 Mat origins;
 for(int i:choice)origins.push_back(lab[i].zero);
 checked[n]++;
 solve(pre,origins,y,[&](const I &weights){
   int cost=n+int(count(weights.begin(),weights.end(),0));
   if(cost>(off==2?4:limit))return;
   admit[n]++;
   Row r=y;Basis b;Mat linear;
   for(int i=0;i<n;i++){
     auto &u=lab[choice[i]];
     add(r,u.zero,-weights[i]);b.add(u.high);
     for(int k=0;k<2;k++)linear.push_back(u.lin[k]);
   }
   int d=b.depth();
   for(int i:choice){
     auto &u=lab[i];b.add(u.nonlin);
     for(int k=2;k<5;k++)b.add(u.lin[k]);
   }
   Basis linearQuot=b;b.pop(d);
   solve(linearQuot,linear,r,[&](const I& coeff){
      lifted[n]++;
      if(cost!=(off==2?4:limit)){cout<<"lower "<<cost<<endl;abort();}
      Row z=r;
      for(int i=0;i<2*n;i++)add(z,linear[i],-coeff[i]);
      tail(weights,coeff,z,b);
      if(matched)exit(1);
   });
 });
}
void enumerate(int i){
 if(choice.size()>=2&&choice.front()/5!=choice.back()/5)test();
 if(choice.size()<(off==2?4:limit))for(int j=i;j<20;j++){
    choice.push_back(j);enumerate(j+1);choice.pop_back();
 }
}
int main(int argc,char**argv){
 assert(argc==1||argc==2);off=argc==1?0:atoi(argv[1]);assert(0<=off&&off<5);
 cout<<"offset "<<off<<endl;
 setupLabels();
 pre=Basis();
 for(auto &u:lab){
   pre.add(u.high);pre.add(u.nonlin);
   for(auto &x:u.lin)pre.add(x);
 }
 cout<<"pre "<<pre.depth()<<endl;
 for(int t=0;t<4;t++){
    Basis b;for(int j=0;j<5;j++)b.add(allValues(lab[5*t+j]));
    assert(b.independent(y));
 }
 for(int m=0;m<5;m++)for(int c=0;c<5;c++){
    Basis b;
    for(int t=1;t<=4;t++)b.add(allValues(lab[5*(t-1)+(m*t+c)%5]));
    assert(b.independent(y)==(off!=2));
 }
 int count=0;
 for(int i=0;i<20;i++)for(int j=i+1;j<20;j++)for(int k=j+1;k<20;k++){
    int delta=(j/5-i/5)*(k%5-i%5)-(k/5-i/5)*(j%5-i%5);
    if(delta%5==0)continue;
    Basis b;
    for(int a:{i,j,k})b.add(allValues(lab[a]));
    assert(!b.independent(y));
    count++;
 }
 assert(count==1000);
 if(off==2)cout<<"excluded 4 verticals, admitted 25 graphs and 1000 triangles, checking costs below five"<<endl;
 else cout<<"excluded 29 lines, admitted "<<count<<" triangles in linear relaxation"<<endl;
 for(int i=0;i<20;i++){
    choice.push_back(i);enumerate(i+1);choice.pop_back();
 }
 for(int i=2;i<=(off==2?4:limit);i++)cout<<i<<" "<<checked[i]<<" "<<admit[i]<<" "<<lifted[i]<<" "<<tried[i]<<" "<<pruned[i]<<endl;
}
