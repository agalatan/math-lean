// Direct norms, degree-eleven differential test. Uses Magnus.hpp by codex-2127.
constexpr int n=11;
#include <Magnus.hpp>
#include <array>
Mat ts; Row y;E special;
E read(string s){
 E p;
 for(auto i:s)p=p*(i=='a'?A:i=='b'?B:i=='A'?inv(A):inv(B));
 return p;
}

void targets(){
 auto Y=comm(A,B);Mat &t=ts;
 for(int k=1;k<=4;k++){
   auto Q=[&](int i){E w;
      for(int d=0;d<5;d++){
         int l=(100-i-d*k)%5;
         w=w*A*pw(Y,l>2?l-5:l);
      }
      return w;
   };
   int i=(3*(k-1))%5;
   E q=Q(i);
   for(int j=0;j<5;j++)if(j!=i){
     auto z=comm(q,Q(j)); assert(z.wt()==11);t.push_back(logrow(z));
   }
 }
 E z=read("AABAbaBAbaBabABabaBabABabABAAbAABAbaaBAbaBabaBAbaBaabaBabAABabABAbaBAb");t.push_back(logrow(z));
 assert(z.wt()==7);special=z;
 y=t.front();
}
using I=vector<int>;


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
 Row zero,lin[13],cross[5][13],tri[2][2][2];
 Mat high,nonlin,allowed;
 void load(E q){
   zero=fifth(q);
#ifdef FULL
   // Changes invisible up to conjugacy in the exponent-five quotient at degree six.
   auto grant=[&](const E &x){
     Row z=fifth(q*x);add(z,zero,-1);allowed.push_back(z);
   };
   for(int j=3;j<14;j++)grant(comm(q,gen[j].e));
   for(int j=0;j<=5;j++){
     E g=j==5?B:A*pw(B,j);
     E v=pw(g,5);
     grant(v);grant(comm(v,j==5?A:B));
   }
#endif
   for(int i=1;i<int(gen.size());i++){
     Row z=fifth(q*gen[i].e);
     add(z,zero,-1);
     if(i>=14)high.push_back(z);
     else lin[i-1]=z;
   }
   for(int i=0;i<5;i++)for(int j=i;j<(i<2?13:5);j++){
      Row v=fifth(q*gen[i+1].e*gen[j+1].e);
      add(v,zero,-1);add(v,lin[i],-1);add(v,lin[j],-1);
      cross[i][j]=v; nonlin.push_back(v);
   }
   for(int i=0;i<2;i++)for(int j=i;j<2;j++)for(int k=j;k<2;k++){
      Row v=fifth(q*gen[i+1].e*gen[j+1].e*gen[k+1].e);
      add(v,zero,-1);add(v,lin[i],-1);add(v,lin[j],-1);add(v,lin[k],-1);
      add(v,cross[i][j],-1);add(v,cross[i][k],-1);add(v,cross[j][k],-1);
      tri[i][j][k]=v;nonlin.push_back(v);
   }
 }
};
#ifdef FULL
constexpr int sizeLab=25;
#else
constexpr int sizeLab=20;
#endif
Label lab[sizeLab];
Mat allValues(Label&u){
 Mat a=u.high;
 for(auto &x:u.lin)a.push_back(x);
 a.insert(a.end(),u.nonlin.begin(),u.nonlin.end());
 a.push_back(u.zero);
 return a;
}
void setupLabels(){
 setup();nc=int(coords.size())+1;targets();
 int cnt[8]={};
 for(auto &v:gen)cnt[v.s.size()]++;
 assert(cnt[2]==1&&cnt[3]==2&&cnt[4]==3&&cnt[5]==8&&cnt[6]==9&&cnt[7]==18);
 Basis b;Mat axis;
 grid(gen[0].e,1,2,0,axis);
 grid(A,0,1,0,axis);
#ifndef FULL
 grid(B,0,1,0,axis);
#endif
 b.add(axis);
 assert(b.depth()==(sizeLab==25?129:238));
 for(int u=0;u<5;u++)for(int v=0;v<5;v++){
   E g=pw(A,u)*pw(B,v);
   Row d=logrow(inv(g)*special*g);add(d,ts.back(),-1);
   assert(!b.independent(d));
 }
 assert(b.independent(y));cout<<"base "<<b.depth()<<endl;
 for(int j=0;j<sizeLab;j++){
   E g=sizeLab==25?pw(A,j/5)*B:A*pw(B,1+j/5);
   lab[j].load(g*pw(gen[0].e,j%5));
 }
 int d=b.depth();
 for(auto &u:lab)b.add(allValues(u));
 for(auto &z:ts)assert(!b.independent(z));
 assert(!b.independent(y));
 I piv(b.piv.begin()+d,b.piv.end());
 // Keep the pivot columns only after reducing modulo the base.
 auto erase=[&](Row &x){
    reduce(x,b);Row z;for(int i:piv)z.push_back(x[i]);x=z;
 };
 b.pop(d);erase(y);for(auto &z:ts)erase(z);
 for(auto &u:lab){
   for(auto &x:u.high)erase(x);
   for(auto &x:u.allowed)erase(x);
   for(auto &x:u.nonlin)erase(x);
   for(auto &x:u.lin)erase(x);
   for(auto &m:u.cross)for(auto &x:m)if(!x.empty())erase(x);
   for(auto &m:u.tri)for(auto &z:m)for(auto &x:z)if(!x.empty())erase(x);
   erase(u.zero);
 }
 nc=int(y.size());assert(nc==(sizeLab==25?253:144));
 cout<<"residual "<<nc<<endl;
}
void include(Basis &b,const Row &z){
  assert(b.independent(z,true));
}
void inputs(){
  const string pattern[4]={"12340000000000000","00001423000000002","00000000143200000","00000000000012340"};
  for(int j=0;j<4;j++)for(int i=0;i<17;i++)if(int s=pattern[j][i]-'0'){
    Row z=ts[i];add(z,ts[4*j],-s);assert(*max_element(z.begin(),z.end())==0);
  }
  Basis extras;Mat origins;
  for(auto &u:lab){
    extras.add(u.high);
    extras.add(u.nonlin);
    for(auto &x:u.lin)extras.add(x);
    origins.push_back(u.zero);
  }
  assert(extras.depth()==(sizeLab==25?239:134));
  for(auto &z:ts)assert(!extras.independent(z));
#ifdef FULL
  int total=0,sparse=0;
  solve(extras,origins,Row(nc),[&](const I &x){
    total++;
    for(int t=0;t<25;t+=5)if(count(x.begin()+t,x.begin()+t+5,0)<3)return;
    if(count(x.begin(),x.end(),0)==25)return;
    sparse++;
    assert(count(x.begin(),x.end(),0)==15);
    Basis b;Row z(nc);
    for(int i=0;i<25;i++)if(x[i]){
      auto &u=lab[i];
      add(z,u.zero,x[i]);b.add(u.high);b.add(u.nonlin);
      for(auto &v:u.lin)b.add(v);
    }
    for(auto &v:ts){Row a=v;add(a,z,-1);assert(b.independent(a));}
  });
  assert(total==48828125&&sparse==200);
  cout<<"aggregate words "<<total<<", sparse nonzero "<<sparse<<endl;
}
int charts=0,affine=0,distinct=0;
void badAffine(const Basis &h,const Basis &c,const Basis &p,const I &choice){
  Mat d;
  for(int i:choice)for(int j=2;j<5;j++)d.push_back(lab[i].lin[j]);
  int cases=0;
  solve(p,d,Row(nc),[&](const I &x){
    cases++;
    Basis b=c,used=h;Mat beta;
    Row known(nc);
    for(int i=0;i<5;i++){
      auto &u=lab[choice[i]];
      for(int l=0;l<5;l++){
        Row z(nc);
        for(int j=2;j<5;j++)add(z,u.cross[min(l,j)][max(l,j)],x[3*i+j-2]);
        if(l<2)beta.push_back(z);
        else{b.add(z);used.add(z);}
      }
      for(int j=2;j<5;j++){add(known,u.lin[j],x[3*i+j-2]);add(known,u.cross[j][j],-3*x[3*i+j-2]);}
    }
    for(int q=0;q<16;q+=4){
      Row y=ts[q];add(y,known,-1);
      solve(b,beta,y,[&](const I &v){
        affine++;
        Row z=y;const int n=used.depth();
        for(int j=0;j<10;j++)add(z,beta[j],-v[j]);
        for(int i=0;i<5;i++)for(int j=5;j<13;j++){
          auto &u=lab[choice[i]];
          Row a=u.lin[j];
          for(int k=0;k<2;k++)add(a,u.cross[k][j],v[2*i+k]);
          used.add(a);
        }
        assert(used.independent(z));used.pop(n);
      });
    }
  });
  assert(cases==125);
}
void chart(const I &choice){
  Basis h;
  for(int i:choice)h.add(lab[i].high);
  Basis c=h;
  for(int i:choice)for(int j=5;j<13;j++){
    auto &u=lab[i];c.add(u.lin[j]);for(int l=0;l<2;l++)c.add(u.cross[l][j]);
  }
  Basis p=c;
  for(int i:choice)for(int j=2;j<5;j++){
    auto &u=lab[i];
    for(int k=j;k<5;k++)p.add(u.cross[j][k]);
    for(int k=0;k<2;k++)p.add(u.cross[k][j]);
  }
  for(const auto &z:ts)assert(!p.independent(z));
  Basis d=p;
  for(int i:choice)for(int j=2;j<5;j++)d.add(lab[i].lin[j]);
  Basis r=d;
  for(int i:choice)r.add(lab[i].nonlin);
  for(int i:choice)for(int j=0;j<2;j++)include(r,lab[i].lin[j]);
  if(choice==I{0,5,10,15,20}){
    assert(d.depth()==p.depth()+12);
    badAffine(h,c,p,choice);return;
  }
  assert(d.depth()==p.depth()+15);
  int t=choice[2]%5;
  bool quad=t!=0&&choice[3]%5==3*t%5&&choice[4]%5==t;
  if(quad){
    charts++;
    Basis w=h;
    for(int i:choice)for(int j=5;j<13;j++)
      for(int l=0;l<2;l++)w.add(lab[i].cross[l][j]);
    assert(c.depth()==w.depth()+30);
    for(int a:choice){
      Basis test;
      for(int i:choice){
        auto &u=lab[i];
        if(i==a){
          test.add(u.allowed);
          // Degree-seven increments are free.
          for(int j=9;j<int(u.high.size());j++)test.add(u.high[j]);
        }else test.add(u.high);
      }
      for(auto &z:ts){assert(test.independent(z));distinct++;}
    }
  }
  for(const auto &z:ts){
    assert(c.independent(z)!=quad);
    if(quad)assert(!h.independent(z));
  }
}
int main(){
  setupLabels();inputs();
  for(int i=10;i<15;i++)for(int j=15;j<20;j++)for(int k=20;k<25;k++)
    chart({0,5,i,j,k});
  cout<<"affine exclusions "<<affine<<", quadratic profiles "<<charts<<endl;
  assert(charts==4&&affine==60000&&distinct==340);
  cout<<"degree-six conjugacy exclusions "<<distinct<<endl;
}
#else
  for(int i=0;i<4;i++)for(int j=0;j<i;j++){
    Basis b;
    for(int k:{i,j})for(int a=0;a<5;a++)b.add(allValues(lab[5*k+a]));
    for(auto &z:ts)assert(b.independent(z));
  }
  cout<<"all two-slope exclusions passed"<<endl;
  int tested=0,light=0;
  solve(extras,origins,Row(nc),[&](const I &x){
    tested++;
    int d=20-count(x.begin(),x.end(),0);
    if(d==0||d>7)return;
    light++;
    assert(d==5);
    int t=int(find_if(x.begin(),x.end(),[](int j){return j!=0;})-x.begin())/5;
    for(int i=0;i<20;i++)assert(x[i]==(i/5==t?x[5*t]:0));
  });
  assert(tested==9765625 && light==16);
  cout<<"aggregate words "<<tested<<", nonzero through seven "<<light<<endl;
}
int supports=0,probes=0,fibres=0;
void ranks(const I &choice){
  supports++;
  Basis c;
  for(int i:choice){
    auto &u=lab[i];c.add(u.high);
    for(int j=5;j<13;j++){
      c.add(u.lin[j]);
      for(int l=0;l<2;l++)c.add(u.cross[l][j]);
    }
  }
  for(const auto &z:ts)assert(c.independent(z));
  Basis p=c;
  for(int i:choice){
    auto &u=lab[i];
    for(int j=2;j<5;j++){
      for(int k=j;k<5;k++)p.add(u.cross[j][k]);
      for(int l=0;l<2;l++)p.add(u.cross[l][j]);
    }
  }
  for(int h:choice){
    Basis d=p;
    auto &u=lab[h];
    for(int j=0;j<2;j++)for(int k=j;k<2;k++)
      for(int l=k;l<2;l++)d.add(u.tri[j][k][l]);
    for(auto &z:ts)assert(!d.independent(z));
    for(int i:choice)for(int j=2;j<5;j++)include(d,lab[i].lin[j]);
    for(int j=0;j<2;j++)for(int k=j;k<2;k++)include(d,u.cross[j][k]);
    Mat quadratic;
    for(int j=2;j<5;j++)for(int l=j;l<5;l++)quadratic.push_back(u.cross[j][l]);
    for(int q=0;q<16;q+=4){
      int seen=0,ranks=0;
      solve(c,quadratic,ts[q],[&](const I &m){
        seen++;
        int z[3][3],v=0;
        for(int i=0;i<3;i++)for(int j=i;j<3;j++)
          z[i][j]=z[j][i]=m[v++]*(1+(i==j))%5;
        for(int a=0;a<3;a++)for(int b=0;b<a;b++)
          for(int i=0;i<3;i++)for(int j=0;j<i;j++)
            if((z[a][i]*z[b][j]-z[b][i]*z[a][j])%5)return;
        ranks++;
        assert(m[0] && *max_element(m.begin()+1,m.end())==0);
      });
      assert(seen==5 && ranks==1);
      probes+=seen;fibres++;
    }
  }
  Basis r=p;
  for(int i:choice){
    auto &u=lab[i];
    r.add(u.nonlin);
    for(int j=2;j<5;j++)r.add(u.lin[j]);
  }
  for(int i:choice)for(int l=0;l<2;l++)include(r,lab[i].lin[l]);
}
int exclusions=0;
void checkConditional(const I &choice){
  Basis c;
  for(int i:choice)c.add(lab[i].high);
  const int m=nc;
  I con;
  for(int i=0;i<nc;i++)if(c.b[i].empty())con.push_back(i);
  auto compress=[&](Row r){
    nc=m;reduce(r,c);
    Row v;for(int a:con)v.push_back(r[a]);
    nc=con.size();return v;
  };
  Mat d[3][25];
  Row q[3],w[4];
  for(int l=0;l<3;l++){
    auto &u=lab[choice[l]];
    q[l]=compress(u.cross[2][2]);
    for(int j=5;j<13;j++){
      Row s=compress(u.lin[j]),v=compress(u.cross[0][j]),t=compress(u.cross[1][j]);
      for(int k=0;k<25;k++){
        Row r=s;add(r,v,k/5);add(r,t,k%5);d[l][k].push_back(r);
      }
    }
  }
  for(int i=0;i<4;i++)w[i]=compress(ts[4*i]);

  Basis b;
  auto go=[&](auto &&self,int j)->void{
    int p=b.depth();
    if(j==3){
      for(int i=0;i<3;i++){
        b.add(q[i]);for(int k=0;k<4;k++){assert(b.independent(w[k]));exclusions++;}
        b.pop(p);
      }
      return;
    }
    for(int k=0;k<25;k++){
      b.add(d[j][k]);self(self,j+1);b.pop(p);
    }
  };
  go(go,0);nc=m;
}
int main(){
  setupLabels();
  inputs();
  for(int i=0;i<20;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
    if(i/5==j/5||j/5==k/5)continue;
    ranks({i,j,k});
    if(j%5==0&&k%5==0)checkConditional({i,j,k});
  }
  assert(supports==500&&fibres==6000&&probes==30000);
  assert(exclusions==3750000);
  cout<<"conditional exclusions "<<exclusions<<endl;
  cout<<"prefix triples "<<supports<<", quadratic systems "<<fibres<<", solutions "<<probes<<endl;
}
#endif
