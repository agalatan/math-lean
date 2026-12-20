#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
#include <map>
using namespace std;
// Cyclotomic integers in the basis 1,ζ,ζ²,ζ³.
struct C {
  int32_t x[4]{};
  bool nz()const{return x[0]||x[1]||x[2]||x[3];}
  int height() const { return max(max(abs(x[0]),abs(x[1])),max(abs(x[2]),abs(x[3]))); }
  void add(int j){ if(j<4)x[j]++;else for(int i=0;i<4;i++)x[i]--; }
  C aut(int p) const {
    int t[5]={};for(int i=0;i<4;i++)t[(i*p)%5]=x[i];
    C ans;for(int i=0;i<4;i++)ans.x[i]=t[i]-t[4];return ans;
  }
  C operator*(C b)const{
    const auto a=x;const auto c=b.x;
    int aux=a[1]*c[3]+a[2]*c[2]+a[3]*c[1];
    return C{{a[0]*c[0]+a[2]*c[3]+a[3]*c[2]-aux,
      a[0]*c[1]+a[1]*c[0]+a[3]*c[3]-aux,
      a[0]*c[2]+a[1]*c[1]+a[2]*c[0]-aux,
      a[0]*c[3]+a[1]*c[2]+a[2]*c[1]+a[3]*c[0]-aux}};
  }
  C& operator-=(C b){for(int i=0;i<4;i++)x[i]-=b.x[i];return *this;}
  bool inverse(C &out,int &den) const{
    if(!nz()||height()>20)return false;
    out=aut(2)*aut(3)*aut(4);auto z=out*(*this);
    assert(z.x[0]>0 && !z.x[1] && !z.x[2] && !z.x[3]);
    den=z.x[0];int k=den;while(k%5==0)k/=5;return k==1;
  }
};
using row=array<C,25>;
struct Matrix {
  row B[25];int cols[25]{},scale[25]{},n=0;
  static bool ok(const row &v,int bound){
    for(auto &x:v)if(x.height()>bound)return false;
    return true;
  }
  // Successful pivots are powers of 5. Skipping a row can only
  // weaken the certified lower rank bound, never raise it.
  bool insert(row v){
    for(int q=0;q<n;q++){
       auto p=cols[q];
       auto y=v[p];if(!y.nz())continue;
       auto &b=B[q];
       if(scale[q]!=1)for(auto &z:v)for(auto &j:z.x)j*=scale[q];
       for(int i=0;i<25;i++)v[i]-=y*b[i];
       if(!ok(v,100000)){
         if(!normalize(v))return false;
       }
    }
    normalize(v);
    if(!ok(v,10000))return false;
    int best=INT32_MAX,k=-1,sc=0;C inv;
    for(int i=0;i<25;i++)if(v[i].nz()){
       C c;int d=0;
       if(v[i].inverse(c,d) && d<500 && c.height()<1100){
         int h=d+c.height();
         if(h<best){best=h;k=i;sc=d;inv=c;}
         if(h<=2)break;
       }
    }
    if(k<0)return false;
    for(auto &z:v)z=z*inv;
    while(sc%5==0 && divisible(v)){sc/=5;divide(v);}
    if(!ok(v,500))return false;
    assert(v[k].x[0]==sc && !v[k].x[1] && !v[k].x[2] && !v[k].x[3]);
    for(int q=0;q<n;q++)assert(!v[cols[q]].nz());
    cols[n]=k; B[n]=v; scale[n]=sc;n++;
    return true;
  }
  static bool divisible(const row& v){for(auto &z:v)for(auto &i:z.x)if(i%5)return false;return true;}
  static void divide(row& v){for(auto &z:v)for(auto &i:z.x)i/=5;}
  static bool normalize(row&v){
    bool nonzero=false;
    for(auto &z:v)nonzero|=z.nz();
    if(!nonzero)return false;
    while(divisible(v))divide(v);
    return ok(v,100000);
  }
};
vector<string> roots;
void generate(string w){
  if(w.size()){
   bool ok=true;
   for(int i=1;i<(int)w.size();i++)if(w.substr(i)+w.substr(0,i)<=w){ok=false;break;}
   if(ok)roots.push_back(w);
  }
  if(w.size()<9){ generate(w+'a');generate(w+'b');}
}
int attempt(const int *a,const int *b,const int *phase,int rotation){
   Matrix e;
   for(const auto &s:roots){
     bool used[25]{};
     for(int j=0;j<25;j++)if(!used[(j+rotation)%25]){
        int i=(j+rotation)%25;
        int z=i,t=0;
        row v{};
        for(int r=0;r<5;r++){
          used[z]=true;
          for(char c:s){
            if(c=='a')z=a[z];
            else{v[z].add(t);t=(t+phase[z])%5;z=b[z];}
          }
        }
        assert(t==0&&z==i);
        if(e.insert(v)&&e.n==20)return s.size();
     }
   }
   return -e.n;
}
int main(){
   generate("");sort(roots.begin(),roots.end(),[](auto&x,auto&y){return x.size()<y.size()||(x.size()==y.size()&&x<y);});
   string p;int t,r;map<int,int> hist;int count=0;int total=0;
   while(cin>>p>>t>>r){
      string L[7];int opts=1;
      for(int i=0;i<r;i++){cin>>L[i];opts*=5;}
      int a[25],b[25];
      for(int i=0;i<25;i++){
        int x=i%5,y=i/5;
        a[i]=(x+1)%5+5*y;b[i]=(x+t)%5+5*((y+p[x]-'0')%5);
      }
      for(int k=1;k<opts;k++){
         int h=k;while(h%5==0)h/=5;if(h%5!=1)continue;
         int phase[25]{};
         h=k;
         for(int i=0;i<r;i++){
           for(int j=0;j<25;j++)phase[j]=(phase[j]+(h%5)*(L[i][j]-'0'))%5;
           h/=5;
         }
         int n=attempt(a,b,phase,0);
         if(n<0){
           for(int offset=1; offset<25 && n<0; offset++)n=attempt(a,b,phase,offset);
         }
         hist[n]++;total++;
         if(n<0){
           cout<<p<<" "<<t<<" "<<k<<" ";for(int i:phase) cout<<i;
           cout<<" "<<n<<"\n";
         }
      }
      ++count;
   }
   assert(count==160&&total==46835&&hist.begin()->first>0);
   for(auto [k,v]:hist)cout<<"degree 25, pivots by length "<<k<<" count "<<v<<"\n";
}
