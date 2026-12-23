#ifdef NDEBUG
#error Assertions required
#endif
#include <iostream>
#include <vector>
#include <string>
#include <cstdint>
#include <array>
#include <cassert>
#include <algorithm>
using namespace std;
// Common input. Capitals denote inverses. All matrix arithmetic is over F5.
constexpr int n=44,m=n*(n+1)/2;
int idx(int j,int i){assert(0<i&&i<=j&&j<=n);return j*(j-1)/2+i-1;}
using Word=vector<int>;
using V=array<int,n+1>;
using Row=array<int,m>;
Word rule[n+1][n+1];
string roots[n+1];
string j2="xxyXYXYxYYxyXyXYxyxyXYYXYxYxyXXYxyyxyXyyXY";
string f2="aBabABAAbAABAAbABabaBAbABabaaBaabaaBabABAb";
string f50="AABaabABAbaaBAbaBAbABaabABAbaBabAABabaBAbaBAAbaBab";
string w70="AABAbaBAbaBabABabaBabABabABAAbAABAbaaBAbaBabaBAbaBaabaBabAABabABAbaBAb";
string lawOne="aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
Word letters(string s){
 Word w;
 for(char c:s){
  int i=c=='x'||c=='a'?1:c=='X'||c=='A'?-1:c=='y'||c=='b'?2:c=='Y'||c=='B'?-2:0;
  assert(i);w.push_back(i);
 }
 return w;
}
Word inv(Word w){reverse(w.begin(),w.end());for(int &x:w)x=-x;return w;}
Word operator+(Word w,const Word &v){w.insert(w.end(),v.begin(),v.end());return w;}
Word pow(Word w,int t){if(t<0)return pow(inv(w),-t); Word v;for(int j=0;j<t;j++)v=v+w;return v;}
Word eval(string s,const Word &x,const Word &y){
 Word w;for(int i:letters(s))w=w+pow(abs(i)==1?x:y,i>0?1:-1);return w;
}
// e stores the normal word. r counts the formal central tails.
struct Col{
 V e={};
 Row r={};
 void push(int i){
  if(i<0){for(int l=0;l<4;l++)push(-i);for(int x:inv(rule[-i][-i]))push(x);r[idx(-i,-i)]--;return;}
  bool c=e[i]==4;
  int p=n+1;
  for(int j=i+1;j<=n;j++)if(e[j]){
   r[idx(j,i)]+=e[j];
   if(!rule[j][i].empty())p=min(p,j);
  }
  e[i]=(e[i]+1)%5;
  if(c){r[idx(i,i)]++;if(!rule[i][i].empty())p=i+1;}
  if(p>n)return;
  V a=e;for(int j=p;j<=n;j++)e[j]=0;
  if(c)for(int z:rule[i][i])push(z);
  for(int j=p;j<=n;j++)for(int k=0;k<a[j];k++){
    push(j);for(int z:rule[j][i])push(z);
  }
 }
 Col(const Word &w,int j=0,int i=0){
  if(i)r[idx(j,i)]++;
  for(int k:w)push(k);
 }
 string str(){
   string s;for(int j=1;j<=n;j++)s+=char('0'+e[j]);return s;
 }
};
Row basis[m];
int rank0;
int mod(int x){return ((x%5)+5)%5;}
bool add(Row a){
 const int iv[]={0,1,3,2,4};
 for(int j=0;j<m;j++)a[j]=mod(a[j]);
 for(int j=0;j<m;j++)if(a[j]){
   int s=a[j];Row &b=basis[j];
   if(!b[j]){
     for(int k=j;k<m;k++)b[k]=a[k]*iv[s]%5;
     rank0++;return true;
   }
   for(int k=j;k<m;k++)a[k]=(a[k]+(5-s)*b[k])%5;
 }
 return false;
}
int checked;
void eq(const Col &u,const Col &v){
 assert(u.e==v.e);
 Row d;for(int j=0;j<m;j++)d[j]=u.r[j]-v.r[j];add(d);checked++;
}
// The 42 defining choices fix the lifts. Positive rewriting overlaps
// then restrict the 990 unknown central errors.
void pc(){
 bool seen[n+1]={};int def=0;
 for(int i=1;i<=n;i++)for(int j=i+1;j<=n;j++)if(rule[j][i].size()==1){
  int g=rule[j][i][0];if(g>34||seen[g])continue;seen[g]=true;
  Row r={};r[idx(j,i)]=1;add(r);def++;
 }
 assert(def==32);
 for(int i=35;i<=44;i++)eq(Col(pow(letters(roots[i]),5)),Col({i}));
 for(int i=1;i<=n;i++){
  eq(Col(Word{i}+rule[i][i],i,i),Col(rule[i][i]+Word{i},i,i));
  for(int j=i+1;j<=n;j++){
    Word ji={i,j};ji=ji+rule[j][i];
    eq(Col(Word{j}+rule[i][i],i,i),Col(ji+Word(4,i),j,i));
    eq(Col(rule[j][j]+Word{i},j,j),Col(Word(4,j)+ji,j,i));
    for(int k=j+1;k<=n;k++)
      eq(Col(Word{j,k}+rule[k][j]+Word{i},k,j),Col(Word{k}+ji,j,i));
  }
 }
 cout<<"checks "<<checked<<" rank "<<rank0<<" of "<<m<<endl;
}
bool law(string x,string y){
 Col c(eval(j2,letters(x),letters(y)));if(c.e!=V{}){cout<<"FAIL "<<x<<" "<<y<<" "<<c.str()<<endl;return false;}
 return add(c.r);
}
// Degree-seven auxiliary algebra, or degree nine for the reverse test.
// A monomial index has one leading sentinel bit, then 0 for X and 1 for Y.
namespace Aux {
#ifdef REVERSE
constexpr int N=1024;
#else
constexpr int N=256;
#endif
using Unit=array<int,N>;
using Coords=array<int,10>;
Unit a={},b={};
Unit mult(const Unit &x,const Unit &y){
  Unit z=x;
  for(int j=2;j<N;j++)if(y[j]){
    z[j]+=y[j];
    int l=31-__builtin_clz(j),h=N>>l;
    for(int i=2;i<h;i++)z[((i-1)<<l)+j]+=x[i]*y[j];
  }
  for(int j=2;j<N;j++)z[j]%=5;
  return z;
}
Unit power(Unit x,int i){
  Unit y={};i=(i%25+25)%25;
  while(i){if(i&1)y=mult(y,x);i/=2;if(i)x=mult(x,x);}
  return y;
}
Unit com(const Unit &x,const Unit &y){return mult(power(mult(y,x),-1),mult(x,y));}
Unit word(const Word &w,const Unit &x,const Unit &y){
  Unit p={},X=power(x,-1),Y=power(y,-1);
  for(auto c:w)p=mult(p,c==1?x:c==2?y:c==-1?X:Y);
  return p;
}
struct Lin{
 Unit rows[N]={};Coords tag[N]={};int dim=0;
 bool reduce(Unit v,Coords &t,bool insert=false){
   const int recip[]={0,1,3,2,4};
   for(int i=0;i<N;i++)if(v[i]){
     int s=v[i];
     if(!rows[i][i]){
       if(!insert)return false;
       for(int j=i;j<N;j++)rows[i][j]=v[j]*recip[s]%5;
       for(int j=0;j<10;j++)tag[i][j]=t[j]*recip[s]%5;
       dim++;return true;
     }
     for(int j=i;j<N;j++)v[j]=(v[j]+(5-s)*rows[i][j])%5;
     for(int j=0;j<10;j++)t[j]=(t[j]+(5-s)*tag[i][j])%5;
   }
   return !insert;
 }
 void add(Unit v,int i=-1){Coords t={};if(i>=0)t[i]=1;reduce(v,t,true);}
 Coords coords(const Unit &v){
   Coords t={};assert(reduce(v,t));for(int &x:t)x=(5-x)%5;return t;
 }
};
Lin base;
Unit rep[35];
#ifdef REVERSE
void reverseModel(){
  a[2]=b[3]=1;
  auto c=com(a,b),d=com(c,a),e=com(c,b);
  vector<pair<Unit,int>> inc={{c,1},{d,2},{e,2},{com(d,a),3},{com(d,b),3},{com(e,b),3}};
  auto F=letters(f2);
  for(const auto &w:{lawOne,j2,f2,w70}){
    auto z=word(letters(w),a,b);
    for(int j=0;j<64;j++)assert(!z[j]);
  }
  int tests=0;
  auto grid=[&](auto &&self,const Unit &x,const Unit &y,int start,int remaining)->void{
    tests++;base.add(word(F,x,y));
    for(int i=start;i<12;i++){
      auto &[u,t]=inc[i%6];
      if(t>remaining)continue;
      if(i<6)self(self,mult(x,u),y,i,remaining-t);
      else self(self,x,mult(y,u),i,remaining-t);
    }
  };
  vector<Unit> heads;
  for(int i=0;i<5;i++)for(int j=0;j<5;j++)heads.push_back(mult(power(a,i),power(b,j)));
  for(const auto &x:heads)for(const auto &y:heads)grid(grid,x,y,0,3);
  assert(tests==17500);
  F=letters(j2);for(const auto &x:heads)for(const auto &y:heads)if(!y[3])grid(grid,x,y,0,3);
  F=letters(lawOne);for(const auto &x:heads)for(const auto &y:heads)if(!y[3])grid(grid,x,y,0,3);
  F=letters(w70);for(const auto &x:heads)if(!x[3])for(const auto &y:heads)grid(grid,x,y,0,3);
  assert(tests==28000&&base.dim==91);
  cout<<"Restricted law tests "<<tests<<" span "<<base.dim<<endl;
  inc.push_back({power(a,5),4});inc.push_back({power(b,5),4});
  for(auto &t:vector<Unit>{com(com(d,a),a),com(com(d,a),b),com(com(d,b),b),
                            com(com(e,b),b),com(c,d),com(c,e)})inc.push_back({t,4});
  static Lin parts;
  for(auto [u,t]:inc){
    for(int j=0;j<(2<<(t));j++)assert(!u[j]);
    for(int j=4<<t;j<N;j++)u[j]=0;
    parts.add(u);
  }
  assert(parts.dim==14);
  auto fifths=[&](auto &&self,const Unit &x,int start,int remaining)->void{
    base.add(power(x,5));
    for(int i=start;i<int(inc.size());i++)if(inc[i].second<=remaining)
      self(self,mult(x,inc[i].first),i,remaining-inc[i].second);
  };
  fifths(fifths,a,0,4);base.add(power(b,5));
  base.add(word(letters(lawOne),a,b));
  base.add(word(letters(w70),a,b));
  // Normal closure. The pivot of a commutator is later than that of the initial row.
  for(int i=0;i<N;i++)if(base.rows[i][i]){
    assert(i>=32);
    base.add(com(base.rows[i],a));base.add(com(base.rows[i],b));
  }
  Coords v={};assert(!base.reduce(word(letters(j2),a,b),v));
  assert(word(letters(f50),a,b)==Unit{});
  auto x=Word{1},p=letters("xYXy"),q=inv(x)+p+x,f=p+q+inv(p)+inv(q),g=inv(p)+f+p;
  assert(word(inv(f)+inv(g)+f+g,a,b)==Unit{});
  for(int k=1;k<=4;k++){
    auto norm=[&](int i){
      Unit u={};
      for(int l=0;l<5;l++){int t=mod(-i-l*k);u=mult(mult(u,a),power(c,t>2?t-5:t));}
      return u;
    };
    int i=mod(3*(k-1));
    for(int j=0;j<5;j++)if(j!=i)assert(com(norm(i),norm(j))==Unit{});
  }
  assert(base.dim==94);
  cout<<"normal rank "<<base.dim<<" J2 survives"<<endl;
}
#endif

void setup(){
 a[2]=b[3]=1;
 rep[1]=a;rep[2]=b;
 auto c=com(a,b),d=com(c,a),e=com(c,b);
 vector<Unit> two;
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)for(int k=0;k<5;k++)
   two.push_back(mult(mult(power(a,i),power(b,j)),power(c,k)));
 for(auto &w:{lawOne,j2,w70}){
   auto v=word(letters(w),a,b);for(int i=0;i<64;i++)assert(!v[i]);
 }
 auto J=letters(j2);
 for(const auto &x:two)for(const auto &y:two){
   Unit z=word(J,x,y);
   for(int i=0;i<64;i++)assert(!z[i]);
   base.add(z);
 }
 assert(base.dim==15);
 vector<Unit> f;
 for(const auto &x:two)for(int i=0;i<5;i++)for(int j=0;j<5;j++){
   Unit v=power(mult(mult(x,power(d,i)),power(e,j)),5);
   Coords t={};
   for(auto g:{a,b})assert(base.reduce(com(v,g),t));
   f.push_back(v);
 }
 for(int i=35;i<=44;i++)base.add(power(word(letters(roots[i]),a,b),5),i-35);
 assert(base.dim==25);
 for(auto &v:f)base.coords(v);
 // Lines in the abelianization and the third-degree parameter.
 Coords origin[6],delta[6];
 for(int i=0;i<6;i++){
   auto g=i==5?b:mult(a,power(b,i));
   auto h=i==5?power(d,-1):e;
   auto r=base.coords(power(g,5)),s=base.coords(power(mult(g,h),5));
   origin[i]=r;
   for(int j=0;j<10;j++)delta[i][j]=mod(s[j]-r[j]);
   for(int u=0;u<5;u++)for(int v=0;v<5;v++){
     auto z=base.coords(power(mult(mult(g,power(d,u)),power(e,v)),5));
     for(int j=0;j<10;j++)assert(z[j]==mod(r[j]+(i==5?-u:v-i*u)*delta[i][j]));
   }
 }
 Coords coeff[4];coeff[0]=delta[0];coeff[3]=delta[5];
 for(int j=0;j<10;j++){
   coeff[1][j]=mod(3*(delta[1][j]-delta[4][j])-coeff[3][j]);
   coeff[2][j]=mod(3*(delta[1][j]+delta[4][j])-coeff[0][j]);
 }
 auto cubic=[&](int s,int t){
   Coords v={};for(int j=0;j<10;j++)
    v[j]=mod(s*s*s*coeff[0][j]+s*s*t*coeff[1][j]+s*t*t*coeff[2][j]+t*t*t*coeff[3][j]);
   return v;
 };
 Lin test;
 for(int i=0;i<6;i++){
   assert(delta[i]==(i==5?cubic(0,1):cubic(1,i)));
   Unit v={};copy(origin[i].begin(),origin[i].end(),v.begin());test.add(v);
 }
 for(int i=0;i<4;i++){Unit v={};copy(coeff[i].begin(),coeff[i].end(),v.begin());test.add(v);}
 assert(test.dim==10);
 for(const auto &x:two)for(const auto &y:two){
   auto l=base.coords(word(letters(lawOne),x,y));
   auto w=base.coords(word(letters(w70),x,y));
   int det=mod(x[2]*y[3]-x[3]*y[2]);
   auto dx=cubic(x[2],x[3]),dy=cubic(y[2],y[3]);
   for(int j=0;j<10;j++){
      assert(l[j]==mod(2*det*det*dy[j]));
      assert(w[j]==mod(det*det*dx[j]));
   }
 }
 cout<<"Six independent origins, cubic of rank four, J1 and W70 checked"<<endl;
 cout<<"Degree seven: 15625 J2 inputs, rank 15, 3125 fifths, central rank 10"<<endl;
 bool ok[35]={};ok[1]=ok[2]=true;
 for(int k=3;k<=34;k++)for(int j=2;j<k;j++)for(int i=1;i<j;i++)
   if(rule[j][i]==Word{k}){
     assert(!ok[k]&&ok[i]&&ok[j]);rep[k]=com(rep[j],rep[i]);ok[k]=true;
   }
 for(int j=1;j<=34;j++)for(int i=1;i<=j;i++){
   assert(ok[j]);
   Unit x=i==j?power(rep[j],5):com(rep[j],rep[i]),y={};
   for(int k:rule[j][i])y=mult(y,rep[k]);
   Coords z=base.coords(mult(power(y,-1),x));
   for(int h=0;h<10;h++)for(int r=0;r<z[h];r++)rule[j][i].push_back(35+h);
 }
}
}
const string selectedRoots[]={"XXYxy","XYYxy","XXyxyy","XXyxYY","XXyXYY","XXyyxY","XXyyXY","XXYxYY","XYxyXy","XYxYxyy"};
const pair<string,string> listJ[]={
  {"x","y"},
  {"x","xy"},
  {"x","XXy"},
  {"x","Xyy"},
  {"x","xyx"},
  {"y","x"},
  {"y","xy"},
  {"y","XXy"},
  {"y","Xyy"},
  {"y","xyx"},
  {"y","XXyX"},
  {"X","y"},
  {"X","XXy"},
  {"X","Xyy"},
  {"X","xyx"},
  {"Y","x"},
  {"Y","XXy"},
  {"Y","Xyy"},
  {"Y","XXyX"},
  {"xy","Xyy"},
  {"xy","XYx"},
  {"xy","XXyX"},
  {"XXy","y"},
  {"x","yy"},
  {"x","Xy"},
  {"x","xxyy"},
  {"x","XyyX"},
  {"y","XX"},
  {"y","xxyy"},
  {"y","xyyx"},
  {"y","XyyX"},
  {"XX","xy"}
};
string digits(const string &x){return x.substr(34);}
void targets(){
 auto a=Word{1},b=Word{2},c=inv(a)+inv(b)+a+b;
 auto p=letters("xYXy"),q=inv(a)+p+a,f=p+q+inv(p)+inv(q),g=inv(p)+f+p;
 assert(Col(inv(f)+inv(g)+f+g).e==V{});
 for(const auto &w:{f2,f50,j2})assert(Col(letters(w)).e==V{});
 for(int k=1;k<=4;k++){
   auto q=[&](int i){
     Word w;for(int z=0;z<5;z++){
       int t=mod(-i-z*k);w=w+a+pow(c,t>2?t-5:t);
     }return w;
   };
   int i=mod(3*(k-1));
   for(int j=0;j<5;j++)if(i!=j)assert(Col(inv(q(i))+inv(q(j))+q(i)+q(j)).e==V{});
 }
 cout<<"F2, F50, J2 and 16 adjacent comparisons trivial"<<endl;
 for(const auto &w:{lawOne,w70}){
   auto v=Col(letters(w));assert(v.str().substr(0,34)==string(34,'0'));
   cout<<w.substr(0,5)<<" tail "<<digits(v.str())<<endl;
 }
 assert(Col(letters(w70)).e==Col(Word(5,1)+pow(letters("XXYxy"),5)).e);
 auto X=Col(Word(5,1)),Y=Col(Word(5,2));
 cout<<"x5 "<<digits(X.str())<<" y5 "<<digits(Y.str())<<endl;
}
int main(){
#ifdef REVERSE
 Aux::reverseModel();return 0;
#endif
 assert(j2=="xxyXYXYxYYxyXyXYxyxyXYYXYxYxyXXYxyyxyXyyXY");
 int i,j,t;
 while(cin>>j>>i>>t){
   assert(0<i&&i<j&&j<=34&&t>0&&rule[j][i].empty());
   for(int k=0;k<t;k++){int q;cin>>q;assert(q>j&&q<=34);rule[j][i].push_back(q);}
 }
 for(int j=35;j<=44;j++)roots[j]=selectedRoots[j-35];
 Aux::setup();pc();assert(checked==15190&&rank0==956);
 for(int i=1;i<=2;i++){Col c(Word(25,i));assert(c.e==V{});assert(add(c.r));}
 for(auto &xy:listJ)assert(law(xy.first,xy.second));
 assert(rank0==m);cout<<"full rank "<<rank0<<endl;
 targets();
}
