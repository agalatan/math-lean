#ifdef NDEBUG
#error Assertions required
#endif
#include <iostream>
#include <vector>
#include <string>
#include <cstdint>
#include <array>
#include <cstdio>
#include <cassert>
#include <algorithm>
using namespace std;
// Common input. Capitals denote inverses. All matrix arithmetic is over F5.
constexpr int depth=3, points=125, n=34,m=n*(n+1)/2+2*points;
int idx(int j,int i){assert(0<i&&i<=j&&j<=n);return j*(j-1)/2+i-1;}
using Word=vector<int>;
using V=array<int,n+1>;
using Row=array<int,m>;
Word rule[n+1][n+1];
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
// All 31 tail digits after the first three can use arbitrary lifts.
void pc(){
 for(int i=depth+1;i<=n;i++){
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


Word go[points][2];
int nxt[points][2];
int cross(Col &c,int a,int s){
 for(int i:go[a][s])c.push(i);
 c.r[595+2*a+s]++;
 return nxt[a][s];
}
Word representative(int z){
 Word v;
 for(int i=1;i<=depth;i++){for(int k=0;k<z%5;k++)v.push_back(i);z/=5;}
 assert(z==0);return v;
}
void steps(){
 for(int a=0;a<points;a++)for(int s=0;s<2;s++){
   Col t(representative(a)+Word{s+1});
   int k=0;for(int i=depth;i>=1;i--)k=5*k+t.e[i];
   nxt[a][s]=k;
   // a * x_s = k * normalTail. Thus the label of the edge in
   // canonical transversal coordinates is k * normalTail * k^-1.
   Word tail;
   for(int i=depth+1;i<=n;i++)for(int l=0;l<t.e[i];l++)tail.push_back(i);
   if(tail.empty())continue;
   Col r(representative(k)+tail+inv(representative(k)));
   for(int i=1;i<=depth;i++)assert(!r.e[i]);
   for(int i=depth+1;i<=n;i++)for(int l=0;l<r.e[i];l++)go[a][s].push_back(i);
 }
 int before=rank0;
 for(int s=0;s<2;s++){
   bool seen[points]={};
   for(int a=0;a<points;a++)if(!seen[a]){
     int u=a;Col r({});
     for(int i=0;i<5;i++){assert(!seen[u]);seen[u]=true;u=cross(r,u,s);}
     assert(u==a&&r.e==V{});assert(add(r.r));
   }
 }
 assert(rank0==before+2*points/5);
}
void emit(string p,bool full=true){
 bool seen[points]={};
 for(int a=0;a<points;a++){
   if(seen[a])continue;
   Col r({});int u=a;
   for(int k=0;k<5;k++){
     seen[u]=true;
     for(int i:letters(p))for(int j=0;j<(i>0?1:4);j++)u=cross(r,u,abs(i)-1);
   }
   assert(r.e==V{}&&u==a);
   Row v=r.r;
   for(int &k:v)k=mod(k);
   string out;
   for(int i=0;i<m;i++){
     if(!basis[i][i]){
       int j=1;while(j*(j+1)/2<=i)j++;
       if(i>=595||i-j*(j-1)/2>=depth)out+=char('0'+v[i]);
       else assert(v[i]==0);
       continue;
     }
     int c=v[i];if(c)for(int j=i;j<m;j++)v[j]=(v[j]+(5-c)*basis[i][j])%5;
   }
   cout<<" "<<a<<"/"<<out;
   if(!full)break;
 }
}
int main(int argc,char**argv){
 assert(argc==2);FILE *src=fopen(argv[1],"r");assert(src);
 int i,j,t;
 while(cin>>j>>i>>t){
   assert(0<i&&i<j&&j<=34&&t>0&&rule[j][i].empty());
   for(int k=0;k<t;k++){int q;cin>>q;assert(q>j&&q<=34);rule[j][i].push_back(q);}
 }
 pc(); steps();
 vector<string> seeds;char s[200],u[200];
 while(fgets(s,sizeof(s),src))if(sscanf(s,"basis %d %190s",&t,u)==2&&t>564)seeds.emplace_back(u);
 fclose(src);assert(seeds.size()==31);
 for(auto p:seeds){cout<<p; emit(p); cout<<endl;}
 for(int d:{4})for(int g=0;g<(1<<(2*d));g++){
    string code,w;
    for(int h=0;h<d;h++){
      int a=1+((g>>(2*h))&3);
      code+=char(48+a);
      w+=string(min(a,5-a),"xyXY"[h%2+(a>2?2:0)]);
    }
    if(code.substr(0,2)==code.substr(2))continue;
    cout<<code;emit(w,false);cout<<endl;
 }
}
