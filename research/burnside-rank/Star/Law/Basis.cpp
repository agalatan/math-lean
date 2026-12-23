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
constexpr int n=34,m=n*(n+1)/2;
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
// The 32 defining choices fix the lifts. Positive rewriting overlaps
// then restrict the 595 unknown central errors.
void pc(){
 bool seen[n+1]={};int def=0;
 for(int i=1;i<=n;i++)for(int j=i+1;j<=n;j++)if(rule[j][i].size()==1){
  int g=rule[j][i][0];if(g>34||seen[g])continue;seen[g]=true;
  Row r={};r[idx(j,i)]=1;add(r);def++;
 }
 assert(def==32);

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
void scan(string p,int len) {
 if (rank0==m)return;
 if (len){
   for(char c:string("xyXY")){
     if(!p.empty()&&abs(c-p.back())==32)continue;
     scan(p+c,len-1);
   }
 }else{
   if(abs(p.front()-p.back())==32)return;
   Col r(pow(letters(p),5));assert(r.e==V{});
   if(add(r.r))cout<<"basis "<<rank0<<" "<<p<<endl;
 }
}
int main(){
 int i,j,t;
 while(cin>>j>>i>>t){
   assert(0<i&&i<j&&j<=34&&t>0&&rule[j][i].empty());
   for(int k=0;k<t;k++){int q;cin>>q;assert(q>j&&q<=34);rule[j][i].push_back(q);}
 }
 pc();assert(checked==7140 && rank0==562);
 for(int len=1;len<=10 && rank0<m;len++){
   scan("",len);
   constexpr int missing[]={33,31,29,25,20,10,1,0};
   assert(len<=7 && m-rank0==missing[len]);
   cout<<"length "<<len<<" missing "<<m-rank0<<endl;
 }
 assert(rank0==m);
}
