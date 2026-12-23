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

void emit(string p){
 Col v(pow(letters(p),5));assert(v.e==V{});
 Row a=v.r;
 for(int k=0;k<m;k++)a[k]=mod(a[k]);
 string out;
 for(int k=0;k<m;k++){
    if(!basis[k][k]){out+=char('0'+a[k]);continue;}
    int s=a[k];
    if(s)for(int j=k;j<m;j++)a[j]=(a[j]+(5-s)*basis[k][j])%5;
 }
 assert(out.size()==31);cout<<" "<<out;
}
int main(int argc,char**argv){
 assert(argc==2);FILE *src=fopen(argv[1],"r");assert(src);
 int i,j,t;
 while(cin>>j>>i>>t){
   assert(0<i&&i<j&&j<=34&&t>0&&rule[j][i].empty());
   for(int k=0;k<t;k++){int q;cin>>q;assert(q>j&&q<=34);rule[j][i].push_back(q);}
 }
 pc();assert(checked==7140&&rank0==562);
 assert(add(Col(Word(5,1)).r)&&add(Col(Word(5,2)).r));
 vector<string> seeds;char s[200],u[200];
 while(fgets(s,sizeof(s),src))if(sscanf(s,"basis %d %190s",&t,u)==2&&t>564)seeds.emplace_back(u);
 fclose(src);assert(seeds.size()==31);
 for(auto p:seeds){cout<<p; emit(p); cout<<endl;}
 for(int d:{2,4})for(int g=0;g<(1<<(2*d));g++){
    string code,w;
    for(int h=0;h<d;h++){
      int a=1+((g>>(2*h))&3);
      code+=char(48+a);
      w+=string(min(a,5-a),"xyXY"[h%2+(a>2?2:0)]);
    }
    cout<<code;emit(w);cout<<endl;
 }

 for(string code:{"111144","111213","111214","111312","111314","111412","111413","111441","112131","112141","113121","113141","114121","114131","114144","114414","121243","121314","121342","121413","122232","122242","123222","123242","124222","124232","124243","124313","132333","133323","142434","143424","212134","212223","212224","212322","212324","212422","212423","212431","213134","213424","222233","222324","222332","222423","223233","223323"}){
   string w;
   for(int h=0;h<int(code.size());h++){
      int a=code[h]-'0';
      w+=string(min(a,5-a),"xyXY"[h%2+(a>2?2:0)]);
   }
   cout<<code;emit(w);cout<<endl;
 }
}
