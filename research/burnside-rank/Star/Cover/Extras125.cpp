// Necessary support conditions over the 25-coset cover.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <sstream>
#include <iostream>
#include <map>
#include <vector>
#include <string>
using namespace std;
constexpr int d=320;
using R=array<unsigned char,d>;
vector<R> cols[31];map<string,R> target;
R row(const string&s){R a;int h=s.find('/');assert(h>=1&&h<=3&&int(s.size())==d+h+1);for(int i=0;i<d;i++){a[i]=s[i+h+1]-'0';assert(a[i]<5);}return a;}
struct Basis{
 R v[d]={};
 int piv[d],r=0;
 int reduce(R&a)const{
   for(int i=0;i<d;i++)if(a[i]){
     if(!v[i][i])return i;
     int c=5-a[i];auto& u=v[i];
     for(int j=i;j<d;j++)a[j]=(a[j]+c*u[j])%5;
   }
   return -1;
 }
 bool add(R a){
    int i=reduce(a);if(i<0)return false;
    int iv[]={0,1,3,2,4};int x=iv[a[i]];
    for(int j=i;j<d;j++)v[i][j]=(a[j]*x)%5;
    piv[r++]=i;return true;
 }
 void clean(R&a)const{
   for(int i=0;i<d;i++)if(a[i]&&v[i][i]){
     int c=5-a[i];auto& u=v[i];
     for(int j=i;j<d;j++)a[j]=(a[j]+c*u[j])%5;
   }
 }
 void addType(int j){for(auto&a:cols[j])add(a);}
 void restore(int prev){while(r>prev)v[piv[--r]].fill(0);}
};
using Mask=unsigned;
unsigned long long nodes;
int best;Mask example;
void search(Basis &b,R t,Mask mask,Mask used,int depth){
  nodes++;
  if(b.reduce(t)<0){best=depth;example=used;return;}
  if(depth+1>=best||!mask)return;
  while(mask&&depth+1<best){
    int j=__builtin_ctz(mask);mask^=1u<<j;
    int p=b.r;b.addType(j);
    if(b.r>p)search(b,t,mask,used|(1u<<j),depth+1);
    b.restore(p);
  }
}
int main(int argc,char**argv){
 assert(argc>=3);ifstream f(argv[1]);string line,s,t;
 getline(f,line);assert(line=="checks 5456 rank 376 of 845");
 int k=0;
 while(getline(f,line)){
    istringstream in(line);in>>s;
    if(k<31){while(in>>t)cols[k].push_back(row(t));assert(cols[k].size()==25);}
    else{in>>t;assert(t.substr(0,2)=="0/");target[s]=row(t);}
    k++;
 }
 assert(k==271);
 Basis b;
 for(int i=0;i<31;i++)b.addType(i);
 assert(b.r==165);
 for(auto [_,a]:target)assert(b.reduce(a)<0);
 cout<<"span "<<b.r<<endl;b.restore(0);
 int limit=atoi(argv[2]);unsigned long long total=0;
 while(getline(cin,line)){
    if(line.substr(0,5)!="type ")continue;
    int n,c;string w,a;istringstream(line)>>s>>w>>s>>n>>s>>c>>a;
    assert(a.size()==31&&target.count(w));
    Mask m=0;
    for(int i=0;i<31;i++)if(a[i]=='0')m|=1u<<i;else b.addType(i);
    vector<R> backup[31];
    for(int i=0;i<31;i++)if(m&(1u<<i)){
       backup[i]=cols[i];
       for(auto &v:cols[i])b.clean(v);
    }
    best=limit+1;example=0;nodes=0;
    search(b,target[w],m,0,0);
    int h=min(best,limit+1);
    cout<<"type "<<w<<" required "<<n<<" rank "<<b.r<<" extra "<<h<<" slots "<<n+2*h<<" cost "<<c+2*h<<" sample "<<example<<" nodes "<<nodes<<endl;
    total+=nodes;
    for(int i=0;i<31;i++)if(m&(1u<<i))cols[i]=backup[i];
    b.restore(0);
 }
 cout<<"nodes "<<total<<endl;
}
