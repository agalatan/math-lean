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
// Project off the span of every other allowed type.
int price(int j,const R &t,Basis &b,int total){
 R z=t;b.clean(z);
 if(z==R{})return total?1:2;
 auto L=cols[j];for(auto&f:L)b.clean(f);
 if(total)for(auto&f:L){
   bool good=true;for(int l=0;l<d;l++)if(f[l]*total%5!=z[l]){good=false;break;}
   if(good)return 1;
 }
 // Try two terms. Each may carry any nonzero coefficient.
 for(int i=1;i<5;i++){
    int k=(5+total-i)%5;if(!k)continue;
    for(auto&f:L)for(auto&g:L){
       bool good=true;
       for(int l=0;l<d;l++)if((i*f[l]+k*g[l])%5!=z[l]){good=false;break;}
       if(good)return 2;
    }
 }
 return 3;
}
unsigned active;string digits;
int curMin;Mask example;long long valid;
void search(Basis &b,R t,Mask mask,Mask used,int depth){
  nodes++;
  if(__builtin_popcount(active)+2*depth>=curMin)return;
  R z=t;
  if(b.reduce(z)<0){
    valid++;
    Mask set=used|active;
    int score=__builtin_popcount(active)+2*depth;
    for(Mask a=set;a&&score<curMin;a&=a-1){
       int j=__builtin_ctz(a);
       Basis b0;for(Mask m=set^(1u<<j);m;m&=m-1)b0.addType(__builtin_ctz(m));
       int c=digits[j]-'0';
       int cost=price(j,t,b0,c);
       assert(cost>=(c?1:2));score+=cost-(c?1:2);
    }
    if(score<curMin){curMin=score;example=used;}
  }
  while(mask&&__builtin_popcount(active)+2*depth+2<curMin){
    int j=__builtin_ctz(mask);mask^=1u<<j;
    int p=b.r;b.addType(j);
    search(b,t,mask,used|(1u<<j),depth+1);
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
    if(n<7||n>=limit){b.restore(0);continue;}
    active=0x7fffffffu^m;digits=a;curMin=limit;example=0;nodes=valid=0;
    search(b,target[w],m,0,0);
    cout<<"type "<<w<<" mandatory "<<n<<" slots "<<curMin<<" sample "<<example<<" nodes "<<nodes<<" valid "<<valid<<endl;
    total+=nodes;
    b.restore(0);
 }
 cout<<"nodes "<<total<<endl;
}
