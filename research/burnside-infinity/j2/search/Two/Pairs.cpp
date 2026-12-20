#include <string>
#include <cassert>
#include <iostream>
#include <fstream>
#include <array>
#include <vector>
#include <algorithm>
using namespace std;
string J="aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
string red(const string& s){
 string t;for(char c:s)if(!t.empty()&&(t.back()^32)==c)t.pop_back();else t+=c;
 return t;
}
string inv(string s){reverse(s.begin(),s.end());for(char& c:s)c^=32;return s;}
string cyc(string t){
 t=red(t);int i=0;
 while(2*i<t.size()&&t[i]==(t[t.size()-i-1]^32))i++;
 return t.substr(i,t.size()-2*i);
}
struct Item{string r,p,t;};
vector<Item> data1;
void gen(string u,int n){
 if(n){for(char c:string("abAB"))if(!u.size()||u.back()!=(c^32))gen(u+c,n-1);return;}
 string p=red(u+u+u+u+u);
 data1.push_back({u,p,red(p+J)});
}
long long bins[220]={},num=0;
int best=200,cap;
ofstream out;
void test(const Item& s,const Item& r){
 const char* a=s.p.data(); const char*b=r.t.data();
 int n=s.p.size(),m=r.t.size();
 int x=0,y=0;
 while(x<n&&x<m&&a[n-1-x]==(b[x]^32))x++;
 while(x+y<n&&x+y<m&&a[y]==(b[m-1-y]^32))y++;
 int z=n+m-2*(x+y);
 if(x+y==n){
   int l=x,h=m-y;
   while(l+1<h&&b[l]==(b[h-1]^32)){++l;--h;z-=2;}
 }else if(x+y==m){
   int l=y,h=n-x;
   while(l+1<h&&a[l]==(a[h-1]^32)){++l;--h;z-=2;}
 }
 ++bins[z];++num;
 if(z<=cap||z<best){
   auto v=cyc(s.p+r.t);
   assert(v.size()==z);
   if(z<best){best=z;cout<<"minimum "<<z<<" "<<s.r<<" "<<r.r<<" "<<v<<endl;}
   if(z<=cap)out<<s.r<<" "<<r.r<<" "<<v<<"\n";
 }
}
#ifndef LIBRARY_ONLY
int main(int argc,char**argv){
 if(argc>2)J+=J;cap=argc>1?atoi(argv[1]):66;
 out.open("small.tsv");
 for(int n=1;n<=8;n++)gen("",n);
 assert(data1.size()==13120);
 for(auto& s:data1)for(auto&r:data1)test(s,r);
 cout<<"roots "<<data1.size()<<" pairs "<<num<<" minimum "<<best<<endl;
 for(int k=0;k<220;k++)if(bins[k])cout<<k<<" "<<bins[k]<<endl;
}
#endif
