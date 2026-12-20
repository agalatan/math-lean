// Tests all eight shrink choices, encoding the 40 independent equal-length
// choices as masks. See README.md for the argument and the move definition.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <iostream>
#include <fstream>
#include <algorithm>
#include <vector>
#include <map>
#include <string>
using namespace std;
string inv(string s){reverse(s.begin(),s.end());for(char& x:s)x^=32;return s;}
string red(string s){
 string t;for(char x:s) if(!t.empty()&&t.back()==(x^32))t.pop_back();else t.push_back(x);
 int j=0;while(j*2<t.size()&&t[j]==(t[t.size()-j-1]^32))++j;
 return t.substr(j,t.size()-2*j);
}
struct Move{int i,m,k;int saving()const{return 2*k-5*m;}};
vector<Move> moves(string s,int gap){
 int n=s.size();string t=s+s;
 vector<Move> out;
 for(int m=1;m<=n&&m*5<=2*n+gap;++m){
  for(int i=0;i<n;++i){
   if(t[i+n-1]==t[i+m-1]||t[i]==(t[i+m-1]^32)) continue;
   int k=m;while(k<min(n,m*5)&&t[i+k]==t[i+k-m])++k;
   if(2*k+gap>=5*m)out.push_back({i,m,k});
  }
 }
 return out;
}
#include<cassert>
int main(){
 string w="b";
 for(char c:string("abbababbaaaa")) {
   string z;
   for(char x:inv(w)+inv(string(1,c))+w+c)if(!z.empty()&&z.back()==(x^32))z.pop_back();else z+=x;
   w=z;
 }
 assert(w.size()==9526);
 string orig=red(inv(w));assert(orig.size()==9520);
 auto ms=moves(orig,0);sort(ms.begin(),ms.end(),[](auto p,auto q){return p.i>q.i;});
 assert(ms.size()==48);
 int last=orig.size();
 for(auto t:ms){assert(t.i+t.k<=last);last=t.i;}
 auto bit=[](char a){return 1<<(a%32 + (a>96?2:0));};
 for(int h=0;h<256;++h){
  string s=orig;int d=0;
  vector<pair<int,int>> active;
  for(auto t:ms){
    int i=t.i;assert(t.m==2&&(t.k==5||t.k==6));
    if(t.k==6&&(h>>d++&1)){
       string p=s.substr(i,2);s.replace(i,6,inv(p+p));
       for(auto& q:active)q.first-=2;
    }else active.emplace_back(i,t.k);
  }
  assert(d==8);int n=s.size();vector<int> b(2*n);
  for(int i=0;i<n;i++)b[i]=bit(s[i]);
  int num=0;
  for(auto [i,k]:active){
   ++num;if(k==6){++num;continue;}
   string p=s.substr(i,2),r=inv((p+p+p+p+p).substr(5));
   for(int j=0;j<5;j++)b[i+j]|=bit(r[j]);
  }
  for(int i=0;i<n;i++)b[n+i]=b[i];
  assert(red(s)==s);for(auto [v,k]:active)if(k==5)for(int i:{(v+n-1)%n,v+4})assert((b[i]&((b[i+1]<<2)|(b[i+1]>>2)))==0);
  for(int m=1;5*m<=2*n;m++){
   int req=(5*m+1)/2-m;
   for(int i=0;i<n;){
    int j=req-1;while(j>=0&&(b[i+j]&b[i+j+m]))--j;
    if(j>=0)i+=j+1;
    else {if(m!=2) {
       assert(m==5&&i+13<=n);
       int q=0;string t=s;
       for(auto [v,k]:active)if(k==5&&v<i+13&&v+5>i){
         ++q;auto p=s.substr(v,2);t.replace(v,5,inv((p+p+p+p+p).substr(5)));
       }
       assert(q==1);
       assert(s.substr(i,8)!=s.substr(i+5,8));
       assert(t.substr(i,8)!=t.substr(i+5,8));
     }else --num;++i;}
   }
  }
  assert(num==0);
 }
 cout<<"verified 256 masks"<<endl;
}
