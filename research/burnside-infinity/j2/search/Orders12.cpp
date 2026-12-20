// Verify both sides explicitly. Only adjacent inverse cancellation in the base.
#include <algorithm>
#include <cassert>
#include <fstream>
#include <cstdint>
#include <iostream>
#include <string>
#include <map>
#include <tuple>
using namespace std;
string wordTwo="aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
string V;
string inv(string s){reverse(s.begin(),s.end());for(char&x:s)x^=32;return s;}
string reduce(const string& s){
 string t;t.reserve(s.size());
 for(char x:s)if(!t.empty()&&t.back()==(x^32))t.pop_back();else t+=x;
 return t;
}
string cyc(const string& s){
 string t=reduce(s);size_t i=0;
 while(i*2<t.size()&&t[i]==(t[t.size()-1-i]^32))i++;
 return t.substr(i,t.size()-i*2);
}
int least(const string& t){
 int n=t.size(),i=0,j=1,k=0;
 string d=t+t;
 while(i<n&&j<n&&k<n){
   if(d[i+k]==d[j+k]){k++;continue;}
   if(d[i+k]>d[j+k]){i+=k+1;if(i==j)++i;}
   else{j+=k+1;if(j==i)++j;}
   k=0;
 }
 return min(i,j);
}
map<int,int> strips;
int countAll=0,conjugated=0;
struct Stat{
 string name,s;
 int minLen=1<<20,maxLen=0,same=0;
 void check(const string& root,const string& p){
  string l=cyc(p+s),r=cyc(s+p);
  assert(l.size()==r.size());
  int d=(least(r)-least(l)+int(l.size()))%l.size();
  assert(l==r.substr(d)+r.substr(0,d));
  if(!d)++same;
  minLen=min(minLen,int(l.size()));
  maxLen=max(maxLen,int(l.size()));
 }
};
Stat words[1]={{"J2",wordTwo}};
void gen(string u,int n){
 if(n){
  for(char c:string("abAB"))if(u.empty()||c!=(u.back()^32))gen(u+c,n-1);
  return;
 }
 countAll++;
 assert(reduce(u)==u);
 auto m=cyc(u);
 int d=(u.size()-m.size())/2;
 auto x=u.substr(0,d);
 auto p=u+u+u+u+u;
 assert(x+m+inv(x)==u && reduce(p)==x+m+m+m+m+m+inv(x));
 if(d)++conjugated;
 strips[d]++;
 for(auto& stat:words)stat.check(u,p);
}
int main(){
 for(int k=1;k<=12;k++){gen("",k);cout<<"length "<<k<<" total "<<countAll<<" conjugated "<<conjugated<<endl;}
 assert(countAll==1062880);
 for(auto [d,n]:strips)cout<<"conjugator "<<d<<" bases "<<n<<endl;
 for(const auto& z:words)cout<<z.name<<" range "<<z.minLen<<".."<<z.maxLen<<" identical "<<z.same<<" rotation comparisons passed "<<countAll<<endl;
}
