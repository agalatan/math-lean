// suffix.cpp
#include <iostream>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
string dec(__int128 v){
 bool neg=v<0;
 string s;
 do{s.push_back('0'+abs(int(v%10)));v/=10;}while(v);
 if(neg)s+='-';
 reverse(s.begin(),s.end());
 return s;
}
template<class T>bool expand(const string&w,int n){
 vector<T>a(n);a[1]=1;
 for(char c:w){
  int i=tolower(c)=='y';
  if(islower(c)){for(int k=n/2-1;k>=1;k--)if(__builtin_add_overflow(a[2*k+i],a[k],&a[2*k+i]))return false;}
  else{for(int k=1;k<n/2;k++)if(__builtin_sub_overflow(a[2*k+i],a[k],&a[2*k+i]))return false;}
 }
 for(int j=1;j<n;j++)cout<<dec(a[j])<<"\n";
 return true;
}
int main(int argc,char**argv){
 int d=stoi(argv[1]);string input,w;
 cin>>input;
 for(char c:input){
  if(w.size()&&(c^w.back())==32)w.pop_back();
  else w+=c;
 }
 cerr<<"suffix "<<w.size()<<" letters after free reduction\n";
 int n=2<<d;
 if(!expand<long long>(w,n)&&!expand<__int128>(w,n))return 1;
 return 0;
}
