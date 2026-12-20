#include <string>
#include <vector>
#include <algorithm>
#include <iostream>
#include <unordered_set>
#include <cassert>
using namespace std;
string J="aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
string inv(string s){reverse(s.begin(),s.end());for(char& c:s)c^=32;return s;}
string rot(const string& s,int j){return s.substr(j)+s.substr(0,j);}
string red(string s){
 int n=0;for(char c:s){
  if(n && (s[n-1]^32)==c)--n;else s[n++]=c;
 }
 int i=0;while(i*2<n&&(s[i]^32)==s[n-1-i])i++;
 return s.substr(i,n-i*2);
}
int booth(const string &x){
 int n=x.size()/2;
 int i=0,j=1,k=0;while(i<n&&j<n&&k<n){
  if(x[i+k]==x[j+k])k++;
  else if(x[i+k]>x[j+k]){i+=k+1;if(i==j)++i;k=0;}
  else{j+=k+1;if(i==j)++j;k=0;}
 }
 return min(i,j);
}
string norm(const string& s){
 auto d=s+s; return d.substr(booth(d),s.size());
}
string fifth(string r){return r+r+r+r+r;}
unordered_set<string> seen;
#include <array>
using Bits=unsigned __int128;
using I=uint64_t;
struct Record{int p; short i,k,m;};
int bottom(Bits z){return I(z)?__builtin_ctzll(I(z)):64+__builtin_ctzll(I(z>>64));}
template<class F> void fast(const string&s,int cap,F f){
 int n=s.size();
 Bits a=0,b=0;
 for(int i=n-1;i>=0;--i){a=(a<<1)|(s[i]&1);b=(b<<1)|((s[i]>>5)&1);}
 Bits mask=(Bits(1)<<n)-1;
 auto shift=[&](Bits v,int m){return (v>>m)|((v<<(n-m))&mask);};
 for(int m=1;2*m<n;++m){
  Bits eq=mask^((a^shift(a,m))|(b^shift(b,m)));
  int req=max(m+1,(n+5*m-cap+1)/2-m);
  Bits z=eq;
  for(int d=1;d<req && z;d*=2)z&=shift(z,min(d,req-d));
  if(!z)continue;
  Bits begin=eq==mask?Bits(1):z&~shift(eq,n-1);
  while(begin){
   int i=bottom(begin);begin&=begin-1;
   Bits stop=mask^shift(eq,i);
   int k=min({n,5*m,stop?m+bottom(stop):n});
   if(k<=2*m||n+5*m-2*k>cap)continue;
   f(i,k,m);
  }
 }
}
string move1(const string&s,Record r){
 auto t=rot(s,r.i);
 auto p=t.substr(0,r.m);
 return red(inv(fifth(p).substr(r.k))+t.substr(r.k));
}
vector<string> rts;
void gen0(string u,int n){
 if(!n){rts.push_back(u);return;}
 for(char c:string("aAbB"))if(u.empty()||c!=(u.back()^32))gen0(u+c,n-1);
}
#include <map>
#include <set>
int main(int argc,char**argv){
 int cap=argc>1?stoi(argv[1]):64;
 assert(cap<=65);
 vector<string> q;
 set<string> seeds;
 map<int,int> counts;
 for(int i=1;i<=10;i++)gen0("",i);
 assert(rts.size()==118096);
 for(auto &r:rts){
  auto v=red(fifth(r)+J);
  if(v.size()<=cap && seen.insert(norm(v)).second)q.push_back(v);
 }
 cout<<"seeds "<<q.size()<<endl;
 long long nbranch=0, rising=0;
 for(size_t x=0;x<q.size();x++){
  string s=q[x];
  int n=s.size();counts[n]++;
  assert(n>=42&&n<=cap);
  set<string> one,two;
  fast(s,cap,[&](int i,int K,int m){
   auto v=move1(s,Record{0,short(i),short(K),short(m)});
   one.insert(norm(v));
  });
  string d=s+s;
  for(int m=1;2*m<n;++m){
   int lo=2*m+1;
   if(lo>n || lo>5*m)continue;
   for(int i=0;i<n;++i){
    if(d.compare(i,lo-m,d,i+m,lo-m)) continue;
    auto r=d.substr(i,m);
    auto p=fifth(r);
    for(int k=lo;k<=min(n,5*m)&&d[i+k-1]==p[k-1];++k){
     auto z=red(inv(p.substr(k))+d.substr(i+k,n-k));
     if(z.size()<=cap)two.insert(norm(z));
    }
   }
  }
  assert(one==two);
  for(auto &v:one){
   ++nbranch;
   if(v.size()>n)rising++;
   if(seen.insert(v).second)q.push_back(v);
  }
 }
 for(auto [n,c]:counts)cout<<n<<" "<<c<<endl;
 cout<<"total "<<q.size()<<" edges "<<nbranch<<" growths "<<rising<<endl;
}
