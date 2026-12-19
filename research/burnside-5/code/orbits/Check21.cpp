// Burnside-Orbits/Check21.cpp
// Exact integral Magnus check. Store only positive-degree terms of a unit.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <cassert>
#include <cctype>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Z=int64_t;
using Wide=__int128_t;
Z narrow(Wide x){assert(x>=INT64_MIN && x<=INT64_MAX);return Z(x);}
constexpr int cap=21;
int wt(const string&w){return w.size()+count(w.begin(),w.end(),'t');}
bool lyn(const string&w){
 for(size_t j=1;j<w.size();j++)if(w>=w.substr(j))return false;
 return !w.empty();
}
vector<string> words;
vector<int> W,len,code;
vector<int> lookup(1<<(cap+1),-1);
map<string,int> id;
void gen(string s,int k){
 if(k>cap)return;
 words.push_back(s);
 gen(s+'t',k+2);gen(s+'x',k+1);
}
struct Term {int i;Z v;};
using S=vector<Term>;
vector<Z> work;
vector<char> mark;
vector<int> seen;
void init(){
 gen("",0);
 sort(words.begin(),words.end(),[](auto&a,auto&b){return wt(a)==wt(b)?a<b:wt(a)<wt(b);});
 for(int j=0;j<int(words.size());j++){
  auto &s=words[j];id[s]=j;W.push_back(wt(s));len.push_back(s.size());
  int u=1;for(char c:s)u=2*u+(c=='t');
  code.push_back(u);lookup[u]=j;
 }
 work.resize(words.size());mark.resize(words.size());
}
void inc(int i,Wide v){
 assert(i>0&&i<int(words.size()));
 if(!mark[i]){mark[i]=1;seen.push_back(i);}
 work[i]=narrow(work[i]+v);
}
S flush(){
 S s;sort(seen.begin(),seen.end());
 for(int i:seen){
  if(work[i])s.push_back({i,work[i]});
  work[i]=0;mark[i]=0;
 }
 seen.clear();
 return s;
}
void add(const S&a,int k=1,int m=cap){
 for(auto [i,u]:a){if(W[i]>m)break;inc(i,Wide(u)*k);}
}
void cross(const S&a,const S&b,int k=1,int m=cap){
 if(b.empty())return;
 for(auto [i,u]:a){
  if(W[i]+W[b[0].i]>m)break;
  for(auto [j,v]:b){
   if(W[i]+W[j]>m)break;
   int t=lookup[((code[i]-1)<<len[j])+code[j]];
   inc(t,Wide(u)*v*k);
  }
 }
}
S mul(const S&a,const S&b,int m=cap){
 add(a,1,m);add(b,1,m);cross(a,b,1,m);return flush();
}
S inv(const S&a,int m=cap){
 S r,term=a;
 int sign=-1;
 while(!term.empty()){
  add(r);add(term,sign,m);r=flush();
  cross(term,a,1,m);term=flush();sign=-sign;
 }
 return r;
}
S bracket(const S&a,const S&b,int m,int extra){
 const auto c=inv(mul(b,a,extra),extra);
 cross(a,b,1,m);cross(b,a,-1,m);
 auto t=flush();add(t);cross(c,t,1,m);return flush();
}
map<pair<string,int>,S> memo;
const S& lie(const string& w,int extra){
 auto key=make_pair(w,extra);
 auto iter=memo.find(key);if(iter!=memo.end())return iter->second;
 assert(lyn(w));
 if(w.size()==1)return memo[key]={{id.at(w),1}};
 for(size_t j=1;j<w.size();j++)if(lyn(w.substr(j))){
  const string left=w.substr(0,j),right=w.substr(j);
  const auto &a=lie(left,extra);
  const auto &b=lie(right,extra);
  return memo[key]=bracket(a,b,wt(w)+extra,extra);
 }
 abort();
}
S mag(const string&w){
 S a;
 for(char c:w){
  assert(string("xXtT").find(c)!=string::npos);
  S letter={{id.at(string(1,tolower(c))),1}};
  if(isupper(c))letter=inv(letter);
  a=mul(a,letter);
 }
 return a;
}
// If all factors start in weight 9 or higher only quadratic terms matter.
struct High{
 vector<Z> r;
 High():r(words.size()){}
 void set(int i,Wide v){assert(W[i]>=9);r[i]=narrow(r[i]+v);}
 S get(int m=cap)const{
  S out;
  for(int i=1;i<int(words.size())&&W[i]<=m;i++)if(r[i])out.push_back({i,r[i]});
  return out;
 }
 void append(const S&a,Z n=1){
  if(!n)return;
  auto low=get(12);
  for(auto [i,u]:a)set(i,Wide(n)*u);
  cross(low,a);
  for(auto [i,u]:flush())set(i,Wide(n)*u);
  if(n!=1&&!a.empty()&&2*W[a[0].i]<=cap){
   cross(a,a);
   Z k=narrow(Wide(n)*(Wide(n)-1)/2);
   for(auto [i,u]:flush())set(i,Wide(k)*u);
  }
 }
};
S conjugate(const S&z,const S&g,const S&gi){
 // g(1+z)g^-1 minus one, only g through weight 12 needed.
 add(z);cross(g,z);auto h=flush();
 add(h);cross(h,gi);return flush();
}
S paired(const string&h,const S&z){
 S g=mag(h),gi=inv(g,12);
 vector<S> q{z};
 for(int j=1;j<=5;j++)q.push_back(conjugate(q.back(),g,gi));
 // (h Z)^5 (h Z^-1)^-5
 High a;
 for(int j=1;j<=5;j++)a.append(q[j]);
 for(int j=5;j>=1;j--)a.append(q[j]);
 return a.get();
}
int main(int argc,char**argv){
 init();
 const bool build=argc==2&&string(argv[1])=="--build";
 ifstream input("Pairs21.txt");
 string h,w;
 Z n;
 High correction,part;
 int groups=0,terms=0;
 while(input>>h>>w>>n){
  assert(wt(w)>=9&&wt(w)<=17&&lyn(w));
  part.append(lie(w,cap-wt(w)),n);terms++;
  string next;streampos p=input.tellg();
  if(!(input>>next)||next!=h){
   correction.append(paired(h,part.get()));
   groups++;part=High();
  }
  input.clear();input.seekg(p);
 }
 assert(groups==30&&terms==1755);
 cerr<<"Paired blocks "<<groups<<" with "<<terms<<" bracket factors\n";
 // Read the homogeneous weight-21 discrepancy on x,b from the degree-20 checker.
 // Substitute b -> tx - xt (t represents [y,x]).
 High target;
 int countTerms=0;
 while(cin>>w>>n){
  int k=count(w.begin(),w.end(),'b');assert(int(w.size())+2*k==cap);
  for(int i=0;i<(1<<k);i++){
   int j=0,sign=1;string a;
   for(char c:w){
    if(c=='x')a+='x';
    else{assert(c=='b');if((i>>j++)&1){a+="xt";sign=-sign;}else a+="tx";}
   }
   target.set(id.at(a),Wide(sign)*n);
  }
  countTerms++;
 }
 assert(countTerms==1144);
 const S diff=mul(inv(correction.get()),target.get());
 for(auto [i,v]:diff)if(v%5){cerr<<"not divisible at "<<words[i]<<" "<<v<<"\n";return 1;}
 cerr<<"All "<<words.size()<<" coefficients matched modulo five, checking integral correction\n";
 if(build){
  ofstream out("Root21.txt");
  High want,cur;
  for(auto [i,u]:diff)want.set(i,u/5);
  S t=want.get();cross(t,t,-2);
  for(auto [i,u]:flush())want.set(i,u);
  for(int i=1;i<int(words.size());i++)if(cur.r[i]!=want.r[i]){
   auto w=words[i];assert(lyn(w)&&W[i]>=9);
   Z n=narrow(Wide(want.r[i])-cur.r[i]);
   cur.append(lie(w,cap-W[i]),n);
   out<<w<<' '<<n<<"\n";
   assert(cur.r[i]==want.r[i]);
  }
 }
 ifstream last("Root21.txt");
 High d;int total=0;
 while(last>>w>>n){
  assert(wt(w)>=9&&wt(w)<=21&&lyn(w));
  d.append(lie(w,cap-wt(w)),n);total++;
 }
 correction.append(d.get(),5);
 assert(total==3292&&correction.r==target.r);
 cout<<"Last root factors "<<total<<". Total fifth powers "<<16+2*groups<<". All integral coefficients agree through weight 21.\n";
}
