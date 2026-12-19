// Burnside-Orbits/Optimize.cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <cctype>
#include <utility>
#include <cstdint>
#include <map>
#include <string>
#include <vector>
#include <iostream>
#include <fstream>
#include <cstdlib>
using namespace std;
using P=vector<uint8_t>;
const int maxw=21;
vector<string> words;
vector<int> W, L, co, rows, zz;
map<string,int> id;
bool lyn(string w){
 for(int i=1;i<(int)w.size();i++)if(w>=w.substr(i))return false;
 return !w.empty();
}
void gen(string s,int k){
 if(k>maxw)return;
 words.push_back(s);
 gen(s+'t',k+2);gen(s+'x',k+1);
}
int wt(const string &w){return w.size()+count(w.begin(),w.end(),'t');}
struct Split{int l,r;};
vector<vector<Split>> spl;
int num(int w){return upper_bound(W.begin(),W.end(),w)-W.begin();}
P mul(const P&a,const P&b){
 P c(a.size());
 for(int i=0;i<int(c.size());i++){
  int n=0;
  for(auto [j,k]:spl[i])n+=a[j]*b[k];
  c[i]=n%5;
 }
 return c;
}
P inv(const P&a){
 P c(a.size());c[0]=1;
 for(int i=1;i<int(c.size());i++){
  int n=0;for(auto [j,k]:spl[i])if(j)n+=a[j]*c[k];
  c[i]=(5-n%5)%5;
 }
 return c;
}
map<string,P> cache;
P lie(const string&w){
 auto it=cache.find(w);if(it!=cache.end())return it->second;
 if(w.size()==1){P v(num(17));v[0]=v[id.at(w)]=1;return cache[w]=v;}
 for(int j=1;j<int(w.size());j++)if(lyn(w.substr(j))){
  P u=lie(w.substr(0,j)),v=lie(w.substr(j));
  return cache[w]=mul(inv(mul(v,u)),mul(u,v));
 }
 abort();
}
struct Part{int l,m,r;};
vector<vector<Part>> pieces;
vector<vector<Split>> tr;
void init(){
 gen("",0);
 sort(words.begin(),words.end(),[](auto &a,auto &b){return wt(a)==wt(b)?a<b:wt(a)<wt(b);});
 for(int j=0;j<int(words.size());j++){auto s=words[j];id[s]=j;W.push_back(wt(s));}
 for(int i=0;i<num(21);i++){
  auto &s=words[i];int n=s.size();
  if(W[i]>=13&&(lyn(s)||(n%5==0&&lyn(s.substr(0,n/5))&&s==s.substr(0,n/5)+s.substr(0,n/5)+s.substr(0,n/5)+s.substr(0,n/5)+s.substr(0,n/5))))rows.push_back(i);
  if(W[i]>=9&&W[i]<=17&&lyn(s))zz.push_back(i);
  if(W[i]<=17){
   spl.push_back({});
   for(int j=0;j<=n;j++)spl.back().push_back({id.at(s.substr(0,j)),id.at(s.substr(j))});
  }
 }
 for(int i:rows){
  auto &s=words[i];int n=s.size();
  pieces.push_back({});
  for(int j=0;j<n;j++)for(int k=j+1;k<=n;k++){
   int m=id.at(s.substr(j,k-j));
   if(W[m]>=9&&W[m]+4<=W[i])pieces.back().push_back({id.at(s.substr(0,j)),m,id.at(s.substr(k))});
  }
 }
 tr.resize(num(17));
 for(int i=0;i<int(zz.size());i++){
  auto v=lie(words[zz[i]]);
  for(int j=num(8);j<int(v.size());j++)if(v[j])tr[j].push_back({i,v[j]});
 }
 cerr<<"rows "<<rows.size()<<" perturbations "<<zz.size()<<"\n";
}
vector<P> columns(string h){
 int n=num(12);
 P g(n);g[0]=1;
 for(auto c:h){
  P x(n);x[0]=x[id.at(string(1,tolower(c)))]=1;
  g=mul(g,isupper(c)?inv(x):x);
 }
 vector<P> a(6),b(6);
 a[0]=P(n);a[0][0]=1;
 for(int i=1;i<=5;i++){a[i]=mul(a[i-1],g);b[i]=inv(a[i]);}
 vector<P> cols(zz.size(),P(rows.size()));
 for(int j=0;j<int(rows.size());j++){
  for(auto [l,m,r]:pieces[j]){
   int s=0;for(int k=1;k<=5;k++)s+=a[k][l]*b[k][r];
   s=2*s%5;
   if(s)for(auto [i,z]:tr[m])cols[i][j]=(cols[i][j]+s*z)%5;
  }
 }
 return cols;
}
struct Pick{int j;int k;};
struct Cert{string h,w;vector<Pick> back;int inv;};
vector<array<P,5>> basis;
vector<Cert> history;
int eliminate(P&v,vector<Pick>&back){
 for(int i=0;i<int(v.size());i++)if(v[i]){
  int p=5-v[i];
  const auto &r=basis[i][p];
  if(r.empty())return i;
  back.push_back({i,p});
  auto *src=r.data(); auto *dst=v.data();
  for(int j=i;j<int(v.size());j++){
   unsigned char x=dst[j]+src[j];
   dst[j]=x>=5?x-5:x;
  }
 }
 return -1;
}
int main(int argc,char**argv){
 init();
 basis.resize(rows.size());history.resize(rows.size());
 ifstream f("Goal.txt");
 string w;int k;
 map<string,int> coeff;
 while(f>>w>>k)coeff[w]=(k%5+5)%5;
 assert(!coeff.empty());
 P goal;for(int i:rows)goal.push_back(coeff[words[i]]);
 int rank=0;
 vector<int> seq;
 string h;
 while(cin>>h){
  auto u=columns(h);
  for(int i=zz.size()-1;i>=0;i--){
   auto &v=u[i];
   vector<Pick> back;
   int t=eliminate(v,back);
   if(t<0)continue;
   int a=vector<int>{0,1,3,2,4}[v[t]];
   seq.push_back(t);rank++;
   for(int j=1;j<=4;j++){
    P z(rows.size());for(int s=t;s<int(rows.size());s++)z[s]=j*a*v[s]%5;
    basis[t][j]=std::move(z);
   }
   history[t]={h,words[zz[i]],std::move(back),a};
  }
  auto g=goal;vector<Pick> piv;
  int i=eliminate(g,piv);
  cerr<<h<<" rank "<<rank<<" first residue "<<i<<"\n";
  if(i>=0)continue;
  vector<int> e(rows.size());
  for(auto [j,k]:piv)e[j]=5-k;
  reverse(seq.begin(),seq.end());
  for(int j:seq){
   auto &p=history[j];int z=e[j]*p.inv%5;
   if(z){cout<<p.h<<" "<<p.w<<" "<<(z>2?z-5:z)<<"\n";
    for(auto [l,k]:p.back)e[l]=(e[l]+z*k)%5;
   }
  }
  return 0;
 }
 return 1;
}
