#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using P=std::array<int,92>;
using W=vector<int>;
W h[92][92];
void put(int i,P&a){
 if(i>=68){ a[i]=(a[i]+1)%5; return; }
 int j=1;while(j<i&&!a[j])++j;
 if(j<i){
  --a[j];
  for(auto it=h[j][i].rbegin();it!=h[j][i].rend();++it)put(*it,a);
  put(i,a);put(j,a);return;
 }
 if(++a[i]==5){
  a[i]=0;for(auto it=h[i][i].rbegin();it!=h[i][i].rend();++it)put(*it,a);
 }
}
P nf(W w){
 P a{};for(auto it=w.rbegin();it!=w.rend();++it)put(*it,a);return a;
}
void putR(int i,P&a){
 if(i>=68){a[i]=(a[i]+1)%5;return;}
 if(i>=35){if(++a[i]==5){a[i]=0;for(int e:h[i][i])putR(e,a);}return;}
 if(i<=2)for(int j=35;j<68;j++)if(a[j])for(int d:h[i][j])a[d]=(a[d]+a[j])%5;
 int j=34;while(j>i&&!a[j])--j;
 int first=i+1;while(first<=j && (!a[first] || h[i][first].empty()))++first;
 if(first>j && (a[i]<4 || h[i][i].empty() || h[i][i][0]>=35)){
  if(++a[i]==5){a[i]=0;for(int e:h[i][i])putR(e,a);}return;
 }
 if(j>i){
  --a[j];
  P suffix{};
  for(int k=35;k<68;k++){suffix[k]=a[k];a[k]=0;}
  putR(i,a);putR(j,a);for(int h0:h[i][j])putR(h0,a);
  for(int k=35;k<68;k++){
   a[k]+=suffix[k];if(a[k]>=5){a[k]-=5;for(int e:h[k][k])putR(e,a);}
  }
 }else if(++a[i]==5){
  a[i]=0;for(int h0:h[i][i])putR(h0,a);
 }
}
P nfR(W w){
 P a{};for(int s:w)putR(s,a);return a;
}
W cat(W v,const W&w){v.insert(v.end(),w.begin(),w.end());return v;}
W swapw(int j,int i){assert(j>i);return cat({i,j},h[i][j]);}
W poww(int i){return h[i][i];}
int main(int argc,char**argv){
 assert(argc==3);
 ifstream input(argv[1]);int n;input>>n;assert(n==91);
 int i,j,k,t;
 while(input>>i>>j>>k){
  assert(0<i&&i<=j&&j<=n&&k>=1&&h[i][j].empty());
  int old=j;
  while(k--){
   input>>t;
   assert(t>j&&t<=n&&t>=old);
   old=t;h[i][j].push_back(t);
  }
  if(j>=35)assert(j<68&&(i<=2 || (i==j&&i<=36))&&old<=91&&h[i][j][0]>=68);
 }
 assert(input.eof());
 int checks=0;
 for(int i=1;i<=n;++i){
  auto u=poww(i);
  for(int m=1;m<=4;++m){
   assert(nf(cat(u,W(m,i)))==nf(cat(W(m,i),u)));checks++;
  }
  for(int j=i+1;j<=n;++j){
   auto v=poww(j),a=swapw(j,i);
   assert(nf(cat(v,{i}))==nf(cat(W(4,j),a)));checks++;
   assert(nf(cat({j},u))==nf(cat(a,W(4,i))));checks++;
   for(int k=j+1;k<=n;++k){
    assert(nf(cat(swapw(k,j),{i}))==nf(cat({k},a)));checks++;
   }
  }
 }
 cerr<<checks<<" critical pairs agree."<<endl;
 ifstream images(argv[2]);
 string word,z; P U{}; int roots=0;
 while(images>>word>>z){
  string u="bbbaabbbababbbaabbbababbaaabbababb",v="ababbaaabbababbbaabbbababbbaa";
  W w;
  string seq=word=="U"?u:word=="V"?v:word+word+word+word+word;
  for(char c:seq)w.push_back(c=='a'?1:2);
  auto a=nfR(w);string r;
  for(int i=35;i<=n;i++)r+=char(a[i]+'0');
  if(z!=r)cerr<<word<<" expected "<<z<<" got "<<r<<endl;
  assert(z==r);
  if(word=="U")U=a;
  else for(int i=1;i<=34;i++)assert(a[i]==(word=="V"?U[i]:0));
  roots++;
 }
assert(roots==129);cout<<"All 129 images verified"<<endl;
}
