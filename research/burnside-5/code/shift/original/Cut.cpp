// Burnside-Shift/Cut.cpp
// Read lines {bucket, marker word, ambient word}. The latter is reduced.
// A syllable is coded as 5 * factor + exponent (exponent 1 to 4).
#include <vector>
#include <cassert>
#include <string>
#include <iostream>
using namespace std;
struct Row{
  int id,len;
  vector<int> v;
  unsigned front=0,back=0;
};
int weight(int c){return min(c%5,5-c%5);}
int inverse(int c){return c/5*5+5-c%5;}
int add(int a,int b){return a/5*5+(a+b)%5;}
void append(int *s,int &n,int x){
  if(n && s[n-1]/5==x/5)x=add(s[--n],x);
  if(x%5)s[n++]=x;
}
int main(){
  ios::sync_with_stdio(false);
  vector<vector<Row>> bins(125);int tag,id=0;string w,u;
  while(cin>>tag>>w>>u){
    assert(tag>=0 && tag<125);
    if(u=="-")u="";
    assert(u.size()<256);
    int s[256],n=0;
    for(char ch:u)append(s,n,(ch=='y'||ch=='Y'?5:0)+(ch<'a'?4:1));
    Row r{id++,int(u.size()),{s,s+n}};
    int len=0;
    for(int x:r.v)len+=weight(x);
    assert(len==r.len);
    if(n>=8)for(int j=0;j<4;j++){
      r.front=10*r.front+s[j];r.back=10*r.back+s[n-j-1];
    }
    bins[tag].push_back(r);
  }
  long long pairs=0,hits=0;
  for(const auto& bin:bins)for(const auto& a:bin)for(const auto& b:bin){
    if(b.id>=a.id)break;
    pairs++;
    // At most three cancellations on each end, plus one merge on each,
    // lose at most 2*(3*4+3)=30. At least two syllables per side remain
    // before the merges, so the two boundary merges are independent.
    if(a.len+b.len>82 && a.front && b.front && a.front!=b.front && a.back!=b.back)continue;
    int s[512],l=0,n=a.v.size();
    copy(a.v.begin(),a.v.end(),s);
    for(auto i=b.v.rbegin();i!=b.v.rend();i++)append(s,n,inverse(*i));
    while(n-l>=2 && s[l]/5==s[n-1]/5){
      int t=add(s[l++],s[--n]);
      if(t%5){s[n++]=t;break;}
    }
    int len=0;
    for(;l<n;l++)len+=weight(s[l]);
    if(len<=52){cout<<a.id<<' '<<b.id<<' '<<len<<'\n';hits++;}
  }
  cerr<<id<<" differences, "<<pairs<<" comparisons, "<<hits<<" hits\n";
  assert(id==474777 && pairs==928489230 && hits==459552);
}
