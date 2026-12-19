// codex-8e3d, #145. Shortest conjugators for the two signed orders in R.
// Input from tenWidth.mjs --matrix. See TEN.md.
#ifdef NDEBUG
#error Assertions required
#endif
#include <cstdint>
#include <string>
#include <vector>
#include <iostream>
#include <unordered_map>
#include <algorithm>
#include <cassert>
using namespace std;
string getv(){
  string v;cin>>v;
  assert(cin && v.size()==27);
  for(auto& x:v){assert('0'<=x && x<='4');x-='0';}
  return v;
}
// Group adjacent triples of input coordinates into 125-entry tables.
struct Mat {
 unsigned char t[9][125][27]={};
 unsigned char c[27]={};
 void load(bool bias){
  if(bias){auto v=getv();copy(v.begin(),v.end(),c);}
  for(auto &tbl:t){
    string a=getv(),b=getv(),d=getv();
    for(int i=0;i<125;i++)for(int j=0;j<27;j++)tbl[i][j]=(i%5*a[j]+i/5%5*b[j]+i/25*d[j])%5;
  }
 }
 string op(const string &x){
  const unsigned char *p[9];
  for(int j=0;j<9;j++)p[j]=t[j][x[3*j]+5*x[3*j+1]+25*x[3*j+2]];
  string out(27,' ');
  for(int i=0;i<27;i++)out[i]=(c[i]+p[0][i]+p[1][i]+p[2][i]+p[3][i]+p[4][i]+p[5][i]+p[6][i]+p[7][i]+p[8][i])%5;
  return out;
 }
};

// A full 27-digit base-5 key fits in 64 bits. Words of at most 14
// letters fit in 32 bits with a leading 1 and two bits per letter.
uint64_t encode(const string& s){
  uint64_t k=0;
  for(char c:s)k=5*k+c;
  return k;
}
string decode(uint64_t k){
  string v(27,0);
  for(int i=26;i>=0;i--,k/=5)v[i]=k%5;
  assert(k==0);return v;
}
string spelling(uint32_t w){
  string s;
  for(;w>1;w>>=2)s.push_back("aAbB"[w&3]);
  assert(w==1);reverse(s.begin(),s.end());return s;
}
int main(){
  auto start=encode(getv());
  Mat m[6];for(int i=0;i<6;i++)m[i].load(i>=4);
  string extra;assert(!(cin>>extra));
  unordered_map<uint64_t,uint32_t> words;
  words[start]=1;
  vector<uint64_t> q{start};
  int lo=0;
  for(int d=1;d<=14;d++){
    int hi=q.size();
    for(int i=lo;i<hi;i++){
      auto v=decode(q[i]);auto u=words.at(q[i]);
      for(unsigned j=0;j<4;j++){
        if(u>1 && (u&3)==(j^1))continue;
        auto w=encode(m[j].op(v));
        if(words.emplace(w,4*u+j).second)q.push_back(w);
      }
    }
    lo=hi;
    if(d<13)continue;
    int hits[2]={};
    for(auto key:q){
      auto v=decode(key);
      for(int j=0;j<2;j++){
        auto it=words.find(encode(m[4+j].op(v)));
        if(it==words.end())continue;
        hits[j]++;
        cout<<(j?"right":"left")<<" "<<spelling(it->second)<<" / "<<spelling(words.at(key))<<endl;
      }
    }
    cout<<"radius "<<d<<" orbit "<<q.size()<<" left "<<hits[0]<<" right "<<hits[1]<<endl;
    if(d==13)assert(!hits[0] && !hits[1] && q.size()==940496);
    if(d==14)assert(hits[0]==1 && hits[1]==4 && q.size()==2486803);
  }
}
