// Independent bounded Fox search. c++ -std=c++17 -O3 -Wall -Wextra Fox.cpp -o fox
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
string inv(string w){reverse(w.begin(),w.end()); for(auto& c:w)c^=32; return w;}
string fifth(string w){return w+w+w+w+w;}
string canon(const string &w){
 int n=int(w.size()),i=0,j=1,k=0;string v=w+w;
 while(i<n&&j<n&&k<n){
   if(v[i+k]==v[j+k]){++k;continue;}
   if(v[i+k]>v[j+k]){i+=k+1;if(i<=j)i=j+1;}
   else {j+=k+1;if(j<=i)j=i+1;}
   k=0;
 }
 return v.substr(min(i,j),n);
}
string cyc(const string &w){
 string x;for(char c:w)if(!x.empty()&&x.back()==(c^32))x.pop_back();else x+=c;
 int l=0,r=int(x.size());while(l+1<r&&x[l]==(x[r-1]^32)){l++;r--;}
 return x.substr(l,r-l);
}
string mir(string s){for(auto &c:s)if((c|32)=='b') c^=32;return canon(s);}
struct Fox{
 vector<array<int,4>> step;
 vector<int> coeff;
 int id[128]={};
 explicit Fox(int d){
  id['a']=0;id['b']=1;id['A']=2;id['B']=3;
  vector<string> st(1,string(1<<(d+1),0));st[0][1]=1;
  unordered_map<string,int> code;code.emplace(st[0],0);step.emplace_back();
  for(int x=0;x<int(st.size());++x)for(int c=0;c<=1;++c){
   string t=st[x];
   for(int i=1;i<(1<<d);++i)t[2*i+c]=(st[x][i]+t[2*i+c])%5;
   auto r=code.emplace(t,int(st.size()));
   if(r.second){st.push_back(t);step.emplace_back();}
   int y=r.first->second;step[x][c]=y;step[y][c+2]=x;
  }
  assert(st.size()==(d==4?390625:3125));
  coeff.resize(2*st.size());
 }
 int norm(const string&w){
  int state=0,sum=0;int ks[1024];assert(w.size()<1024);int n=0;
  for(unsigned char c:w){
   int g=id[c],t=step[state][g],k=2*(g>=2?t:state)+(g&1);
   sum-=abs(coeff[k]);coeff[k]+=g>=2?-1:1;sum+=abs(coeff[k]);ks[n++]=k;state=t;
  }
  assert(state==0);while(n)coeff[ks[--n]]=0;return sum;
 }
};
const string J1="aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
const string J2="aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
const string Y1="AABAAbaaBaabb",Y2="AABAAbbaaBaab";
struct Record{
 int score,fox,par,pos;string w,r;
 bool operator<(const Record &b)const{return tie(score,w,par,pos,r)<tie(b.score,b.w,b.par,b.pos,b.r);}
};
void search(Fox &F,const string& name,string init,int width,int steps,int maxlen,bool heavy,int minpct,int alpha){
 init=canon(cyc(init));
 int best=F.norm(init),low=int(init.size());
 cout<<name<<" length="<<low<<" Fox="<<best<<" width="<<width<<" steps="<<steps<<" cap="<<maxlen<<" overlap="<<minpct<<"% alpha="<<alpha<<"/10\n"<<flush;
 unordered_map<string,int> seen;seen[init]=0;
 vector<Record> hist={{0,best,-1,0,init,""}};
 vector<int> batch={0};
 auto replay=[&](int i){
   vector<Record> rows;while(i>0){rows.push_back(hist[i]);i=hist[i].par;}reverse(rows.begin(),rows.end());
   string w=init;
   for(auto &a:rows){w=canon(cyc(fifth(inv(a.r))+w.substr(a.pos)+w.substr(0,a.pos)));assert(w==a.w);cout<<a.pos<<" "<<a.r<<" "<<w<<" "<<a.fox<<"\n";}
   return w;
 };
 bool mirror=mir(init)==canon(inv(init));
 for(int depth=1;depth<=steps&&!batch.empty();++depth){
  vector<Record> cand;
  for(int parent:batch){
   const string &w=hist[parent].w;
   int n=int(w.size());string ww=w+w;
   for(int i=0;i<n;++i)for(int p=1;p<=(heavy?16:5)&&p<=n;++p){
    if(ww[i]==(ww[i+p-1]^32))continue;
    int k=p;
    while(k<min(n,5*p)&&ww[i+k]==ww[i+k%p])++k;
    if(k*100<p*minpct)continue;
    // Rotate to the start of the entire matched interval, unless it fills the whole word.
    if(k<n&&k<5*p&&ww[i+n-1]==ww[i+p-1])continue;
    if(k<n&&k<5*p&&n+5*p-2*k>maxlen)continue;
    string s=ww.substr(i,p),v=cyc(inv(fifth(s))+ww.substr(i,n));
    if(int(v.size())>maxlen)continue;
    string u=canon(v);
    if(seen.count(u))continue;
    int fn=F.norm(u);
    cand.push_back({10*fn+alpha*int(u.size()),fn,parent,i,u,s});
   }
  }
  sort(cand.begin(),cand.end());batch.clear();
  for(auto &c:cand){
   int h=int(hist.size()); if(!seen.emplace(c.w,h).second)continue;
   hist.push_back(c);best=min(best,c.fox);low=min(low,int(c.w.size()));
   if(c.w.empty()){cout<<"EMPTY "<<name<<" depth="<<depth<<" visited="<<seen.size()<<"\n";assert(replay(h).empty());return;}
   if(mirror){
    auto f=seen.find(mir(c.w));
    if(f!=seen.end()){cout<<"MIRROR "<<name<<" depth="<<depth<<"\n";string a=replay(h);cout<<"Second path\n";string b=replay(f->second);assert(mir(a)==b);return;}
   }
   batch.push_back(h);if(int(batch.size())>=width)break;
  }
  if(depth<=2||depth%5==0||depth==steps)cout<<depth<<" selected="<<batch.size()<<" seen="<<seen.size()<<" min_length="<<low<<" min_Fox="<<best<<" front="<<(batch.empty()?0:hist[batch[0]].fox)<<"\n"<<flush;
 }
 cout<<"NO HIT "<<name<<" selected="<<seen.size()<<" min_length="<<low<<" min_Fox="<<best<<"\n"<<flush;
}
int main(int argc,char**argv){
 int width=argc>1?stoi(argv[1]):512;
 Fox F(4);
 string mode=argc>2 ? argv[2] : "control";
 if(mode=="control"){
  search(F,"J1",J1,width,32,50,true,200,6);
  search(F,"J2",J2,width,55,96,true,200,6);
  search(F,"R+","aba"+J2+"ABA"+fifth(inv(Y1)),width,55,130,false,200,5);
  search(F,"R-",inv("aaB")+J2+"aaB"+fifth(Y2),width,55,130,false,200,5);
  return 0;
 }
 if(mode=="direct"){
  search(F,"eplus","aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB",width,60,106,true,200,6);
  search(F,"eminus","aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB",width,60,106,true,200,6);
  return 0;
 }
 if(mode=="extended"){
  search(F,"J1",J1,width,32,50,true,200,6);
  search(F,"J2",J2,width,90,120,true,175,6);
  search(F,"R+","aba"+J2+"ABA"+fifth(inv(Y1)),width,90,150,false,175,5);
  search(F,"R-",inv("aaB")+J2+"aaB"+fifth(Y2),width,90,150,false,175,5);
  search(F,"eplus","aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB",width,90,120,true,175,6);
  search(F,"eminus","aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB",width,90,120,true,175,6);
  return 0;
 }
 if(mode=="near"){
  string name, word;
  int length, cyclic, count=0;
  while(cin >> name >> length >> cyclic >> word) {
   if(name=="D" || name=="adjacent" || name=="longtest"){
    search(F,name,word,width,50,710,true,200,6);
    ++count;
   }
  }
  return count==3 ? 0 : 1;
 }
 cerr << "expected control, direct, extended or near\n";
 return 1;
}
