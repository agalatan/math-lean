// Burnside-Mixed/CosetCover.cpp
// Right graph. T_a * i = (voltage) * T_b, T_a = pot[a] * T_parent[a].
#include <bits/stdc++.h>
using namespace std;
string flip(string s){reverse(s.begin(),s.end());for(char&c:s)c^=32;return s;}
vector<string> names{""};
unordered_map<string,int> tag{{"",0}};
vector<int> neg{0};
int name(string s){
 string w;
 for(char x:s){
  if(w.size()&&w.back()==(x^32))w.pop_back();
  else if(w.size()>=2 && w.back()==x&&w[w.size()-2]==x){
   w.pop_back();w.pop_back();w+=char(x^32);w+=char(x^32);
  }else w+=x;
 }
 if(auto i=tag.find(w);i!=tag.end())return i->second;
 int n=names.size();names.push_back(w);names.push_back(flip(w));tag[w]=n;tag[flip(w)]=n+1;neg.push_back(n+1);neg.push_back(n);
 return n;
}
int mul(int a,int b){if(!a)return b;if(!b)return a;if(a==neg[b])return 0;return name(names[a]+names[b]);}
int prod(int a,int b,int c){return mul(mul(a,b),c);}
set<int> loops;
void check(int z){
 if(!z||loops.count(z))return;
 loops.insert(z);
 string w=names[z],s=w;
 while(s.size()>1&&s.back()==(s[0]^32))s=s.substr(1,s.size()-2);
 bool ok=s.size()%5==0;
 for(int k=s.size()/5;k<s.size();k++)if(s[k]!=s[k-s.size()/5])ok=false;
 if(!ok){cerr<<"needs check: "<<w<<endl;exit(2);}
}
struct E {int b=0,v=0;};
struct Node {int p=0,z=0;E edge[4];};
vector<Node> a;
int merged=0;
int fresh(){int i=a.size();a.emplace_back();a.back().p=i;return i;}
int root(int u){
 if(a[u].p!=u){int p=a[u].p;int v=root(p);a[u].z=mul(a[u].z,a[p].z);a[u].p=v;}
 return a[u].p;
}
E step(int i,int g){
 assert(a[i].p==i);
 E &e=a[i].edge[g];if(!e.b)return e;
 int t=root(e.b);
 e.v=mul(e.v,a[e.b].z);e.b=t;return e;
}
void merge(int u,int z,int v){
 // T_u = z T_v
 vector<array<int,3>> pending{{u,z,v}};
 while(!pending.empty()){
  auto [b,w,c]=pending.back();pending.pop_back();
  int s=root(b),t=root(c);
  w=prod(neg[a[b].z],w,a[c].z);
  if(s==t){check(w);continue;}
  if(s<t){swap(s,t);w=neg[w];}
  a[s].p=t;a[s].z=w;merged++;
  for(int k=0;k<4;k++){
   auto e=a[s].edge[k];if(!e.b)continue;
   auto f=a[t].edge[k];int h=mul(neg[w],e.v);
   if(f.b)pending.push_back({f.b,mul(neg[f.v],h),e.b});
   else a[t].edge[k]={e.b,h};
  }
 }
}
void link(int u,int i,int v,int z){
 // T_u i = z T_v. Add the transition or force an equality.
 int b=root(u),c=root(v);z=prod(neg[a[u].z],z,a[v].z);u=b;v=c;
 auto e=step(u,i);
 if(e.b){merge(e.b,mul(neg[e.v],z),v);return;}
 auto f=step(v,i^1);
 if(f.b){merge(u,mul(z,f.v),f.b);return;}
 a[u].edge[i]={v,z};a[v].edge[i^1]={u,neg[z]};
}
using W=vector<int>;
W decode(string w){
 W v;for(char c:w)v.push_back(string("xXyY").find(c));return v;
}
W fifth(W w){W z;for(int i=0;i<5;i++)z.insert(z.end(),w.begin(),w.end());return z;}
void force(int base,const W &w,int z){
 // need T_base w = z T_base
 int i=0,j=w.size(),s=base,t=base,h=0,f=0;
 while(i<j){
  auto e=step(s,w[i]);if(!e.b)break;
  h=mul(h,e.v);s=e.b;i++;
 }
 if(i==j){merge(s,mul(neg[h],z),base);return;}
 while(i+1<j){
  auto e=step(t,w[j-1]^1);if(!e.b)break;
  f=mul(f,e.v);t=e.b;j--;
 }
 while(i+1<j){
  int b=fresh();link(s,w[i],b,0);s=b;i++;
 }
 link(s,w[i],t,prod(neg[h],z,f));
}
void repair(){
 for(;;){
  int m=merged;
  for(int i=1;i<a.size();i++)if(root(i)==i)for(int g:{0,2}){
   if(root(i)!=i)break;
   int t=i,h=0;
   for(int k=0;k<5;k++){
    auto e=step(t,g);if(!e.b){if(k==4)link(t,g,i,neg[h]);break;}
    t=e.b;h=mul(h,e.v);if(k==4)merge(i,h,t);
   }
  }
  if(m==merged)break;
 }
}
string p="YXyx",q=flip(p)+"X"+p+"x",c="XX"+q+"xx",d="XXX"+q+"xxx";
vector<W> all;
void gen(W &s,int k){
 if(s.size()){
  W t=s;reverse(t.begin(),t.end());for(int&v:t)v^=1;
  if(s<t)all.push_back(fifth(s));
 }
 if(!k)return;
 for(int i=0;i<4;i++){
  if(s.size()&&s.back()==(i^1))continue;
  if(s.size()>=2&&s.back()==i&&s[s.size()-2]==i)continue;
  s.push_back(i);gen(s,k-1);s.pop_back();
 }
}
int base;
vector<int> centers(int n,bool create){
 set<int>S{1,base};
 for(auto s:{string("x"),p,flip(p),flip(p)+"Y"+p+"y"}){int i=1,z=0;
 for(int x:decode(s)){auto e=step(i,x);assert(e.b);i=e.b;z=mul(z,e.v);S.insert(i);}
 assert(i==(s.size()>4?base:1));check(z);}
 for(auto s:{c,d,flip(c),flip(d)}){
  int i=base,z=0;
  for(int x:decode(s)){
   auto e=step(i,x);assert(e.b);i=e.b;z=mul(z,e.v);S.insert(i);
  }
  assert(i==base);check(mul(neg[name(s==c?"c":s==d?"d":s==flip(c)?"C":"D")],z));
 }
 vector<int> v(S.begin(),S.end());int first=0;
 vector<bool> seen(a.size());for(int b:v)seen[b]=true;
 for(int i=0;i<n;i++){
  int old=v.size();
  for(int j=first;j<old;j++)for(int x=0;x<4;x++){
   auto e=step(v[j],x);
   if(!e.b){assert(create);int t=fresh();seen.push_back(false);link(v[j],x,t,0);e=step(v[j],x);}
   if(!seen[e.b]){seen[e.b]=true;v.push_back(e.b);}
  }
  first=old;
 }
 return v;
}
int L,M;
int radius(int k){return max({0,(M-k)/2,(L-5*k)/2,k<=6?6:0});}
bool mixed(const W&w){return any_of(w.begin(),w.end(),[&](int i){return (i>>1)!=(w[0]>>1);});}
void verify(){
 long long checks=0;
 for(int k=2;k<=M;k++){
  auto v=centers(radius(k),false);
  long long cnt=0;
  for(const auto&w:all)if(w.size()==k*5&&mixed(w))for(int i:v){
   int j=i,h=0;
   for(int t:w){auto e=step(j,t);assert(e.b);j=e.b;h=mul(h,e.v);}
   assert(j==i);check(h);checks++;cnt++;
  }
  cout<<"replay "<<k<<" "<<radius(k)<<" "<<v.size()<<" "<<cnt<<endl;
 }
 for(int i=1;i<a.size();i++)if(root(i)==i)for(int x=0;x<4;x++){
  auto e=step(i,x);if(!e.b)continue;
  auto f=step(e.b,x^1);assert(f.b==i);check(mul(e.v,f.v));
  int j=i,h=0;
  for(int k=0;k<5;k++){
   auto b=step(j,x);
   if(!b.b){assert(k<4);break;}
   j=b.b;h=mul(h,b.v);if(k==4){assert(j==i);check(h);}
  }
 }
 cout<<"independent replay "<<checks<<" powers, "<<loops.size()<<" residuals"<<endl;
 for(int i:loops)cout<<names[i]<<" ";cout<<endl;
}
int main(int argc,char**argv){
 L=atoi(argv[1]);M=atoi(argv[2]);assert(M>=6&&5*M>=L);
 a.reserve(168000000);
 fresh();fresh();force(1,decode("x"),0);force(1,decode(p),0);repair();
 base=1;
 for(int x:decode(flip(p)+"Y"+p+"y")){
   auto e=step(base,x); if(!e.b){link(base,x,fresh(),0);e=step(base,x);}base=e.b;
 }
 force(base,decode(c),name("c"));force(root(base),decode(d),name("d"));repair();base=root(base);

 W s;gen(s,M);sort(all.begin(),all.end(),[](auto&x,auto&y){return x.size()<y.size()||(x.size()==y.size()&&x<y);});
 cout<<"half roots "<<all.size()<<endl;
 for(int d0=0;d0<=radius(2);d0++){
  base=root(base);auto v=centers(d0,true);
  for(auto&w:all)if(radius(w.size()/5)>=d0&&mixed(w))for(int j:v)force(root(j),w,0);
  repair();
  cout<<"radius "<<d0<<" initial "<<v.size()<<" nodes "<<a.size()-1<<" merges "<<merged<<" live "<<a.size()-1-merged<<" labels "<<names.size()<<" residuals "<<loops.size()<<endl;
  if(a.size()>120000000){cout<<"size limit"<<endl;return 3;}
 }
 base=root(base);verify();
}
