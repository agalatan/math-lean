#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <queue>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
vector<string> roots;
string j2="214444131141441111434414113412114244";
string jone="111141441411434412113421424413114444";
char mult_[5][5];
int inv_[5]={0,1,3,2,4};
string canon(string s){
 if(s.empty())return s;
 int n=s.size();string best(n,'5');
 for(int k=0;k<2;k++){
  auto d=s+s;
  for(int i=0;i<n;++i){
   const char *u=mult_[inv_[d[i]-48]], *v=mult_[inv_[d[i+1]-48]];bool better=false;
   for(int j=0;j<n;j++){
    char c=(j%2?v:u)[d[i+j]-48];
    if(!better&&c>best[j])break;
    if(c<best[j])better=true;
    best[j]=c;
   }
  }
  reverse(s.begin(),s.end());
 }
 return best;
}
void append(string &z,int &start,int letter,int p){
 if(!z.empty()&& ((start+int(z.size())-1)%2)==letter){
  p=(p+z.back()-48)%5;
  z.pop_back();
 }
 if(p==0)return;
 if(z.empty())start=letter;
 z+=char(p+48);
}
string cyclic(string s){
 int i=0,n=s.size();
 while(n-2*i>1&&(n%2)){
  int sum=(s[i]+s[n-1-i]-96)%5;
  if(sum){s[i]=48+sum;return s.substr(i,n-2*i-1);}
  ++i;
 }
 if(n-2*i==1)return string(4,'0');
 return s.substr(i,n-2*i);
}
string shear(string s,int first,int k,int power){
 string z;int t=0;
 for(int i=0;i<(int)s.size();++i){
  if(i%2!=first){append(z,t,i%2,s[i]-48);continue;}
  int p=(s[i]-48)*power%5;
  if(p<=2)for(int j=0;j<p;j++){append(z,t,first,1);append(z,t,1-first,k);}
  else for(int j=0;j<5-p;j++){append(z,t,1-first,5-k);append(z,t,first,4);}
 }
 return cyclic(z);
}
struct Node{int from,i,m,k;string w;};
vector<Node> rec;
unordered_map<string,int> visited;
int cap,limit;
priority_queue<pair<int,int>> q;
int weight(string s){
 int a=0,b=0,n=s.size();
 for(int i=0;i<n;i++)if(s[i]=='2'||s[i]=='3') ++(i%2?a:b);
 return n+min(a,n/2-a)+min(b,n/2-b);
}
void trace(int k){
 vector<int> p;
 while(k>=0){p.push_back(k);k=rec[k].from;}
 reverse(p.begin(),p.end());
 for(auto i:p){auto x=rec[i];if(x.from==-1)cout<<"root "<<roots[x.m]<<endl;cout<<x.i<<" "<<x.m<<" "<<x.k<<" "<<x.w<<endl;}
}
int best=36;
int style=0;
void insert(string v,int p,int i,int m,int k){
 if(v.size()>cap)return;
 assert(v.empty()||v[0]!='0');
 assert(v.size()%2==0);
 auto c=canon(v);
 if(!visited.emplace(c,rec.size()).second)return;
 int t=rec.size();rec.push_back({p,i,m,k,c});
 if(int(v.size())<best||weight(c)<42||c==jone){
  cout<<"new "<<v.size()<<" after "<<rec.size()<<endl;trace(t);best=v.size();if(best==0||c==jone)exit(0);
 }
 int score=style==1?weight(c):int(v.size())*3+weight(c);
 q.push({-score,t});
}
void nbr(string s,int idx){
 int n=s.size();string d=s+s;
 for(int m=2;2*m<=n;m+=2){
  int threshold=max(m,(5*m+n-cap-2+1)/2);
  if(style<=2)threshold=max(threshold,2*m);
  for(int i=0;i<n;i++){

   if(d[i]!=d[i+m]&&threshold>m)continue;
   int t=m;while(t<min(n,5*m)&&d[i+t]==d[i+t-m])t++;
   if(t<threshold)continue;
   int a=0;string v;
   for(int j=5*m-1;j>=t;j--)append(v,a,j%2,5-(d[i+j%m]-48));
   for(int j=t;j<n;j++)append(v,a,j%2,d[i+j]-48);
   insert(cyclic(v),idx,i,m,t);
  }
 }
 for(int f:{0,1})for(int k=1;k<=4;k++)for(int r=1;r<=4;r++){
  insert(shear(s,f,k,r),idx,f,-r,k);
 }
}
#include <map>
using I=uint64_t;
struct Start{string w,r;I count;};
vector<Start> u,t;
int ucount=0,bound=8;
void put(string&v,int c){
 if(!v.empty() && (c-1)/4==(v.back()-1)/4){
  int w=((c-1)%4+(v.back()-1)%4+2)%5;
  v.pop_back();if(w)v.push_back(w+4*((c-1)/4));
 }else v.push_back(c);
}
string minus_(string x){
 reverse(x.begin(),x.end());for(char& v:x)v=5+8*((v-1)/4)-v;return x;
}
void enumerate(string r,unordered_map<string,int>&index){
 if(!r.empty()){
  ucount++;
  string s;for(int k=0;k<5;k++)for(char c:r)put(s,((c|32)=='b'?4:0)+(c>='a'?1:4));
  auto [it,ok]=index.emplace(s,(int)u.size());
  if(ok)u.push_back({s,r,1});else u[it->second].count++;
 }
 if(r.size()==bound)return;
 for(char c:string("aAbB"))if(r.empty()||c!=(r.back()^32))enumerate(r+c,index);
}
I tested=0,pass=0,passesraw=0;
void test(int a,int b){
 tested++;
 auto &x=u[a].w;auto&y=t[b].w;
 int l=0,r=0,n=x.size(),m=y.size();
 while(l<min(n,m)&&x[l]==y[l])l++;
 while(r<min(n,m)-l&&x[n-1-r]==y[m-1-r])r++;
 if(l+r<min(n,m)&&m+n-2*l-2*r-2>cap)return;
 string d;
 for(int i=l;i<n-r;i++)put(d,x[i]);
 for(int i=m-r-1;i>=l;i--)put(d,5+8*((y[i]-1)/4)-y[i]);
 for(auto&c:d)c=(c-1)%4+49;
 auto v=cyclic(d);
 if(v.size()>cap)return;
 pass++;passesraw+=u[a].count*t[b].count;
 auto n0=rec.size();
 roots.push_back(u[a].r+" "+t[b].r);
 insert(v,-1,-1,int(roots.size()-1),0);
 if(rec.size()==n0)roots.pop_back();
}
const int M=100;
int main(int argc,char**argv){
 cap=atoi(argv[1]);limit=atoi(argv[2]);style=0;
 if(argc>3)bound=atoi(argv[3]);assert(bound<=12);
 for(int i=1;i<=4;++i)for(int j=1;j<=4;++j)mult_[i][j]=48+i*j%5;
 {unordered_map<string,int> index;enumerate("",index);}
 vector<int> left[M],right[M];
 for(int i=0;i<u.size();i++){
    auto&v=u[i];
    string z=v.w;
    for(int j=0;j<j2.size();j++)put(z,j2[j]-48+4*(j%2));
    left[v.w.size()].push_back(i);
    int l=0,r=(int)z.size();
    while((r-l)%2){
       int a=z[l],b=z[r-1],m=((a-1)%4+(b-1)%4+2)%5;
       if(m){z[l]=m+4*((a-1)/4);r--;break;}
       l++;r--;
    }
    z=z.substr(l,r-l);
    assert(z.size()>=2);
    if(argc>4&&z.size()>atoi(argv[4]))continue;
    int n=z.size();
    auto add_=[&](string d,string label){
      int idx=t.size();
      t.push_back({minus_(d),v.r+" "+label,v.count});
      right[d.size()].push_back(idx);
    };
    for(int j=0;j<n;j++){
      add_(z,to_string(j));
      int a=z[0],x=(a-1)%4+1,f=a-x;
      if(x==2||x==3){
        string d=z;
        d[0]=f+(x==2?1:4);
        d+=d[0];
        add_(d,to_string(j)+"+");
      }
      rotate(z.begin(),z.begin()+1,z.end());
    }
 }
 cout<<"second "<<t.size()<<endl;
 cout<<"Input "<<ucount<<" distinct "<<u.size()<<endl;
 for(int edge:{0,1}){
  auto cmp=[&](const string&x,const string&y,int k){
   if(!edge)return x.compare(0,k,y,0,k);
   int ii=int(x.size())-1,jj=int(y.size())-1;
   while(k--){int d=x[ii--]-y[jj--];if(d)return d;}
   return 0;
  };
  for(int n=0;n<M;n++){
   sort(left[n].begin(),left[n].end(),[&](int a,int b){return cmp(u[a].w,u[b].w,n)<0;});
   sort(right[n].begin(),right[n].end(),[&](int a,int b){return cmp(t[a].w,t[b].w,n)<0;});
  }
  for(int n=0;n<M;n++){
   auto&a=left[n];if(a.empty())continue;
   for(int m=0;m<M;m++){
    auto&b=right[m];if(b.empty())continue;
    int k=min({n,m,max(0,(n+m-cap-1)/2)});
    int need=edge?(k/2+1):(k+1)/2;
    if(need>min(n,m))continue;
    int i=0,j=0;
    while(i<a.size()&&j<b.size()){
      auto &x=u[a[i]].w;auto&y=t[b[j]].w;
      int diff=cmp(x,y,need);
      if(diff<0){i++;continue;}if(diff>0){j++;continue;}
      int ii=i+1,jj=j+1;
      while(ii<a.size()&&!cmp(x,u[a[ii]].w,need))ii++;
      while(jj<b.size()&&!cmp(y,t[b[jj]].w,need))jj++;
      for(int p=i;p<ii;p++)for(int q0=j;q0<jj;q0++){
        if(edge&&!u[a[p]].w.compare(0,(k+1)/2,t[b[q0]].w,0,(k+1)/2))continue;
        test(a[p],b[q0]);
      }
      i=ii;j=jj;
    }
   }
   cout<<"seam "<<edge<<" n "<<n<<" candidates "<<tested<<" hits "<<pass<<" classes "<<rec.size()<<endl;
  }
 }
 cout<<"initial "<<tested<<" "<<pass<<" "<<passesraw<<" "<<rec.size()<<endl;
 vector<Start>().swap(u);vector<Start>().swap(t);
 int n=0;
 while(!q.empty()){
  auto t=q.top();q.pop();
  nbr(rec[t.second].w,t.second);
  if(++n%100000==0)cout<<"progress "<<n<<" "<<rec.size()<<" "<<rec[t.second].w.size()<<endl;
  if(rec.size()>=limit)break;
 }
 int hist[101]={},hs[101]={};for(const auto& a:rec){hist[weight(a.w)]++;hs[a.w.size()]++;}for(int i=1;i<=100;i++)if(hist[i]||hs[i])cout<<i<<" "<<hist[i]<<" "<<hs[i]<<endl;cout<<"end "<<n<<" "<<rec.size()<<" "<<q.size()<<endl;
}
