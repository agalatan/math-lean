// codex-2f29, based-letter fold in C5*C5. Inspect a sequence of nested joins.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <string>
#include <vector>
#include <utility>
using namespace std;
using I = uint32_t;
struct Vertex { I p; array<I,4> a{}; };
deque<Vertex> g;
I add(){
  I i=g.size();
  assert(i<96000000);
  g.push_back({i,{}});
  return i;
}
I root(I i){
  while(g[i].p!=i){g[i].p=g[g[i].p].p;i=g[i].p;}
  return i;
}
I step(I i,int j){return root(g[root(i)].a[j]);}
size_t merg=0;
void join(I a,I b){
  vector<pair<I,I>> q;
  if(root(a)==root(b))return;
  q.push_back({a,b});
  while(!q.empty()){
    auto [l,r]=q.back(); q.pop_back();
    I u=root(l), v=root(r);
    if(u==v)continue;
    if(u>v)swap(u,v);
    ++merg;
    g[v].p=u;
    for(int k=0;k<4;k++){
      I i=step(u,k),j=root(g[v].a[k]);
      if(!i)g[u].a[k]=j;
      else if(j && i!=j)q.push_back({i,j});
    }
  }
}
bool checking=false;
I go(I u, int k){
  u=root(u);
  if(I t=step(u,k))return t;
  assert(!checking && u && !step(u,k^1));
  I v=u;
  for(int j=0;j<5;j++){
    I t=j==4?u:add();
    g[v].a[k]=t;g[t].a[k^1]=v;v=t;
  }
  return step(u,k);
}
vector<int> w;
size_t tested=0;
void words(int left,int last){
  if(left==0){
    ++tested;
    I t=1;
    for(int h=0;h<5;h++) for(int z:w)t=go(t,z);
    if(checking)assert(t==1);
    else join(t,1);
    return;
  }
  for(int k=0;k<4;k++){
    if((k>>1)==last)continue;
    w.push_back(k);
    words(left-1,k>>1);
    if(left>=2){
      w.push_back(k);
      words(left-2,k>>1);
      w.pop_back();
    }
    w.pop_back();
  }
}
string inv(string s){
 reverse(s.begin(),s.end());
 for(auto &c:s) c=(c>='a'?c-32:c+32);
 return s;
}
I endpoint(const string&s){
  I u=1;
  for(char c:s)u=go(u,c=='x'?0:c=='X'?1:c=='y'?2:3);
  return u;
}
struct Info {int64_t live,rank,x,y;};
Info get(){
 int64_t live=0,large=0,x=0,y=0;
 for(I u=1;u<g.size();u++)if(root(u)==u){
   ++live;
   for(int k:{0,2}){
     if(!step(u,k)){assert(!step(u,k^1));continue;}
     if(step(u,k)==u){(k==0?x:y)++;assert(step(u,k^1)==u);continue;}
     I t=u;
     for(int j=0;j<5;j++){
       I v=step(t,k);assert(v && step(v,k^1)==t);
       t=v;
     }
     assert(t==u); ++large;
   }
 }
 assert(size_t(live)+merg+1==g.size() && large%5==0);
 return {live,1+4*large/5-live,x,y};
}
string sub(const string&u,int i,int j){
  string a="x"+(i<=2?string(i,'y'):string(5-i,'Y')),b;
  for(int h=0;h<(j<=2?j:5-j);h++)b+=(j<=2?a:inv(a));
  b+="y";
  string r;
  for(char c:u){
    assert(c=='a'||c=='A'||c=='b'||c=='B');
    r+=c=='a'?a:c=='A'?inv(a):c=='b'?b:inv(b);
  }
  return r;
}
string bracket(string a,string b){return inv(a)+inv(b)+a+b;}
int main(int argc,char**argv){
 assert(argc==2); int n=stoi(argv[1]);assert(n>0&&n<=13);
 vector<string> p={"xy","xyx","xyyx"},q=p;
 for(int j=0;j<2;j++){
    auto a=p,b=q;
    for(int i=0;i<3;i++){
      p[i]=a[i]+b[(i+1)%3]+a[(i+2)%3];
      q[i]=b[(i+2)%3]+a[(i+1)%3]+b[i];
    }
 }
 vector<string> extra={p[1]+inv(p[0]),p[2]+inv(p[0]),p[0]+q[0],p[0]+q[1],p[0]+q[2]};
 add();add();
 for(int i=1;i<=n;i++) words(i,-1);
 checking=true;
 auto orig=tested;
 tested=0;
 for(int i=1;i<=n;i++) words(i,-1);
 assert(tested==orig);
 checking=false;
 cout<<"radius "<<n<<" roots "<<tested<<endl;
 auto a=get();
 cout<<"N "<<a.live<<" "<<a.rank<<" "<<a.x<<" "<<a.y<<endl;
 assert(!a.x&&!a.y);
 string rootword;
 vector<string> controls;
 while(cin>>rootword){
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){
        auto r=sub(rootword,i,j);
        controls.push_back(r+r+r+r+r);
        join(endpoint(controls.back()),1);
    }
 }
 assert(controls.size()==575);
 auto c=get();
 cout<<"controlled "<<c.live<<" "<<c.rank<<" "<<c.x<<" "<<c.y<<endl;
 assert(!c.x&&!c.y);
 const string j1="aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)assert(endpoint(sub(j1,i,j))==1);
 string h="b";
 for(char t:string("abbababbaaa"))h=bracket(h,string(1,t));
 vector<string> targets={
   "aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB",
   "aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB",
   "aabABABaBBabAbABababABBABaBabAABabbabAbbAB",
   "aBabABAAbAABAAbABabaBAbABabaaBaabaaBabABAb",
   "abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB",
   "BAbAABAAbABabaaBaabaBAbAABAbaBaabaaBabABAAbAABAbaBaaba",
   h,bracket("a",h),bracket("b",h)};

 for(size_t k=0;k<targets.size();k++)
   for(int i=0;i<5;i++)for(int j=0;j<((k==3||k==5)?1:5);j++)extra.push_back(sub(targets[k],i,j));
 for(auto &s:extra)join(endpoint(s),1);
 auto b=get();
 cout<<"added "<<extra.size()<<" live "<<b.live<<" rank "<<b.rank<<" delta "<<b.rank-c.rank<<" fixed "<<b.x<<" "<<b.y<<endl;
 assert(extra.size()==190 && !b.x&&!b.y && b.rank-c.rank==190);
 checking=true;
 for(auto &s:extra)assert(endpoint(s)==1);
 for(auto &s:controls)assert(endpoint(s)==1);
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)assert(endpoint(sub(j1,i,j))==1);
 tested=0;
 for(int i=1;i<=n;i++) words(i,-1);
 assert(tested==orig);
}
