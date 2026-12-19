// Burnside-Mixed/Diff.cpp
// Edges mean g*T_a = T_b*z where z is a word in c,d.
#include <bits/stdc++.h>
using namespace std;
string inv(string s){reverse(s.begin(),s.end());for(char&c:s)c^=32;return s;}
string red(const string& s){
 string w;
 for(char x:s){
  if(w.size()&&w.back()==(x^32))w.pop_back();
  else if(w.size()>=2 && w.back()==x&&w[w.size()-2]==x){
   w.pop_back();w.pop_back();w+=char(x^32);w+=char(x^32);
  }else w+=x;
 }
 return w;
}
struct E {int a,g,b;string z;};
struct D {int b;string z;};
vector<int>P;
vector<string>pot;
vector<E>L;
vector<vector<int>> adj;
vector<array<int,61>>pos;
set<string>words;
int root(int a){
 if(P[a]!=a){int b=P[a];P[a]=root(b);if(pot[b].size())pot[a]=red(pot[b]+pot[a]);}
 return P[a];
}
int fresh(){int i=P.size();P.push_back(i);pot.push_back("");return i;}
int merges=0;
void residual(string w){
 w=red(w);
 while(w.size()>1&&w.front()==(w.back()^32))w=w.substr(1,w.size()-2);
 if(w.empty())return;
 if(w.size()>2 && w.front()==w.back()){
  int k=w[0]==w[1]?2:1;
  w=red(w.substr(k)+w.substr(0,k));
 }
 string t=w;
 for(auto h:{w,inv(w)})for(int i=1;i<h.size();i++)t=min(t,h.substr(i)+h.substr(0,i));
 if(!t.empty()&&words.insert(t).second){
  bool power=t.size()%5==0;
  for(int j=t.size()/5;j<t.size();j++)if(t[j]!=t[j-t.size()/5])power=false;
  if(!power){cout<<"RETURN "<<t<<endl;int a=0,b=0,z=0;for(char c:t){int k=isupper(c)?4:1;if(tolower(c)=='c')a=(a+k)%5;else{b=(b+k)%5;z=(z+k*a)%5;}}assert(a==0&&b==0&&z==0);}
 }
}
// T_a = T_b * r.
void merge(int a,int b,string r){
 int i=root(a),j=root(b);
 r=red(pot[b]+r+inv(pot[a]));
 if(i==j){residual(r);return;}
 if(i<j){swap(i,j);r=inv(r);}
 P[i]=j;pot[i]=r;merges++;
}
void edge(int a,int g,int b,string z){L.push_back({a,g,b,z});L.push_back({b,-g,a,inv(z)});}
int get(int a,int g){return pos[a][g+30]-1;}
int passes=0;
void fold(){
 while(true){
  ++passes;int old=merges;
  pos.resize(P.size());adj.resize(P.size());
  for(int i=0;i<P.size();i++){pos[i].fill(0);adj[i].clear();}
  vector<E>newL;newL.reserve(L.size());
  for(const E&e:L){
   int a=root(e.a),b=root(e.b);
   string z=red(pot[e.b]+e.z+inv(pot[e.a]));
   int k=get(a,e.g);
   if(k<0){
    adj[a].push_back(e.g);
    newL.push_back({a,e.g,b,z});pos[a][e.g+30]=newL.size();
   }else{
    E&f=newL[k];
    merge(b,f.b,red(f.z+inv(z)));
   }
  }
  L.swap(newL);
  if(old==merges)break;
 }
 for(auto &e:L){int k=get(e.b,-e.g);assert(k>=0&&L[k].b==e.a);residual(L[k].z+e.z);}
}
long long tested,full,oned;
vector<int>w;
vector<E>add;
vector<pair<int,D>>force;
int currentN;
void test(int a,int k){
 int b=a;string z;
 for(int i=0;i<5*k-1;i++){
  int j=get(b,w[i%k]);if(j<0)return;
  auto &e=L[j];b=e.b;if(e.z.size())z=red(e.z+z);
 }
 int g=w.back(),j=get(b,g);
 if(j<0){
  oned++;
  if(currentN<0)return;
  add.push_back({b,g,a,inv(z)});
 }else{
  full++;auto &e=L[j];z=red(e.z+z);
  if(a!=e.b){
   if(currentN!=0&&force.size()<6){cout<<"force "<<a<<" "<<e.b<<" by";for(int u:w)cout<<" "<<u;cout<<" label "<<z<<endl;}
   force.push_back({a,{e.b,z}});
  }else if(z.size())residual(z);
 }
}
void explore(int a,int b,int k,int r){
 if(!r){
  if(k>1 && w[0]==-w.back())return;
  tested++;test(a,k);return;
 }
 for(int g:adj[b]){
  if(!w.empty()&&g==-w.back())continue;
  if(w.size()>=2&&w[w.size()-1]==g&&w[w.size()-2]==g)continue;
  w.push_back(g);explore(a,L[get(b,g)].b,k,r-1);w.pop_back();
 }
}
void run(int k,int mode){
 for(;;){
  currentN=mode;tested=full=oned=0;
  for(int a=0;a<P.size();a++)if(root(a)==a)for(int j=1;j<=k;j++)explore(a,a,j,j);
  cout<<"k="<<k<<" vertices "<<P.size()-merges<<" edges "<<L.size()<<" words "<<words.size()<<" roots "<<tested<<" complete "<<full<<" one "<<oned<<" force "<<force.size()<<" add "<<add.size()<<endl;
  if(force.empty()&&add.empty())break;
  for(auto &f:force)merge(f.first,f.second.b,f.second.z);
  for(auto &e:add)edge(e.a,e.g,e.b,e.z);
  force.clear();add.clear();fold();
 }
}
struct Node{ vector<pair<int,int>> nx;vector<int> tail;};
vector<Node>trie(1);
void insert(vector<int>w){
 int i=0;
 for(int k=0;k+1<w.size();k++){
  int j=0;
  for(auto [g,u]:trie[i].nx)if(g==w[k]){j=u;break;}
  if(j==0){j=trie.size();trie[i].nx.emplace_back(w[k],j);trie.push_back({});}
  i=j;
 }
 auto &t=trie[i].tail;
 if(find(t.begin(),t.end(),w.back())==t.end())t.push_back(w.back());
}
void build(){
 string line;
 ifstream in("norms.txt");
 while(getline(in,line)){
  istringstream s(line);int g;vector<int>v;
  while(s>>g)v.push_back(g);
  reverse(v.begin(),v.end()); // operate from right to left
  for(int j=0;j<2;j++){
   for(int k=0;k<v.size();k++){insert(v);rotate(v.begin(),v.begin()+1,v.end());}
   reverse(v.begin(),v.end());for(int&x:v)x=-x;
  }
 }
 int cnt=0;for(auto&r:trie)cnt+=r.tail.size();
 cout<<"trie "<<trie.size()<<" rels "<<cnt<<endl;
}
void follow(int a,int b,int i,const string &z){
 tested++;
 for(int g:trie[i].tail){
  int j=get(b,g);
  if(j<0){oned++;add.push_back({b,g,a,inv(z)});}
  else{
   full++;auto &e=L[j];
   if(e.b!=a)force.push_back({a,{e.b,red(e.z+z)}});
   else if(!e.z.empty()||!z.empty())residual(e.z+z);
  }
 }
 for(auto [g,h]:trie[i].nx){
  int j=get(b,g);if(j<0)continue;
  auto &e=L[j];
  if(e.z.empty())follow(a,e.b,h,z);
  else follow(a,e.b,h,red(e.z+z));
 }
}
void closeall(){
 for(;;){
  tested=full=oned=0;
  for(int a=0;a<P.size();a++)if(root(a)==a)follow(a,a,0,"");
  cout<<"norms vertices "<<P.size()-merges<<" edges "<<L.size()<<" words "<<words.size()<<" prefixes "<<tested<<" complete "<<full<<" one "<<oned<<" force "<<force.size()<<" add "<<add.size()<<endl;
  if(force.empty()&&add.empty())break;
  for(auto &f:force)merge(f.first,f.second.b,f.second.z);
  for(auto &e:add)edge(e.a,e.g,e.b,e.z);
  force.clear();add.clear();fold();
 }
}
int main(int argc,char**argv){
 int n,m;cin>>n>>m;
 for(int i=0;i<n;i++)fresh();
 for(int i=0;i<m;i++){
  int a,g,b;string z;cin>>a>>g>>b>>z;edge(a,g,b,z=="-"?"":z);
 }
 fold();run(2,-1);run(2,1);run(3,1);
 build();int k=atoi(argv[1]);
 for(;;){
  closeall();int n=L.size(),m=merges;run(k,1);
  if(n==L.size()&&m==merges)break;
 }
 for(auto &u:words){auto v=u.substr(0,u.size()/5);assert(!v.empty()&&u==v+v+v+v+v);cout<<u<<" ";}cout<<endl;
}
