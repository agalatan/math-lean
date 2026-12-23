// Test the exact BS26 radius under the additional finite control from #168.
// No assertion is disabled. A right action corresponds to the left action
// taking each generator to its inverse permutation.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <array>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
struct State { int up=-1; int out[2]={-1,-1}; };
vector<State> table;
int fresh(){
  assert(table.size()<300000000);table.emplace_back();return int(table.size())-1;
}
int root(int x){
  int &v=table[x].up;
  if(v<0)return x;
  return v=root(v);
}
void equate(int p,int q){
  vector<pair<int,int>> todo;
  todo.emplace_back(p,q);
  while(!todo.empty()){
     auto [a,b]=todo.back();todo.pop_back();a=root(a);b=root(b);
     if(a==b)continue;
     if(table[a].up>table[b].up)swap(a,b);
     table[a].up+=table[b].up;table[b].up=a;
     for(int s=0;s<2;s++){
       int i=table[a].out[s],j=table[b].out[s];
       if(i==-1)table[a].out[s]=j;
       else if(j!=-1)todo.emplace_back(i,j);
     }
  }
}
int walk(int p,const string&w,bool grow){
  p=root(p);
  for(char c:w){
    int s=c=='a'||c=='A'?0:1;
    assert(s==0||c=='u'||c=='U');
    if(table[p].out[s]<0){
       assert(grow);int q=p;
       for(int i=1;i<5;i++){int t=fresh();table[q].out[s]=t;q=t;}
       table[q].out[s]=p;
    }
    for(int k=0;k<(c>='a'?1:4);k++){assert(table[p].out[s]>=0);p=root(table[p].out[s]);}
  }
  return p;
}
void audit(){
  int n=0;
  for(int p=0;p<int(table.size());p++)if(p==root(p)){
    n++;
    for(int s=0;s<2;s++)if(table[p].out[s]<0)table[p].out[s]=p;
  }
  for(int p=0;p<int(table.size());p++)if(p==root(p)){
    assert(walk(p,"aaaaa",false)==p);assert(walk(p,"uuuuu",false)==p);
  }
  cout<<" points "<<n;
}
string inv(string s){reverse(s.begin(),s.end());for(char&c:s)c^=32;return s;}
string comm(string x,string y){return inv(x)+inv(y)+x+y;}
string cj(string x,string y){return inv(y)+x+y;}
const string z=cj("a","u"), E=comm("a",z),D=comm(E,cj(E,z));
// From BS27, with x=u and y=a. Same starting point for all tests.
string parse(string w){
 for(char& c:w){auto i=string("xyXY").find(c);assert(i<4);c="uaUA"[i];}return w;
}
const string W=parse("YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx");
const string J=parse("xxyXYXYxYYxyXyXYxyxyXYYXYxYxyXXYxyyxyXyyXY");
vector<string> tests(int k){
 vector<string> names=k==2?
 vector<string>{"yxyyxxyxy","XYX","yxyyXXyXXyxy","","yxyyx","yxyy",
    "XYXXYxYXX","XYXYXYYXX","yxyyxyxy","YXYX","yxyyXXyXXyxyX","yxyyxxyXX"}:
 vector<string>{"yxyyxxyxy","XYXYXYxy","yxyyx","XYXYXXyx","yxyyxxyXyx","yxyyxYX","XYXYXYYXyyxy",
    "yxyyXYxx","XYXYXYYX","XYXYXXyyx","yxYx","yxyyxxyxyx","yxyyXyx","yxyyXYxYx"};
 for(string& s:names){auto g=parse(s);s=comm(W,g+E+inv(g));}
 return names;
}
// Extract ordinary permutations without relying on the traversal used
// during construction. Check from right to left, using the inverse of
// each right generator, so evaluation agrees with Equiv.Perm in BS26.
struct Left {
 vector<array<int,4>> p;
 int point;
 Left(){
   vector<int> tag(table.size(),-1);
   int n=0;
   for(int i=0;i<int(table.size());i++)if(root(i)==i)tag[i]=n++;
   p.resize(n,{-1,-1,-1,-1});point=tag[root(0)];
   for(int i=0;i<int(table.size());i++)if(tag[i]>=0){
     for(int s=0;s<2;s++){
       int a=tag[i],b=tag[root(table[i].out[s])];assert(b>=0&&p[b][s]<0);
       p[a][s+2]=b;p[b][s]=a;
     }
   }
   for(int a=0;a<n;a++)for(int s=0;s<2;s++){
      assert(p[a][s]>=0&&p[p[a][s]][s+2]==a);
      int b=a;for(int k=0;k<5;k++)b=p[b][s];
      assert(b==a);
   }
 }
 int value(const string&w,int x)const{
    for(auto j=w.rbegin();j!=w.rend();++j){
       int c=(*j=='a'?0:*j=='u'?1:*j=='A'?2:3);x=p[x][c];
    }
    return x;
 }
 int check(int n,const string&w,const string&law,bool ctrl)const{
    int a=point;
    for(int i=0;i<5;i++)a=value(w,a);
    assert(a==point);
    int b=value(w,point);
    assert(value(law,b)==b);
    if(ctrl)assert(value(D,b)==b);
    if(!n)return 1;
    int count=1;
    for(char c:string("AUau"))if(w.empty()||c!=inv(w.substr(0,1))[0])
       count+=check(n-1,c+w,law,ctrl);
    return count;
 }
 bool moves(const string&s)const{return value(s,point)!=point;}
};
int total;
void run(int n,const string&w,const string&tw,bool control,bool grow){
  total++;
  auto loop=[&](int p,const string&s){
    int q=walk(p,s,grow);
    if(grow)equate(p,q);else assert(root(p)==q);
  };
  if(!w.empty())loop(0,w+w+w+w+w);
  int p=walk(0,w,grow);
  loop(p,tw);
  if(control)loop(p,D);
  if(!n)return;
  for(char c:string("auAU"))if(w.empty()||(w.back()^c)!=32)
    run(n-1,w+c,tw,control,grow);
}
int main(int argc,char**argv){
 assert(argc>=2);
 int limit=atoi(argv[1]);assert(0<=limit&&limit<=11);
 for(int k:{2,-2})for(bool control:{false,true}){
    string w=z+(k>0?"aa":"AA")+inv(cj("a","uu")),tw=comm("a",w);
    table.clear();fresh();equate(0,walk(0,"a",true));equate(0,walk(0,w,true));
    assert(W.size()==42&&J.size()==42);
    auto targets=tests(k);
    walk(0,E,true);walk(0,W,true);walk(0,J,true);
    for(auto&v:targets)walk(0,v,true);
    for(int n=0;n<=limit;n++){
      total=0;run(n,"",tw,control,true);
      if(n<limit&&walk(0,E,false)!=root(0))continue;
      int expected=total;
      cout<<"k "<<k<<" control "<<control<<" radius "<<n<<" words "<<total;
      audit();
      assert(walk(0,"a",false)==root(0)&&walk(0,w,false)==root(0));
      total=0;run(n,"",tw,control,false);assert(total==expected);
      Left P;
      assert(!P.moves("a")&&!P.moves(w));
      assert(P.check(n,"",tw,control)==total);
      assert(P.moves(E)&&P.moves(W)&&P.moves(J));
      int hits=0;
      for(auto&v:targets){assert(P.moves(v));hits+=(walk(0,v,false)!=root(0));}
      cout<<" E_moves "<<(walk(0,E,false)!=root(0))<<" W_moves "<<(walk(0,W,false)!=root(0))
          <<" J2_moves "<<(walk(0,J,false)!=root(0))<<" comm "<<hits<<"/"<<targets.size()<<endl;
      break;
    }
 }
}
