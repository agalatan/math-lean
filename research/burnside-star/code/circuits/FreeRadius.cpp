// research/burnside-star/code/circuits/FreeRadius.cpp
// codex-2127 · research only, tasks #189 and #195
// Test arbitrary exponent-five targets for all based roots through radius n.
#ifdef NDEBUG
#error Keep assertions enabled for this verifier.
#endif
#include <algorithm>
#include <array>
#include <set>
#include <cassert>
#include <cctype>
#include <ctime>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
#include <sys/resource.h>
using namespace std;

void stats() {
  rusage u{};
  getrusage(RUSAGE_SELF, &u);
  cerr << " cpu=" << float(clock()) / CLOCKS_PER_SEC
  << " ru_maxrss=" << u.ru_maxrss << "\n";
}

// Slot x is on center x/5 at phase x%5. Each occupied slot stores
// the opposite slot, and a union-find parent is the image of phase 0.
// Every center is born with slot zero. Most have exactly one other
// occupied slot. The negative tag encodes that slot or an overflow row.
struct Center{int first=-1,second=-1,tag=-1;};
using Row=array<int,4>;
vector<Center> nodes;
vector<Row> extra;
int rotate_slot(int x,int a){return x-x%5+(x+a)%5;}
int findr(int x){
  int &p=nodes[x/5].tag;
  if(p<0)return x;
  p=findr(p);
  return rotate_slot(p,x%5);
}
int get(int x){
  const auto &c=nodes[x/5];int j=x%5;
  if(!j)return c.first;
  if(c.tag>=-5)return j==-c.tag-1?c.second:-1;
  return extra[-c.tag-6][j-1];
}
void put(int x,int v){
  auto &c=nodes[x/5];int j=x%5;
  if(!j){c.first=v;return;}
  if(c.tag==-1||c.tag==-1-j){c.tag=-1-j;c.second=v;return;}
  if(c.tag>=-5){
    Row r{-1,-1,-1,-1};r[-c.tag-2]=c.second;
    c.tag=-6-int(extra.size());extra.push_back(r);
  }
  extra[-c.tag-6][j-1]=v;
}
void glue(int v,int w){
  vector<pair<int,int>> q={{v,w}};
  while(!q.empty()){
    auto [x,y]=q.back();
    q.pop_back();
    x=findr(x);y=findr(y);if(x==y)continue;
    if(x>y)swap(x,y);
    assert(x/5!=y/5);
    for(int j=0;j<5;j++){
      int t=rotate_slot(x,j),a=get(t),b=get(rotate_slot(y,j));
      if(a<0&&b>=0)put(t,b);else if(a>=0&&b>=0)q.emplace_back(a,b);
    }
    nodes[y/5].tag=rotate_slot(x,5-y%5);
  }
}
// Read w^k, compressing each run from one cyclic factor mod 5.
int type(char c){return tolower(c)=='b';}
template<class F> void letters(string const& w,int k,F f){
  int j=-1,len=0;
  while(k--)for(char c:w){
    int next=type(c);
    if(next!=j){
      if(len%5)f(j,len%5);
      j=next;
      len=0;
    }
    len+=islower(c)?1:4;
  }
  if(len%5)f(j,len%5);
}


// Follow existing paths from both ends before creating new centers.
void adjoin(string const& w,int k){
  int steps[110],len=0,first=-1;
  letters(w,k,[&](int j,int power){
    if(!len)first=j;
    if((first^(len&1))!=j){power=(power+steps[--len])%5;}
    if(power){assert(len<110);steps[len++]=power;}
  });
  assert(len<110);
  if(!len)return;
  int i=0,j=len-1;
  int l=5*first,r=5*(first^(j&1));
  for(;i<=j;i++){
    l=rotate_slot(l,steps[i]);int u=get(l);
    if(u<0)break;
    l=findr(u);
  }
  if(i>j){glue(l,get(r));return;}
  for(;j>i;j--){
    r=rotate_slot(r,5-steps[j]);int u=get(r);
    if(u<0)break;
    r=findr(u);
  }
  if(i==j){glue(l,r);return;}
  for(i++;i<j;i++){
    assert(nodes.size()<429000000);
    int t=5*int(nodes.size());nodes.emplace_back();put(t,l);put(l,t);
    l=t+steps[i];assert(get(l)<0);
  }
  assert(get(l)<0&&r!=l);
  if(get(r)>=0){glue(l,get(r));return;}
  put(l,r);put(r,l);
}

int chords=0;
unordered_map<int,int> cotree;
vector<bool> colors;
void index_edges(){
  vector<bool> visited(nodes.size()),done(nodes.size());colors.resize(nodes.size());
  vector<int> q;q.reserve(nodes.size());q.push_back(0);visited[0]=true;
  for(size_t i=0;i<q.size();i++){
    int x=q[i];
    for(int j=0;j<5;j++){
      int u=x*5+j,v=get(u);if(v<0)continue;
      v=findr(v);put(u,v);
      assert(v/5!=x&&findr(get(v))==u);
      if(!visited[v/5]){
        visited[v/5]=true;colors[v/5]=!colors[x];q.push_back(v/5);
      }else if(!done[v/5]){cotree[min(u,v)]=++chords;}
      assert(colors[v/5]!=colors[x]);
    }
    done[x]=true;
  }
  assert(get(0)==5&&get(5)==0);
  cerr<<"live="<<q.size()<<" stored="<<nodes.size()<<" overflow="<<extra.size()<<" chords="<<chords;stats();
}
// Recover the signed list of off-tree crossings in this loop.
// An edge is crossed only when changing cyclic factors.
void path(string const&w,int k,vector<int>&out){
  int cur[2]={0,5},last=-1;out.clear();
  int steps[110],len=0,first=-1;
  letters(w,k,[&](int j,int power){
    if(!len)first=j;
    if((first^(len&1))!=j){power=(power+steps[--len])%5;}
    if(power){assert(len<110);steps[len++]=power;}
  });
  assert(len<110);
  for(int step=0;step<len;step++){
    int j=first^(step&1),offset=steps[step];
    if(last>=0&&last!=j){
      int x=cur[last],y=cur[j];
      auto it=cotree.find(min(x,y));
      if(it!=cotree.end()){
        int v=x<y?it->second:-it->second;
        if(!out.empty()&&out.back()==-v)out.pop_back();else out.push_back(v);
      }
    }
    assert(int(colors[cur[j]/5])==j);
    last=j;
    int x=cur[j]=rotate_slot(cur[j],offset);
    int y=cur[1-j]=get(x);assert(y>=0);
  }
  assert(cur[0]==0&&cur[1]==5);
}

// C=Aba, L=abA, v_i=C^(-i) b^(-i) L b^(i-1) C^(i+1).
vector<string> marks;
string rep(string w,int n){string s;while(n-->0)s+=w;return s;}
void star(){
  for(int i=0;i<5;i++)marks.push_back(rep("ABa",i)+rep("B",i)+"abA"+(i==0?"B":rep("b",i-1))+rep("Aba",i+1));
}

// A geodesic may switch generators with either sign, or repeat its
// last letter if the current syllable still has length one.
// Keep one of each inverse pair. Do not divide by cyclic rotation.
template<class F>void for_roots(int n,F&f,string prefix="",bool repeat=false){
  if(!n) {
    string b=prefix;
    reverse(b.begin(),b.end());
    for(char& c:b)c^=32; // ASCII case swap
    assert(b!=prefix);
    if(prefix<b)f(prefix);
    return;
  }
  if(prefix.empty()){
    for(char c:string("abAB"))for_roots(n-1,f,string(1,c));
  }else{
    char x=prefix.back();
    if(!repeat)for_roots(n-1,f,prefix+x,true);
    for(char c:type(x)?string("aA"):string("bB"))for_roots(n-1,f,prefix+c);
  }
}
template<class F>void all(int n,F f){
  for(int i=0;i<5;i++)f(marks[i],1,i);
  auto proc=[&](string const&s){f(s,5,-1);};
  for(int j=1;j<=n;j++)for_roots(j,proc);
}

int main(int argc,char**argv){
  assert(argc==2);int n=stoi(argv[1]);star();
  assert(n>=5&&n<=16);
  nodes.reserve(n<=11?3000000:n==12?8000000:n==13?22000000:n==14?50000000:n==15?142000000:429000000);
  nodes.resize(2);put(0,5);put(5,0);
  int count=0;
  all(n,[&](auto&w,int k,int){
    adjoin(w,k);
    count++;
    if(n>=13&&count%1000000==0){cerr<<count<<" "<<nodes.size()<<" "<<extra.size();stats();}
  });
  cerr<<"n="<<n<<" loops="<<count<<" ";index_edges();
  vector<int> pathvals;
  vector<vector<int>> maps(chords+1);
  int elim=0;
  // Chord symbols have indices 1..chords. The next five symbols are the marks.
  // An empty vector denotes an unassigned chord, [0] an identity label.
  // Eliminate a chord whenever it occurs exactly once in the current equation.
  auto append=[](vector<int>&v,int a){if(!v.empty()&&v.back()==-a)v.pop_back();else v.push_back(a);};
  all(n,[&](auto &w,int k,int i){
    path(w,k,pathvals);
    vector<int> v;
    auto grow=[&](auto &go,int t)->void{
      if(abs(t)>chords||maps[abs(t)].empty())append(v,t);
      else if(t>0){for(int u:maps[t])if(u)go(go,u);}
      else{for(auto it=maps[-t].rbegin();it!=maps[-t].rend();++it)if(*it)go(go,-*it);}
    };
    for(int t:pathvals)grow(grow,t);
    if(i!=-1)append(v,-(chords+1+i));
    while(!v.empty()&&v.front()==-v.back()){v.erase(v.begin());v.pop_back();}
    if(v.empty())return;
    int pivot=0;
    for(int t:v)if(abs(t)<=chords&&abs(t)>abs(pivot)&&std::count(v.begin(),v.end(),t)+std::count(v.begin(),v.end(),-t)==1)pivot=t;
    if(!pivot)return;
    rotate(v.begin(),find(v.begin(),v.end(),pivot),v.end());v.erase(v.begin());
    if(pivot>0){reverse(v.begin(),v.end());for(int& x:v)x=-x;}
    if(v.empty())v.push_back(0);
    maps[abs(pivot)]=v;elim++;
  });
  assert(elim==chords);
  // Check all of the original equations directly, without trusting the
  // elimination procedure. Mark 5 is the inverse product of marks 1..4.
  set<vector<int>> roots;
  int powers=0,empty=0;
  all(n,[&](auto &w,int k,int i){
    path(w,k,pathvals);
    if(i!=-1)pathvals.push_back(-(chords+1+i));
    vector<int> v;
    auto grow=[&](auto &go,int t)->void{
      if(abs(t)>chords){
        int i=t>0?t-chords:t+chords;
        if(i==5)for(int j:{-4,-3,-2,-1})append(v,j);
        else if(i==-5)for(int j:{1,2,3,4})append(v,j);
        else append(v,i);
      }
      else if(t>0){for(int u:maps[t])if(u)go(go,u);}
      else{for(auto it=maps[-t].rbegin();it!=maps[-t].rend();++it)if(*it)go(go,-*it);}
    };
    for(int t:pathvals)grow(grow,t);
    while(!v.empty()&&v.front()==-v.back()){v.erase(v.begin());v.pop_back();}
    if(v.empty()){
      ++empty;
      return;
    }
    int L=v.size();
    if(L%5!=0||!equal(v.begin()+L/5,v.end(),v.begin())){
      cerr<<"Unresolved "<<w<<" :";
      for(int t:v)cerr<<" "<<t;
      cerr<<"\n";
      exit(1);
    }
    ++powers;
    v.resize(L/5);
    // Canonicalize the fifth root up to rotation and inversion for display.
    vector<int> best=v;
    for(int j=0;j<2;j++){
      for(size_t t=0;t<v.size();t++){
        rotate(v.begin(),v.begin()+1,v.end());
        best=min(best,v);
      }
      reverse(v.begin(),v.end());
      for(int &x:v)x=-x;
    }
    roots.insert(best);
  });
  assert(empty+powers==count);
  if(n==16) assert(count==11985241 && chords==11868793 && empty==11985188 && powers==53 && roots.size()==11);
  if(n==15) assert(count==4386905 && chords==4340535 && empty==4386875 && powers==30);
  cerr<<"empty="<<empty<<" powers="<<powers<<" roots="<<roots.size()<<"\n";
  for(const auto &root:roots){
    for(int x:root)cerr<<x<<" ";
    cerr<<"\n";
  }
  cerr<<"Verified arbitrary exponent-five target.";
  stats();
}
