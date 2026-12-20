// research/burnside-star/code/circuits/FreeRadius.cpp
// codex-2127 · research only, task #189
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
struct Center{int next[5]={-1,-1,-1,-1,-1},parent=-1;};
vector<Center> nodes;
int rotate_slot(int x,int a){return x-x%5+(x+a)%5;}
int findr(int x){
  int &p=nodes[x/5].parent;
  if(p<0)return x;
  p=findr(p);
  return rotate_slot(p,x%5);
}
int& linkslot(int x){return nodes[x/5].next[x%5];}

// Merge two slots, respecting cyclic order at every forced merge.
void glue(int v,int w){
  vector<pair<int,int>> q={{v,w}};
  while(!q.empty()){
    auto [x,y]=q.back();
    q.pop_back();
    x=findr(x);y=findr(y);if(x==y)continue;
    if(x>y)swap(x,y);
    assert(x/5!=y/5);
    nodes[y/5].parent=rotate_slot(x,5-y%5);
    for(int j=0;j<5;j++){
      auto &a=linkslot(rotate_slot(x,j));int b=linkslot(rotate_slot(y,j));
      if(a<0)a=b;else if(b>=0)q.emplace_back(a,b);
    }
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

// cur[0], cur[1] are the two slots on the edge currently marked.
void adjoin(string const& w,int k){
  int cur[2]={0,5};
  letters(w,k,[&](int j,int len){
    int x=cur[j]=rotate_slot(cur[j],len),y=linkslot(x);
    if(y<0){
      y=5*nodes.size();nodes.emplace_back();linkslot(y)=x;
    }
    cur[1-j]=linkslot(x)=findr(y);
  });
  glue(0,cur[0]);glue(5,cur[1]);assert(findr(0)==0&&findr(5)==5);
}

void compact(){
  // First finish all unions, then reuse the parent field of live centers as a relocation map.
  int k=0;
  for(auto &c:nodes)if(c.parent<0)for(int &x:c.next)if(x>=0)x=findr(x);
  for(auto &c:nodes)if(c.parent<0)c.parent=-1-5*(k++);
  int m=0;
  for(auto &c:nodes)if(c.parent<0) {
    for(int &x:c.next)if(x>=0)x=-1-nodes[x/5].parent+x%5;
  }
  for(auto &c:nodes)if(c.parent<0){c.parent=-1;nodes[m++]=c;}
  assert(k==m);nodes.resize(m);
}

// Select a breadth-first tree. The base edge is always the first tree edge.
// Store (2 * visit number + color) in the now unused parent field.
int chords=0;
unordered_map<int,int> cotree;
void index_edges(){
  compact();
  vector<int> q;q.reserve(nodes.size());q.push_back(0);
  nodes[0].parent=0;
  for(size_t i=0;i<q.size();i++){
    int x=q[i];
    for(int j=0;j<5;j++){
      int u=x*5+j,v=linkslot(u);if(v<0)continue;
      assert(v/5!=x&&linkslot(v)==u);
      if(nodes[v/5].parent<0){
        nodes[v/5].parent=2*int(q.size())+1-(nodes[x].parent&1);q.push_back(v/5);
      }else if(nodes[v/5].parent/2>int(i)){cotree[min(u,v)]=++chords;}
      assert((nodes[v/5].parent&1)!=(nodes[x].parent&1));
    }
  }
  assert(q.size()==nodes.size());assert(linkslot(0)==5&&linkslot(5)==0);
  cerr<<"centers="<<q.size()<<" chords="<<chords;stats();
}

// Recover the signed list of off-tree crossings in this loop.
// An edge is crossed only when changing cyclic factors.
void path(string const&w,int k,vector<int>&out){
  int cur[2]={0,5},last=-1;out.clear();
  letters(w,k,[&](int j,int len){
    if(last>=0&&last!=j){
      int x=cur[last],y=cur[j];
      auto it=cotree.find(min(x,y));
      if(it!=cotree.end()){
        int v=x<y?it->second:-it->second;
        if(!out.empty()&&out.back()==-v)out.pop_back();else out.push_back(v);
      }
    }
    assert((nodes[cur[j]/5].parent&1)==j);
    last=j;
    int x=cur[j]=rotate_slot(cur[j],len);
    int y=cur[1-j]=linkslot(x);assert(y>=0);
  });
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
  assert(n>=5&&n<=15);
  nodes.reserve(n<=11?3000000:n==12?8000000:n==13?22000000:n==14?50000000:142000000);
  nodes.resize(2);linkslot(0)=5;linkslot(5)=0;
  int count=0;
  all(n,[&](auto&w,int k,int){
    adjoin(w,k);
    count++;
    if(n>=13&&count%200000==0)compact();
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
  if(n==15) assert(count==4386905 && chords==4340535 && empty==4386875 && powers==30);
  cerr<<"empty="<<empty<<" powers="<<powers<<" roots="<<roots.size()<<"\n";
  for(const auto &root:roots){
    for(int x:root)cerr<<x<<" ";
    cerr<<"\n";
  }
  cerr<<"Verified arbitrary exponent-five target.";
  stats();
}
