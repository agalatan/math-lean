// research/burnside-factors/PartnerReturns.cpp
// codex-2127 (#646). Exact pointed folds for conditional short return exclusions.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>

#include <iostream>

#include <string>
#include <vector>
using namespace std;

struct Vertex { int par; array<int,2> edge; int mark; };
struct Graph {
  vector<Vertex> t;
  vector<pair<int,int>> eq;
  bool bad=false;
  int add(int mark=-1) {
    int k=int(t.size());
    t.push_back({k,{-1,-1},mark});
    return k;
  }
  int root(int v) {
    while(v!=t[v].par) { t[v].par=t[t[v].par].par; v=t[v].par; }
    return v;
  }
  int step(int v, int c, int k) {
    v=root(v);
    k=(k%5+5)%5;
    if(!k) return v;
    if(t[v].edge[c]==-1) {
      int u=v;
      for(int i=1;i<5;i++) {
        int w=add(); t[u].edge[c]=w; u=w;
      }
      t[u].edge[c]=v;
    }
    for(int i=0;i<k;i++) v=root(t[v].edge[c]);
    return v;
  }
  void link(int a,int b) {eq.emplace_back(a,b);}
  void fold() {
    while(!eq.empty() && !bad) {
      auto [s,u]=eq.back();eq.pop_back();
      int a=root(s),b=root(u);if(a==b)continue;if(a>b)swap(a,b);
      if(t[a].mark>=0 && t[b].mark>=0 && t[a].mark!=t[b].mark) {bad=true;return;}
      if(t[a].mark<0)t[a].mark=t[b].mark;
      t[b].par=a;
      for(int c=0;c<2;c++)if(t[b].edge[c]>=0) {
        if(t[a].edge[c]<0)t[a].edge[c]=t[b].edge[c];
        else link(t[a].edge[c],t[b].edge[c]);
      }
      if(t[a].edge[1]>=0 && root(t[a].edge[1])==a) link(0,a);
    }
  }
  explicit Graph(bool ball) {
    add(ball?0:-1);t[0].edge[1]=0;
    step(0,0,1);
    if(ball) {
      int next=1;
      vector<int> prev{0};
      for(int d=0;d<4;d++) {
        vector<int> now;
        for(int p:prev)for(int e=1;e<=4;e++) {
          int q=step(p,d%2,e);
          assert(t[q].mark<0);t[q].mark=next++;
          now.push_back(q);
        }
        prev.swap(now);
      }
      assert(next==341);
    }
  }
  void end(int u) { link(0,u);fold(); if(!bad && step(0,0,1)==0)bad=true; }
};
int dig(uint32_t n,int j){return 1+int((n>>(2*j))&3u);}
int ipow4(int n){return 1<<(2*n);}
struct Syllable {int c,e;};
using Word=vector<Syllable>;
Word word(int n,uint32_t k) {
  Word w;for(int j=0;j<n;j++)w.push_back({j%2,dig(k,j)});return w;
}
Word pattern(int xs,uint32_t k) {
  Word w{{0,1},{1,1}};
  for(int j=0;j<2*xs-3;j++)w.push_back({j%2,dig(k,j)});
  return w;
}
int walk(Graph& g,int p,const Word& w) {
  for(auto [c,e]:w)p=g.step(p,c,e);
  return p;
}
void power_loops(Graph& g,int maxlen,int depth) {
  vector<int> starts{0},prev{0};
  for(int d=0;d<depth;d++) {
    vector<int> now;
    for(int p:prev)for(int e=1;e<=4;e++) {
      int q=g.step(p,d%2,e);now.push_back(q);starts.push_back(q);
    }
    prev.swap(now);
  }
  for(int start:starts)for(int n=1;n<=maxlen;n++)
    for(int color=0;color<=1;color++)for(int k=0;k<ipow4(n);k++) {
      if(start==0 && color==1)continue;
      auto w=word(n,k);for(auto& z:w)z.c^=color;
      int p=start;
      for(int j=0;j<5;j++)p=walk(g,p,w);
      g.link(start,p);g.fold();assert(!g.bad);
      assert(g.step(0,0,1)!=0);
    }
}
void substitute(Graph& g,const Word& w,const Word& X,int j,int flip) {
  int p=0,xi=0;
  for(auto [c,e]:w) {
    if(c==1)p=g.step(p,1,e*j);
    else {
      bool neg=xi++==flip;
      for(int r=0;r<(neg?5-e:e);r++) {
        if(!neg)p=walk(g,p,X);
        else for(auto it=X.rbegin();it!=X.rend();it++)p=g.step(p,it->c,-it->e);
      }
    }
  }
  g.end(p);
}
// Labels of every alternating path starting in x, through five syllables.
struct Label { Word w; int v; };
vector<Label> add_labels(Graph& g,int depth) {
  vector<Label> labels{{{},0}};
  size_t lo=0,hi=1;
  for(int d=0;d<depth;d++) {
    for(size_t i=lo;i<hi;i++)for(int e=1;e<=4;e++) {
      Word w=labels[i].w;w.push_back({d%2,e});
      int v=g.step(labels[i].v,d%2,e);
      labels.push_back({w,v});
    }
    lo=hi;hi=labels.size();
  }
  return labels;
}
void append(Word& w,Syllable z) {
  z.e=(z.e%5+5)%5;if(!z.e)return;
  if(!w.empty()&&w.back().c==z.c) {
    w.back().e=(w.back().e+z.e)%5;
    if(!w.back().e)w.pop_back();
  } else w.push_back(z);
}
// -1: no x syllable; -2: at most 4 x syllables; else normalized index.
int difference(const Word& a,const Word& b) {
  Word w=a;
  for(auto it=b.rbegin();it!=b.rend();it++)append(w,{it->c,-it->e});
  if(!w.empty()&&w.back().c)w.pop_back();
  if(!w.empty()&&w.front().c)w.erase(w.begin());
  if(w.empty())return -1;
  if(w.size()<9)return -2;
  assert(w.size()==9);
  int inv[5]={0,1,3,2,4},numeric=0;
  for(size_t j=2;j<w.size();j++)
    numeric|=((w[j].e*inv[w[j%2].e])%5-1)<<(2*(j-2));
  return numeric;
}
// Every identified pair of labels forces an extra short return.
bool consequences(Graph& g,const vector<Label>& labels,
                  const vector<bool>& excluded,vector<int>& next) {
  vector<int> head(g.t.size(),-1),prev(labels.size(),-1);
  for(size_t i=0;i<labels.size();i++) {
    int r=g.root(labels[i].v);
    for(int j=head[r];j>=0;j=prev[j]) {
      int k=difference(labels[i].w,labels[j].w);
      if(k==-2 || (k>=0&&excluded[k]))return false;
      if(k>=0)next.push_back(k);
      k=difference(labels[j].w,labels[i].w);
      if(k==-2 || (k>=0&&excluded[k]))return false;
      if(k>=0)next.push_back(k);
    }
    prev[i]=head[r];head[r]=int(i);
  }
  return true;
}
int classify(const Graph& base,const Word& w,int xs,int maxlen, const vector<Label>& labels, const vector<bool>& excluded,vector<int>& inferred,int joint) {
  Graph g=base;
  for(int n=1;n<=maxlen;n++)for(int k=0;k<ipow4(n);k++) {
    auto X=word(n,k);
    for(int j=1;j<=4;j++)for(int flip=-1;flip<xs;flip++) {
      substitute(g,w,X,j,flip);
      if(g.bad)return n;
    }
  }
  if(!labels.empty() && !consequences(g,labels,excluded,inferred))return maxlen+1;
  if(joint) {
    // All normalized consequences are themselves partner loops.
    vector<bool> done(excluded.size());
    int initial=difference(w,{});
    assert(initial>=0);done[initial]=true;
    for(int r=0;r<joint;r++) {
      sort(inferred.begin(),inferred.end());
      inferred.erase(unique(inferred.begin(),inferred.end()),inferred.end());
      int index=-1;
      for(int k:inferred)if(!done[k]){index=k;break;}
      if(index<0)break;
      done[index]=true;
      auto v=pattern(5,index);
      for(int n=1;n<=2;n++)for(int k=0;k<ipow4(n);k++)
        for(int j=1;j<=4;j++) {
          substitute(g,v,word(n,k),j,-1);
          if(g.bad)return maxlen+2;
        }
      if(!consequences(g,labels,excluded,inferred))return maxlen+2;
    }
  }
  sort(inferred.begin(),inferred.end());inferred.erase(unique(inferred.begin(),inferred.end()),inferred.end());
  return 0;
}
// Possible x-orbit intersections between the 256 depth-four points.
// A set of points in one orbit admits distinct shifts, with compatible
// differences. The search only bounds occupancy, never asserts coexistence.
int occupancy(const vector<vector<unsigned>>& masks,int base,int k,
              vector<pair<int,int>>& chosen) {
  if(k==5)return int(chosen.size())+1;
  int best=occupancy(masks,base,k+1,chosen);
  if(best==5)return best;
  for(int j=0;j<256;j++)if(masks[base][j]&(1u<<k)) {
    bool compatible=true;
    for(auto [l,i]:chosen)if(!(masks[i][j]&(1u<<(k-l)))) {compatible=false;break;}
    if(!compatible)continue;
    chosen.emplace_back(k,j);
    best=max(best,occupancy(masks,base,k+1,chosen));
    chosen.pop_back();
    if(best==5)break;
  }
  return best;
}
void orbit_bound(const vector<bool>& excluded) {
  vector<Word> words;
  for(int i=0;i<256;i++)words.push_back(word(4,i));
  vector<vector<unsigned>> masks(256,vector<unsigned>(256));
  int potential_fixed=0;
  for(int i=0;i<256;i++) {
    bool fixed=true;
    for(int k=1;k<=4;k++) {
      auto a=words[i];a.push_back({0,k});
      int z=difference(a,words[i]);assert(z>=0);
      if(excluded[z])fixed=false;
      for(int j=0;j<256;j++)if(j!=i) {
        z=difference(a,words[j]);assert(z>=0);
        auto b=words[j];b.push_back({0,5-k});
        int t=difference(b,words[i]);assert(t>=0);
        if(!excluded[z]&&!excluded[t])masks[i][j]|=1u<<k;
      }
    }
    if(fixed)potential_fixed++;
  }
  cout<<"potential fixed points "<<potential_fixed<<endl;
  if(potential_fixed)return;
  vector<int> counts(6);
  for(int i=0;i<256;i++) {
    vector<pair<int,int>> chosen;
    counts[occupancy(masks,i,1,chosen)]++;
  }
  cout<<"occupancies";for(int n:counts)cout<<" "<<n;cout<<endl;
  // 60 is divisible by 1,2,3,4,5. Sum (5/k - 1) per point.
  int gain=0;
  for(int k=1;k<=5;k++)gain+=counts[k]*(300/k-60);
  cout<<"depth five lower bound "<<341+(gain+59)/60<<endl;
}

void sections(int depth,int maxlen,int norms,int normdepth,int engelDepth) {
  // Normalized conjugating path starts in x and ends in y.
  assert(depth>=2&&depth<=10&&depth%2==0);
  Graph base(true);power_loops(base,norms,normdepth);
  int total=ipow4(depth-2);
  vector<int> stats(maxlen+2);
  for(int k=0;k<total;k++) {
    Word path{{0,1},{1,1}};
    auto rest=word(depth-2,k);
    path.insert(path.end(),rest.begin(),rest.end());
    Word dual;
    for(auto it=path.rbegin();it!=path.rend();it++)dual.push_back({1-it->c,5-it->e});
    vector<Word> words;
    for(auto p:{path,dual}) {
      Word w=p;w.push_back({0,1});
      for(auto it=p.rbegin();it!=p.rend();it++)w.push_back({it->c,5-it->e});
      words.push_back(w);
    }
    int result=0;
    Graph g=base;
    for(int n=1;n<=maxlen&&!result;n++)for(int l=0;l<ipow4(n)&&!result;l++) {
      auto X=word(n,l);
      for(auto& w:words)for(int j=1;j<=4&&!result;j++)for(int exp=1;exp<=4&&!result;exp++) {
        w[depth].e=exp;
        for(int flip=-1;flip<(depth+1)&&!result;flip++) {
          substitute(g,w,X,j,flip);if(g.bad)result=n;
        }
      }
    }
    if(!result&&engelDepth>=0) {
      auto starts=add_labels(g,engelDepth);
      for(auto w:words)for(int n=1;n<=2&&!result;n++)
        for(int l=0;l<ipow4(n)&&!result;l++)for(int j=1;j<=4&&!result;j++) {
          w[depth].e=1;
          Word z;
          auto X=word(n,l);
          for(auto [c,e]:w) {
            if(c)append(z,{1,e*j});
            else for(int t=0;t<e;t++)for(auto a:X)append(z,a);
          }
          Word Y{{1,j}};
          for(auto [u,v]:{pair{z,Y},pair{Y,z}}) {
            for(int t=0;t<6;t++) {
              Word next;
              for(auto it=u.rbegin();it!=u.rend();it++)append(next,{it->c,-it->e});
              for(auto it=v.rbegin();it!=v.rend();it++)append(next,{it->c,-it->e});
              for(auto a:u)append(next,a);
              for(auto a:v)append(next,a);
              u=move(next);
            }
            for(const auto& start:starts) {
              g.link(start.v,walk(g,start.v,u));g.fold();
              if(g.bad||g.step(0,0,1)==0){result=maxlen+1;break;}
            }
            if(result)break;
          }
        }
    }
    stats[result]++;
    if(!result)cout<<"section unresolved "<<k<<endl;
  }
  cout<<"section depth "<<depth<<" counts";
  for(int n:stats)cout<<" "<<n;
  cout<<endl;
}

int main(int argc,char**argv) {
  if((argc==6||argc==7)&&string(argv[1])=="section") {
    sections(atoi(argv[2]),atoi(argv[3]),atoi(argv[4]),atoi(argv[5]),argc==7?atoi(argv[6]):-1);
    return 0;
  }
  int xs=argc>1?atoi(argv[1]):5;
  int maxlen=argc>2?atoi(argv[2]):3;
  int norms=argc>3?atoi(argv[3]):2;
  bool ball=argc>4?atoi(argv[4])!=0:true;
  assert(xs>=2&&xs<=6&&maxlen>=1&&maxlen<=8&&norms>=0&&norms<=5);
  int depth=argc>5?atoi(argv[5]):0;
  bool closure=argc>6?atoi(argv[6])!=0:false;
  assert(depth>=0&&depth<=4&&(!closure||(xs==5&&ball)));
  int joint=argc>7?atoi(argv[7]):0;
  assert(joint>=0&&(!joint||closure));
  Graph base(ball);
  power_loops(base,norms,depth);
  auto labels=closure?add_labels(base,5):vector<Label>{};
  cout<<"base vertices "<<base.t.size()<<endl;
  vector<int> stats(maxlen+3);
  int total=ipow4(2*xs-3);
  vector<bool> excluded(total);
  vector<vector<int>> dependencies(total);
  if(closure) {
    vector<int> next;
    assert(consequences(base,labels,excluded,next));
  }
  int only=argc>8?atoi(argv[8]):-1;
  assert(only>=-1&&only<total);
  for(int k=0;k<total;k++) {
    if(only>=0&&k!=only)continue;
    int m=classify(base,pattern(xs,k),xs,maxlen,labels,excluded,dependencies[k],joint);
    stats[m]++;excluded[k]=m!=0;
    if(only>=0){cout<<"candidate "<<k<<" result "<<m<<endl;return 0;}
  }
  cout<<"initial counts";
  for(int x:stats)cout<<" "<<x;
  cout<<endl;
  if(closure) {
    for(int r=1;;r++) {
      int changes=0;
      for(int k=0;k<total;k++)if(!excluded[k]) {
        for(int j:dependencies[k])if(excluded[j]) {
          excluded[k]=true;changes++;break;
        }
      }
      cout<<"round "<<r<<" exclusions "<<changes<<endl;
      if(!changes)break;
    }
  }
  if(closure)orbit_bound(excluded);
  for(int k=0;k<total;k++)if(!excluded[k]) {
      cout<<"unresolved "<<k<<" ";
      for(auto [c,e]:pattern(xs,k))cout<<(c?'y':'x')<<e;
      cout<<"\n";
    }
  cout<<"unresolved count "<<count(excluded.begin(),excluded.end(),false);
  cout<<endl;
}
