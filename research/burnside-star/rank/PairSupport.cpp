// research/burnside-star/rank/PairSupport.cpp
// codex-2127 · research only, task #195 · P and C, author only, external to Lean
// See PairSupport.md. Compile as C++17 with assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cctype>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using namespace std;

using Row = vector<unsigned char>;
using V = array<int,4>;
using C = array<int,3>;
using M = array<int,6>;
constexpr V E[] = {{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1},{4,4,4,4}};
constexpr V H = {3,0,4,4};
constexpr int forms[][6] = {{0,0,0,1,4,0},{0,1,3,0,4,2},{1,0,4,0,0,0}};
constexpr int mod(int i) { return (i%5+5)%5; }

C wedge(V x,V y) {
  C c{};
  int p=0;
  for(int i=0;i<4;i++) for(int j=i+1;j<4;j++,p++)
    for(int t=0;t<3;t++) c[t]+=forms[t][p]*(x[i]*y[j]-x[j]*y[i]);
  for(int& t:c) t=mod(t);
  return c;
}

template<size_t N> array<int,N> add(array<int,N> v,const array<int,N>& w,int k) {
  for(size_t i=0;i<N;i++) v[i]=mod(v[i]+k*w[i]);
  return v;
}

V shift(V x,int k) {
  V y{};
  for(int i=0;i<4;i++) y=add(y,E[(i+k)%5],x[i]);
  return y;
}

C common;
vector<M> monomials;

void checkAction() {
  for(int i=0;i<4;i++) for(int j=0;j<4;j++) {
    C c{};
    for(int r=0;r<5;r++) c=add(c,wedge(E[(i+r)%5],E[(j+r)%5]),1);
    assert(c==C{});
  }
  for(int z=0;z<625;z++) for(int r=1;r<5;r++) {
    V x{},s{};
    C c{};
    for(int i=0,q=z;i<4;i++,q/=5) x[i]=q%5;
    for(int j=0;j<5;j++) {
      V p=shift(x,r*j);
      c=add(c,wedge(s,p),1);
      s=add(s,p,1);
    }
    assert(s==V{} && c==C{});
  }
  // Factors of v_i in the kernel of the a-exponent.
  for(int i=0;i<5;i++) {
    V s{};
    C c{};
    for(auto [j,k]:vector<pair<int,int>>{{4,-i},{0,-i},{1,1},{0,i-1},{4,i+1}}) {
      c=add(c,wedge(s,E[j]),k);
      s=add(s,E[j],k);
    }
    if(!i) common=c;
    assert(c==common && s==H);
  }
  for(int d=0;d<=5;d++) for(int r=0;r<15625;r++) {
    M m;
    int t=0;
    for(int i=0,q=r;i<6;i++,q/=5) t+=(i<3?1:2)*(m[i]=q%5);
    if(t==d) monomials.push_back(m);
  }
  assert(monomials.size()==137);
}

const string roots[] = {
  "AB","Ab","AAB","AAb","ABB","Abb","AABB","AAbb",
  "ABAb","AAbAB","AAbaB","AABBAB","AAbbAB",
  "ABab","ABaBB","ABabb",  // the three totals, in this order
  "ABaB"                   // single-column target outside the list
};

Row path(int type,M st,int level) {
  int l=level,d=monomials.size();
  V x{st[0],st[1],st[2],0};
  C y{st[3],st[4],st[5]};
  Row v(5*d);
  int powers[6][5];
  for(int r=0;r<5;r++) for(char a:roots[type]) {
    int e=islower(a)?1:-1;
    if(tolower(a)=='a') {
      int n=mod(l+e);
      for(int i=0;i<6;i++) {
        int q=i<3?x[i]:y[i-3];
        powers[i][0]=1;
        for(int j=1;j<5;j++) powers[i][j]=(powers[i][j-1]*q)%5;
      }
      for(int j=0;j<d;j++) {
        int m=1;
        for(int i=0;i<6;i++) m*=powers[i][monomials[j][i]];
        v[l*d+j]=mod(v[l*d+j]-m);
        v[n*d+j]=mod(v[n*d+j]+m);
      }
      l=n;
    } else {
      y=add(y,wedge(x,E[l]),e);
      x=add(x,E[l],e);
      // Restore the section by left multiplication by the common mark.
      int f=x[3];
      x=add(x,H,f);
      y=add(add(y,common,f),wedge(H,x),f);
      assert(x[3]==0);
    }
  }
  assert(l==level);
  for(int i=0;i<3;i++) assert(x[i]==st[i] && y[i]==st[i+3]);
  return v;
}

// Row echelon form. Inserting a row never changes earlier pivot rows.
struct Basis {
  vector<Row> a;
  vector<int> piv;
  explicit Basis(int d):a(d) {}
  int rank() const { return piv.size(); }
  void back(int n) {
    while(rank()>n) { a[piv.back()].clear(); piv.pop_back(); }
  }
  bool reduce(Row r,bool insert=false) {
    int n=r.size();
    assert(n==int(a.size()));
    for(int i=0;i<n;i++) if(r[i]) {
      auto& y=a[i];
      if(y.empty()) {
        if(insert) {
          constexpr int inv[]={0,1,3,2,4};
          int c=inv[r[i]];
          for(int j=i;j<n;j++) r[j]=c*r[j]%5;
          y=move(r);
          piv.push_back(i);
        }
        return true;
      }
      int c=5-r[i];
      for(int j=i;j<n;j++) r[j]=(r[j]+c*y[j])%5;
    }
    return false;
  }
  void take(const Row& r) { reduce(r,true); }
};

constexpr int masks=1<<16;
using Directions=unsigned;
Directions valid[masks]; // set of projective totals permitted on each subset
C point(int i) {
  if(i<25) return {1,i/5,i%5};
  if(i<30) return {0,1,i-25};
  return {0,0,1};
}

int slope[16];
using Scores=array<int,6>;
Scores typeCosts(int mask) {
  int n=0,letters=0,syllables=0,active=0,ns=0,longTypes=0;
  bool seen[5]={};
  for(int i=0;i<16;i++) if(mask>>i&1) {
    n++;
    letters+=roots[i].size();
    syllables+=(i<8?2:4);
    longTypes+=(i>=8);
    if(i<13) { active++; seen[slope[i]]=true; }
  }
  for(bool x:seen) ns+=x;
  return {n,letters,syllables,active,ns,longTypes};
}

template<size_t N> void lower(array<int,N>& best,const array<int,N>& v) {
  for(size_t i=0;i<N;i++) best[i]=min(best[i],v[i]);
}

struct Stats {
  int hits[17]={};
  Scores best={999,999,999,999,999,999};
  void take(int mask) {
    Scores s=typeCosts(mask);
    hits[s[0]]++;
    lower(best,s);
  }
  void report(string label,Scores expected,int count) const {
    assert(best==expected && hits[best[0]]==count);
    cout<<label<<", type minima";
    for(int x:best) cout<<" "<<x;
    cout<<", passing at minimum "<<hits[best[0]]<<"\n";
  }
};

struct Projection {
  vector<Row> cols[16];
  Row target;
  Row base[3];
  int tried=0;
  Stats single;

  void totals(Basis& B,int mask) {
    // Append each available base column with its own unit tag. Pivots
    // supported on the three tags alone span the possible total vectors.
    int old=B.rank(),offset=target.size()-3;
    for(int i=0;i<3;i++) if(mask>>(13+i)&1) B.take(base[i]);
    for(int j=0;j<31;j++) {
      C t=point(j);
      for(int i=0;i<3;i++) if(t[i] && !B.a[offset+i].empty()) {
        const auto& r=B.a[offset+i];
        int c=t[i];
        for(int k=i;k<3;k++) t[k]=mod(t[k]-c*r[offset+k]);
      }
      if(t==C{}) valid[mask]|=1u<<j;
    }
    B.back(old);
  }

  void visit(Basis& B,bool differences,int start=0,int mask=0) {
    tried++;
    if(!B.reduce(target)) single.take(mask);
    if(differences && (mask>>13)) totals(B,mask);
    for(int j=start;j<16;j++) {
      int old=B.rank();
      for(const auto& v:cols[j]) B.take(v);
      visit(B,differences,j+1,mask|(1<<j));
      B.back(old);
    }
  }

  void run(bool differences) {
    int dim=5*monomials.size();
    Basis total(dim);
    for(int i=0;i<16;i++) {
      int x=0,y=0;
      for(char c:roots[i]) { x+=(c=='a')-(c=='A'); y+=(c=='b')-(c=='B'); }
      assert((mod(x)!=0)==(i<13));
      slope[i]=mod(y*x*x*x);
      Row w=path(i,M{},0);
      if(i>=13) base[i-13]=w;
      Basis local(dim);
      for(int j=0;j<(i<13?1:5);j++) for(auto& st:monomials) {
        Row r=path(i,st,j);
        if(differences) for(int k=0;k<dim;k++) r[k]=mod(r[k]-w[k]);
        local.take(r);
      }
      for(int k:local.piv) {
        total.take(local.a[k]);
        cols[i].push_back(move(local.a[k]));
      }
    }
    target=path(16,M{},0);
    assert(total.rank()==(differences?191:202));
    assert(!total.reduce(target));
    for(auto& w:base) assert(!total.reduce(w));
    // Restriction to pivot coordinates is injective on the total span.
    auto project=[&](Row& r) {
      Row v;
      for(int i:total.piv) v.push_back(r[i]);
      v.resize(total.rank()+3);
      r=move(v);
    };
    project(target);
    for(int i=0;i<3;i++) {
      project(base[i]);
      base[i][total.rank()+i]=1;
    }
    for(auto& c:cols) for(auto& r:c) project(r);
    Basis B(total.rank()+3);
    visit(B,differences);
    assert(tried==masks);
    if(differences) single.report("Target via differences",{10,36,28,8,4,4},260);
    else single.report("Target via translates",{10,35,26,7,3,3},2892);
  }
};

using Cost=array<int,3>; // loops, letters and half-syllable counts
Cost cost[masks];

int nonzeroTotals(Directions p) {
  int out=0;
  for(int j=0;j<31;j++) if(p>>j&1) {
    C v=point(j);
    for(int k=0;k<3;k++) if(v[k]) out|=1<<(k+13);
  }
  return out;
}

Directions plane(C normal) {
  Directions p=0;
  for(int j=0;j<31;j++) {
    C v=point(j);
    if(mod(normal[0]*v[0]+normal[1]*v[1]+normal[2]*v[2])==0) p|=1u<<j;
  }
  return p;
}

// A type with local rank one must disappear in one of six directions.
// Maximize the weight of disjoint sets of types that can disappear.
struct Drop {
  int mask,k;
  struct Options { int dir,pool,upper; };
  array<Options,6> choices{};
  int best=0;
  int weight(int set) const { return cost[set][k]; }

  void search(int j,int used) {
    int score=weight(used);
    if(j==6) { best=max(best,score); return; }
    int rest=0,all=0;
    for(int i=j;i<6;i++) {
      rest+=choices[i].upper;
      all|=choices[i].pool & ~used;
    }
    int bound=score+min(rest,weight(all));
    if(bound<=best) return;
    auto [dir,pool,upper]=choices[j];
    pool&=~used;
    for(int d=pool;;d=(d-1)&pool) {
      if(weight(d)<=upper && (valid[mask^d]>>dir&1)) {
        search(j+1,used|d);
        // If the whole pool fits, any types taken from later choices
        // can simply be removed from those choices by monotonicity.
        if(d==pool) return;
      }
      if(!d || best>=bound) break;
    }
  }

  int savings(Directions p,int budget) {
    int n=0,sum=0,all=0;
    for(int j=0;j<31;j++) if(p>>j&1) {
      // If q cannot disappear alone, no admissible drop contains q.
      int pool=0,upper=0;
      for(int q=1;q<=mask;q*=2)
        if((mask&q) && (valid[mask^q]>>j&1)) pool|=q;
      for(int d=pool;d;d=(d-1)&pool)
        if((valid[mask^d]>>j&1)) upper=max(upper,weight(d));
      assert(n<6);
      choices[n++]={j,pool,upper};
      sum+=upper;
      all|=pool;
    }
    assert(n==6);
    // An upper estimate suffices if the mask cannot improve the minimum.
    if(min(sum,weight(all))<=budget) return min(sum,weight(all));
    sort(choices.begin(),choices.end(),[](Options x,Options y) {
      return cost[x.pool][0]<cost[y.pool][0];
    });
    search(0,0);
    return best;
  }
};

void simultaneous() {
  constexpr Directions full=(1u<<31)-1;
  // The lambda map sends (a,b,c) to (3b,3a+4b+2c).
  constexpr Directions kernel=1u<<1;
  assert((point(1)==C{1,0,1}));
  Stats one,two,three;
  Cost c1={999,999,999},c2=c1,sum{};
  for(int m=0;m<masks;m++) {
    Scores s=typeCosts(m);
    cost[m]={s[0],s[1],s[2]/2};
    for(int q=1;q<=m;q*=2) if(m&q) assert((valid[m^q]&~valid[m])==0);
  }
  assert(valid[masks-1]==full);
  for(int m=0;m<masks;m++) {
    if(valid[m]==full) three.take(m);
    if(!(valid[m]&~kernel)) continue;
    one.take(m);
    bool pair=false;
    for(int j=0;j<31;j++) {
      if(valid[m]>>j&1 && j!=1) {
        int nz=nonzeroTotals(1u<<j);
        for(int k=0;k<3;k++) c1[k]=min(c1[k],2*cost[m][k]-cost[nz][k]);
      }
      Directions p=plane(point(j));
      if(!(p&kernel) && (valid[m]&p)==p) pair=true;
    }
    if(pair) two.take(m);
  }
  one.report("Nonzero obstruction",{9,35,26,7,3,4},2);
  two.report("Independent obstructions",{10,39,30,8,3,4},51);
  three.report("All totals",{11,41,32,8,4,5},617);

  for(int j=0;j<31;j++) {
    Directions p=plane(point(j));
    int nz=nonzeroTotals(p);
    Cost bound={999,999,999};
    for(int n=0;n<=16;n++) for(int m=0;m<masks;m++) {
      if(cost[m][0]!=n || (p&valid[m])!=p) continue;
      for(int k=0;k<3;k++) {
        int raw=3*cost[m][k]-cost[nz][k];
        if(raw-cost[m][k]>=bound[k]) continue;
        int saved=Drop{m,k}.savings(p,raw-bound[k]);
        bound[k]=min(bound[k],raw-saved);
      }
    }
    if(!(p&kernel)) lower(c2,bound);
    for(int k=0;k<3;k++) sum[k]+=bound[k];
  }
  // Each nonzero coefficient on a three-dimensional space appears on
  // exactly 30 of its 31 planes. Round upward after summing plane bounds.
  Cost c3{};
  for(int k=0;k<3;k++) c3[k]=(sum[k]+29)/30;
  for(Cost c:{c1,c2,c3})
    cout<<"Loops, letters, boundary edges  "<<c[0]<<" "<<c[1]<<" "<<10*c[2]<<"\n";
  assert((c1==Cost{17,60,24}));
  assert((c2==Cost{22,82,31}));
  assert((c3==Cost{24,87,34}));
}

int main() {
  checkAction();
  Projection{}.run(false);
  Projection{}.run(true);
  simultaneous();
}
