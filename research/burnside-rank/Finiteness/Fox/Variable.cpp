// codex-8e3d, #872. Variable-placement Fox bound; see Variable.md.
// c++ -std=c++17 -O3 -Wall -Wextra Variable.cpp -o variable && ./variable < primitive.txt
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using Z = int64_t;
using Price = vector<Z>;
const string letters = "abAB", J = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
const int N = 390625;
const Z D = 10 * 1000003;
const Z Goal = 41*D+1;
string fifth(const string &s) { return s+s+s+s+s; }
string inverse(string s) {
  reverse(s.begin(),s.end());
  for (char &c:s) c ^= 32;
  return s;
}
int code(char c) {
  int k = int(letters.find(c));
  assert(0 <= k && k < 4);
  return k;
}

// Number the vertices as in Check.cpp. Verify the whole truncated expansion
// on every lookup, so the eight coordinates below are just a hash function.
using Series = array<uint8_t,32>;
vector<array<int,4>> step;
vector<Series> states;
vector<string> cells[4];

void build() {
  vector<int> id(N,-1);
  Series one{}; one[1]=1;
  states.reserve(N); states.push_back(one); id[0]=0;
  for (int x=0; x<int(states.size()); x++) {
    array<int,4> row;
    for (int k=0;k<4;k++) {
      Series t=states[x];
      for (int j=1;j<16;j++) {
        int p=2*j+(k&1);
        t[p]=(t[p]+(k<2 ? states[x][j] : 4*t[j]))%5;
      }
      int key=0;
      for (int p:{2,3,5,9,11,17,19,23}) key=5*key+t[p];
      if (id[key]<0) { id[key]=int(states.size()); states.push_back(t); }
      row[k]=id[key];
      assert(states[row[k]]==t);
    }
    step.push_back(row);
  }
  assert(step.size()==N);
  for (int x=0;x<N;x++) for (int k=0;k<4;k++)
    assert(step[step[x][k]][k^2]==x);
}

void enumerate(string s="") {
  if (!s.empty() && (s.back()^32)!=s[0] && (s+s).find(s,1)==s.size())
    cells[code(s[0])].push_back(fifth(s));
  if (s.size()<5) for (char c:letters)
    if (s.empty() || (s.back()^32)!=c) enumerate(s+c);
}

int read_word(int x,const string &s) {
  for (char c:s) x=step[x][code(c)];
  return x;
}

// Positive edge e is represented by e+1 in the forward direction,
// -(e+1) backwards. The integral of a based loop forgets its stem.
int edge(int x,int k) {
  if (k>=2) return -(2*step[x][k]+(k&1)+1);
  return 2*x+k+1;
}

template<class Visit>
void loop(int x,const string &s,Visit f) {
  int start=x;
  for (char c:s) {
    int k=code(c);
    f(edge(x,k)); x=step[x][k];
  }
  assert(x==start);
}

Z price(const Price &p,int a) { return a>0 ? p[a-1] : -p[-a-1]; }

Z integral(const Price &p,int x,const string &s) {
  Z z=0;
  loop(x,s,[&](int a){z+=price(p,a);});
  return z;
}

// Left translation by t, optionally after the substitution b -> B.
vector<int> image(int t,bool reflect) {
  vector<int> v(N,-1); v[0]=t;
  for (int x=0;x<N;x++) {
    assert(v[x]>=0);
    for (int k=0;k<4;k++) {
      int y=step[x][k], z=step[v[x]][reflect && (k&1) ? k^2 : k];
      if (v[y]<0) v[y]=z;
      assert(v[y]==z);
    }
  }
  return v;
}

Price average(const Price &p,const string &h) {
  string H=fifth(h), theta=inverse(H);
  for (char &c:theta) if (c=='b' || c=='B') c^=32;
  size_t offset=(H+H).find(theta);
  assert(offset<H.size());
  string t=H.substr(0,offset);
  Price f(2*N);
  vector<int> shift=image(read_word(0,h),false), mirror=image(read_word(0,t),true);
  for (int x=0;x<N;x++) for (int k:{0,1}) {
    int u=x, v=mirror[x];
    for (int j=0;j<5;j++) {
      f[2*x+k]+=price(p,edge(u,k))-price(p,edge(v,k==1 ? 3 : 0));
      u=shift[u]; v=shift[v];
    }
  }
  // Check the resulting table independently of the averaging heuristic.
  // Rotate and, if necessary, invert a cell to traverse a priced edge positively.
  for (int e=0;e<2*N;e++) if (f[e])
    for (const string &s:cells[e&1]) assert(abs(integral(f,e/2,s))<=D);
  return f;
}

// Increase one oriented price at a time, checking all affected cells.
// Repeated crossings, if any, contribute their signed multiplicity.
Z greedy(Price &f,int q,const string &H) {
  vector<pair<int,Z>> undo;
  loop(q,J,[&](int a){
    int e=abs(a)-1,k=e&1,x=e/2;
    if (a<0) { x=step[x][k]; k+=2; }
    Z inc=2*D;
    for (const string &s:cells[k]) {
      int count=0; Z z=0;
      loop(x,s,[&](int b){ count+=(b==a)-(b==-a); z+=price(f,b); });
      assert(abs(z)<=D);
      if (count>0) inc=min(inc,(D-z)/count);
    }
    undo.emplace_back(e,f[e]);
    f[e]+=a>0 ? inc : -inc;
  });
  Z z=integral(f,q,J)+integral(f,0,H);
  // Verify the final table directly on all affected cells, including
  // cells that cross an edge more than once or touch several edits.
  for (auto [e,old]:undo) if (f[e]!=old)
    for (const string &s:cells[e&1]) assert(abs(integral(f,e/2,s))<=D);
  for (auto it=undo.rbegin();it!=undo.rend();it++) f[it->first]=it->second;
  return z;
}

struct Row {
  vector<int> terms;
  Z limit;
  Z dot(const Price &delta) const {
    Z z=0;
    for (int j:terms) z+=price(delta,j);
    return z;
  }
};

// Look for an integral correction in the collar by projections on violated
// half-spaces. Only the exact final inequalities matter. No LP is trusted.
Z collar(const Price &f,int q,const string &H,Z goal) {
  vector<int> index(2*N),edges;
  auto insert=[&](int a){
    int e=abs(a)-1;
    if (!index[e]) { edges.push_back(e); index[e]=int(edges.size()); }
  };
  loop(q,J,insert);
  for (int round=0;round<2;round++) {
    int n=int(edges.size());
    for (int i=0;i<n;i++) {
      int x=edges[i]/2, y=step[x][edges[i]&1];
      for (int v:{x,y}) for (int k=0;k<4;k++) insert(edge(v,k));
    }
  }
  map<vector<int>,Z> minima;
  auto terms=[&](int x,const string &s,vector<int>& row) {
    loop(x,s,[&](int a) {
      int i=index[abs(a)-1];
      if (i) row.push_back(a>0 ? i : -i);
    });
  };
  for (int e:edges) for (const string &s:cells[e&1]) {
    vector<int> r;
    terms(e/2,s,r);
    Z z=integral(f,e/2,s);
    for (int sign:{1,-1}) {
      sort(r.begin(),r.end());
      auto it=minima.emplace(r,D-sign*z).first;
      it->second=min(it->second,D-sign*z);
      for (int &a:r) a=-a;
    }
  }
  vector<Row> rows;
  for (auto &v:minima) rows.push_back({v.first,v.second});
  Z base=integral(f,q,J)+integral(f,0,H);
  vector<int> target;
  terms(q,J,target); terms(0,H,target);
  for (int &a:target) a=-a;
  rows.push_back({target,base-goal});
  Price delta(edges.size());
  for (int pass=0;pass<5000;pass++) {
    bool done=true;
    for (const Row &r:rows) {
      Z excess=r.dot(delta)-r.limit;
      if (excess<=0) continue;
      done=false;
      Z m=Z(r.terms.size());
      assert(m>0);
      Z bump=(3*excess+2*m-1)/(2*m);
      for (int a:r.terms) {
        Z &v=delta[abs(a)-1];
        v+=a>0 ? -bump : bump;
        assert(abs(v)<1000*D);
      }
    }
    if (!done) continue;
    // Re-evaluate the corrected prices as walks independently of the rows.
    Price corrected=f;
    for (size_t j=0;j<edges.size();j++) corrected[edges[j]]+=delta[j];
    for (int e:edges) for (const string &s:cells[e&1])
      assert(abs(integral(corrected,e/2,s))<=D);
    return integral(corrected,q,J)+integral(corrected,0,H);
  }
  return 0;
}

void check(const string &name,const Price &p,Z original) {
  bool plus=name=="plus";
  string h=plus ? inverse("AABAAbaaBaabb") : "AABAAbbaaBaab", H=fifth(h);
  string prefix=plus ? "aba" : "bAA";
  assert(integral(p,0,prefix+J+inverse(prefix)+H)==original);
  Price f=average(p,h);
  const Series &target=states[read_word(0,prefix)];
  int count=0,patched=0;
  Z low=1000*D;
  for (int q=0;q<N;q++) {
    if (!equal(target.begin(),target.begin()+8,states[q].begin())) continue;
    count++;
    Z z=greedy(f,q,H);
    if (z<Goal) {
      patched++;
      z=collar(f,q,H,Goal);
      assert(z>=Goal);
    }
    low=min(low,z);
  }
  assert(count==3125 && low>=Goal);
  cout<<name<<" placements="<<count<<" collar="<<patched<<" lower="<<(low+D-1)/D<<"\n";
}

int main() {
  build(); enumerate();
  for (auto &v:cells) assert(v.size()==87);
  for (string expected:{"minus","plus"}) {
    string name,mode; int n; Z den,original;
    cin>>name>>mode>>den>>original>>n;
    assert(cin && name==expected && mode=="primitive" && den==1000003 && 1<=n && n<=2*N);
    Price p(2*N);
    for (int i=0;i<n;i++) {
      int e; Z v; cin>>e>>v;
      assert(cin && 0<=e && e<2*N && !p[e] && v && v>=-1000000000 && v<=1000000000);
      p[e]=v;
    }
    check(name,p,original);
  }
}
