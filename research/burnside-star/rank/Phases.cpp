// codex-8e3d, task #201. Exact models for the Star phases.
// From research/burnside-star, compile rank/Phases.cpp with C++17 and -O3.
// See Phases.md for the two different tests and the normal-closure proof.
constexpr int n=14;
#include <Magnus.hpp>
#include <set>
using Words=set<string>;
const Words excluded={"AABAb","AABab","AAbAB","AAbaB","ABBaB","ABaBB"};
const Words X={"AABABB","AABBAB","AABBAb","AABBaB","AABBab","AABaBB",
               "AAbABB","AAbaBB","ABABab","ABAbaB"};
const Words Y={"AABAbb","AABabb","AAbAbb","AAbabb","AAbbAB","AAbbAb",
               "AAbbaB","AAbbab","ABaBab","ABabAb"};

char flip(char c){return c>='a'?char(c-'a'+'A'):char(c-'A'+'a');}
bool first(char c){return c=='a'||c=='A';}
Words types[7];
void listWords(const string &s=""){
  int k=int(s.size());
  // Alternating nontrivial syllables of signed cost 1 or 2.
  if(k && first(s.front())!=first(s.back())){
    string z;
    for(auto it=s.rbegin();it!=s.rend();++it)z+=flip(*it);
    string best=s;
    bool proper=false;
    for(const string &u:{s,z})for(int j=0;j<k;j++){
      if(j && u==s && (u+u).substr(j,k)==s)proper=true;
      if(first(u[j])&&!first(u[(j+k-1)%k]))best=min(best,(u+u).substr(j,k));
    }
    if(!proper)types[k].insert(best);
  }
  for(char c:string("abAB"))if(!k||first(s.back())!=first(c))
    for(int j=1;k+j<=6 && j<=2;j++)listWords(s+string(j,c));
}
E spell(const string &s){
  E z;
  for(char c:s){
    assert(c=='a'||c=='b'||c=='A'||c=='B');
    z=z*(c=='a'?A:c=='b'?B:c=='A'?inv(A):inv(B));
  }
  return z;
}
E v[5],star,backwards;
Mat graph;
vector<E> basis;
void marks(){
  E L=ad(A,B),C=ad(inv(A),B);
  for(int i=0;i<5;i++)v[i]=pw(C,-i)*pw(B,-i)*L*pw(B,i-1)*pw(C,i+1);
  for(int i:{0,2,4,1,3})star=star*v[i];
  for(int i:{4,3,2,1,0})backwards=backwards*v[i];
  Group h;
  for(int j=0;j<5;j++)for(int i=1;i<=3;i++){
    E g=ad(pw(v[0],j),v[i]*inv(v[0]));
    assert(g.wt()>=3);
    g.a[0]=(i*(i-1)/2)*(j*(j-1)/2)%5;
    h.add(g);
  }
  h.close();
  assert(!h.bad && h.b.size()==129);
  sort(h.b.begin(),h.b.end(),[](const E &x,const E &y){return x.f()<y.f();});
  for(E g:h.b){
    if(g.wt()>=5)graph.push_back(logrow(g));
    g.a[0]=0;
    basis.push_back(g);
  }
  assert(graph.size()==127);
}
// Work with full logarithms and project only for linear independence tests.
E logarithm(E g){
  assert(g.wt()>=5 && !g.a[0]);
  E p=dotp(g,g);
  for(int i=2;i<N;i++)g.a[i]=(g.a[i]+2*p.a[i])%5;
  return g;
}
E difference(const E &x,int a){
  // y(1+Z) = Zx-xZ, for Z=X or Y.
  E y;
  for(int k=2;k<N;k++){
    int bit=1<<(len[k]-1);
    int val=(int(bool(k&bit))==a)?x.a[(k&(bit-1))+bit]:0;
    if((k&1)==a)val-=x.a[k>>1]+y.a[k>>1];
    y.a[k]=(val+10)%5;
  }
  return y;
}
Row project(const E &x){
  Row r;
  r.reserve(coords.size()+1);
  for(int i:coords)r.push_back(x.a[i]);
  r.push_back(0);
  return r;
}
void impose(Basis &b,const E &l){
  if(!b.independent(project(l),true))return;
  if(l.wt()<n){
    impose(b,difference(l,0));
    impose(b,difference(l,1));
  }
}
void law(Basis &b,const E &g){impose(b,logarithm(pw(g,5)));}
void zeroVector(Basis &b){
  Mat rows;
  // All zero-vector roots, normalized at the weight-two commutator.
  assert(gen.front().s=="ab");
  grid(gen[0].e,1,2,0,rows);
  b.add(rows);
}
int gridH(Basis &b,const E &x,int start=0,int cost=0){
  // All products v_0 times a collected element of the fifteen-mark subgroup.
  law(b,x);
  int points=1;
  for(int i=start;i<int(basis.size());i++){
    int w=basis[i].wt()-1;
    if(cost+w>n-5)break;
    E y=x;
    for(int k=1;k<=4&&cost+k*w<=n-5;k++){
      y=y*basis[i];
      points+=gridH(b,y,i+1,cost+k*w);
    }
  }
  return points;
}
bool survives(Basis &b){return b.independent(logrow(star));}
bool phases(Basis &b,int order=-1){
  int d=b.depth();
  b.add(graph);
  Row tag(nc);tag.back()=1;
  bool ok=b.independent(tag);
  if(order>=0){
    assert(b.depth()-d+2==order);
    Row row=logrow(star);row.back()=3;
    assert(!b.independent(row));
  }
  b.pop(d);
  return ok;
}
int logOrder(const Basis &b){return int(coords.size())+8-b.depth();}
void identityChecks(Basis &b){
  E j=spell("aabABABaBBabAbABababABBABaBabAABabbabAbbAB");
  assert(!b.independent(logrow(star*inv(ad(inv(A),j)))));
  E p;
  for(auto &g:v)p=p*g;
  assert(!b.independent(logrow(p)));
  assert(!b.independent(logrow(backwards)));
}
// The four terms of the star with the last one tagged by 3.
// A pure tag in the quotient would rule out even these four phases.
void fourPhases(Basis &b,int order){
  Group d;
  E product;
  for(int i=1;i<=4;i++){
    E g=ad(pw(v[0],i),v[(2*i)%5]*inv(v[0]));
    product=product*g;
    if(i==4)g.a[0]=3;
    d.add(g);
  }
  E diff=product*inv(star);
  assert(diff.wt()>=5 && !b.independent(logrow(diff)));
  d.close();
  assert(!d.bad);
  int pos=b.depth(),lo=0;
  for(const E &g:d.b){
    if(g.wt()>=5)b.add(logrow(g));else lo++;
  }
  Row tag(nc);tag.back()=1;
  assert(b.independent(tag) && lo+b.depth()-pos==order);
  b.pop(pos);
}
void phaseModel(Basis &b){
  int start=b.depth();
  impose(b,logarithm(backwards));
  zeroVector(b);
  int points=gridH(b,v[0]);
  assert(points==73);
  identityChecks(b);
  assert(logOrder(b)==89 && survives(b) && phases(b,21));
  fourPhases(b,8);
  cout<<"Phase model |Q|=5^89, |A_Q|=5^21, H grid "<<points<<endl;
  for(const auto &q:excluded){
    int d=b.depth();
    law(b,spell(q));
    assert(logOrder(b)==(q.substr(0,2)=="AA"?63:86));
    assert(!phases(b) && survives(b));
    fourPhases(b,8);
    cout<<q<<" added separately, log order "<<logOrder(b)<<", phase fails, star survives"<<endl;
    b.pop(d);
  }
  for(const auto &q:excluded)law(b,spell(q));
  assert(logOrder(b)==47 && !survives(b));
  cout<<"All six separate quotients admit the four phases. Together the six powers kill J."<<endl;
  b.pop(start);
}
// Compute the span of translates for each new type modulo the shorter powers.
Row remainder(const Basis &b,Row x){
  Row z;
  for(int i=0;i<nc;i++){
    const auto &y=b.b[i];
    if(y.empty()){z.push_back(x[i]);continue;}
    int t=x[i];
    if(t)for(int j=i;j<nc;j++)x[j]=(x[j]+(5-t)*y[j])%5;
  }
  return z;
}

#include <map>
using Point=vector<int>;
using Forms=map<Point,Row>;
int choose(int a,int b){
 if(a<b)return 0;
 int c=1;for(int j=1;j<=b;j++)c=c*(a+1-j)/j;
 return c%5;
}
void subtract(Row& x,const Row&y,int fac){
 if(!fac)return;
 for(size_t j=0;j<x.size();j++)x[j]=(x[j]+(5-fac)*y[j])%5;
}
// The seven cost <=4 variables can be enumerated. The others enter linearly.
// Store the coefficient of each product of Newton binomials.
struct Solver{
 explicit Solver(Basis &b):base(b){}
 Basis &base;
 vector<int> low,high;
 vector<Forms> f;
 vector<Row> targets;
 int hits[5]={},total=0;
 int eval(const Point& a,const Point& b){
    int v=1;for(int j=0;j<int(a.size());j++)v=v*choose(a[j],b[j])%5;return v;
 }
 void points(E q,int j,int budget,int k,Point &p){
   if(j==int(low.size())){
     if(k)q=q*gen[high[k-1]].e;
     Row y=remainder(base,fifth(q));
     for(const auto &[point,row]:f[k])subtract(y,row,eval(p,point));
     if(any_of(y.begin(),y.end(),[](auto u){return u!=0;}))f[k][p]=y;
     return;
   }
   auto &g=gen[low[j]].e;
   for(int a=0;a<=4&&a*(g.wt()-1)<=budget;a++){
     p[j]=a;points(q,j+1,budget-a*(g.wt()-1),k,p);
     if(a<4&&(a+1)*(g.wt()-1)<=budget)q=q*g;
   }
 }
 void solve(int j,Point &p){
   if(j<int(p.size())){
     for(int c=0;c<5;c++){p[j]=c;solve(j+1,p);}
     return;
   }
   total++;
   Basis b;Row c;
   for(auto &form:f){
     Row row(nc);for(const auto &[m,x]:form)subtract(row,x,(5-eval(p,m))%5);
     if(c.empty())c=row;else b.add(row);
   }
   for(int t=0;t<5;t++){
     Row y=targets[t];subtract(y,c,1);
     bool hit=!b.independent(y);
     if(t!=0)assert(hit==(p[0]==2));
     if(hit)hits[t]++;
   }
 }
 void run(int alpha){
   for(int j=1;j<int(gen.size());j++){
     E g=gen[j].e;
     if(g.wt()>=5 && !base.b[lower_bound(coords.begin(),coords.end(),g.f())-coords.begin()].empty())continue;
     (g.wt()<=5?low:high).push_back(j);
   }
   assert(low.size()==7 && gen[low[0]].s=="aab" && gen[low[1]].s=="abb");
   E q=B*pw(gen[0].e,alpha);
   f.resize(1+high.size());Point p(low.size());
   points(q,0,9,0,p);
   for(int j=0;j<int(high.size());j++){
     auto &g=gen[high[j]].e;
     // Interpolate at high coordinate j = 1, then subtract the base value.
     points(q,0,10-g.wt(),j+1,p);
     Forms &h=f[j+1];
     for(const auto &[m,y]:f[0]){
       int cost=0;for(int i=0;i<int(low.size());i++)cost+=m[i]*(gen[low[i]].e.wt()-1);
       if(cost>10-g.wt())continue;
       auto &z=h[m];if(z.empty())z.resize(y.size());subtract(z,y,1);
     }
   }
   for(int i=0;i<5;i++)targets.push_back(remainder(base,logrow(pw(star,i))));
   int old=nc;nc=targets[0].size();
   solve(0,p);
   assert(total==78125 && hits[0]==28125);
   for(int i=1;i<=4;i++)assert(hits[i]==15625);
   nc=old;cout<<"Single exceptional root, total "<<total<<", hits ";
   for(int t:hits)cout<<t<<" ";
   cout<<endl;
 }
};
void singleRoot(Basis &b){
  // Conjugation on log(star) factors through D_3. All third differences vanish.
  E z=logarithm(star);
  int d=b.depth();
  for(int i:{0,1})for(int j:{0,1}){
    E x=difference(difference(z,i),j);
    for(int k:{0,1})assert(!b.independent(project(difference(x,k))));
  }
  for(int i:{0,1})for(int j:{0,1})b.add(project(difference(difference(z,i),j)));
  assert(b.depth()==d+2);
  assert(!b.independent(project(difference(z,1))));
  assert(b.independent(project(difference(z,0))));
  b.pop(d);
  for(int i=0;i<5;i++){
    E u=B*pw(comm(A,B),i);
    assert(b.independent(logrow(ad(u,star)*inv(star)))==(i!=2));
  }
  Solver(b).run(2);
}
// In the central quotient of the six-letter power subgroup, count signed
// root occurrences. Encode vectors as strings of bytes so sums deduplicate.
string plus5(string u,const string &v){
  assert(u.size()==v.size());
  for(size_t i=0;i<u.size();i++)u[i]=(u[i]+v[i])%5;
  return u;
}
Words sums(const Words &a,const Words &b){
  Words r;
  for(auto &u:a)for(auto &v:b)r.insert(plus5(u,v));
  return r;
}
void makeCentral(Basis &b,const Words &typesToAdd){
  for(const auto &q:typesToAdd){
    E z=logarithm(pw(spell(q),5));
    impose(b,difference(z,0));
    impose(b,difference(z,1));
  }
}
void multiplicities(Basis &b){
  int d=b.depth();
  makeCentral(b,types[6]);
  assert(logOrder(b)==44 && survives(b));
  auto rows=[&](const Words &list){
    Words rs;
    for(const auto &q:list){
      Row r=remainder(b,logrow(pw(spell(q),5)));
      string u(r.begin(),r.end());rs.insert(u);
      for(char &c:u)c=(5-c)%5;
      rs.insert(u);
    }
    return rs;
  };
  Row target=remainder(b,logrow(star));
  string j(target.begin(),target.end());
  Words x=rows(X),y=rows(Y),all=rows(types[6]);
  Words four=sums(sums(x,x),sums(y,y));
  assert(four.size()==2593 && !four.count(j) && all.size()==25);
  for(auto &p:all)assert(!four.count(plus5(j,p)));
  assert(all.count(string(j.size(),0)));
  int hits=0;
  for(auto &p:sums(all,all))hits+=int(four.count(plus5(j,p)));
  assert(hits==2);
  cout<<"Four-term sums "<<four.size()<<", no match with 0 or 1 extra, "
      <<hits<<" residuals with two extra"<<endl;
  b.pop(d);
}
void six(Basis &b){
  assert(logOrder(b)==56 && survives(b) && !phases(b));
  fourPhases(b,9);
  singleRoot(b);
  multiplicities(b);
  int d=b.depth();
  zeroVector(b);
  identityChecks(b);
  assert(logOrder(b)==50 && survives(b) && !phases(b));
  fourPhases(b,8);
  for(const Words &skip:{X,Y}){
    int mark=b.depth();
    for(const auto &q:types[6])if(!skip.count(q))law(b,spell(q));
    cout<<"Omitting "<<(skip==X?"X":"Y")<<" with zero-vector roots, log order "<<logOrder(b)<<endl;
    assert(logOrder(b)==39 && survives(b));
    makeCentral(b,skip);
    assert(logOrder(b)==37 && !survives(b));
    for(auto &q:skip)assert(b.independent(logrow(pw(spell(q),5))));
    b.pop(mark);
  }
  b.pop(d);
  // No extra zero-vector laws here. Save the incremental basis for each type.
  Row j2=remainder(b,logrow(star));
  vector<string> names(types[6].begin(),types[6].end());
  vector<Mat> groups;
  for(const auto &q:names){
    law(b,spell(q));
    Mat tmp;
    for(int j=d;j<b.depth();j++)tmp.push_back(b.b[b.piv[j]]);
    b.pop(d);
    for(auto &x:tmp)x=remainder(b,x);
    groups.push_back(tmp);
  }
  nc=int(j2.size());
  Basis small;
  int singles=0,pairs=0,triples=0,hits=0;
  for(int i=0;i<32;i++){
    small.add(groups[i]);singles++;
    assert(small.independent(j2));
    int a=small.depth();
    for(int j=i+1;j<32;j++){
      small.add(groups[j]);pairs++;
      assert(small.independent(j2));
      int c=small.depth();
      for(int k=j+1;k<32;k++){
        small.add(groups[k]);triples++;
        bool x=false,y=false,special=false;
        for(int p:{i,j,k}){
          x|=X.count(names[p])!=0;
          y|=Y.count(names[p])!=0;
          special|=names[p]=="ABBabb";
        }
        bool hit=!small.independent(j2);
        assert(hit==(x&&y&&special));
        hits+=hit;
        small.pop(c);
      }
      small.pop(a);
    }
    small.pop(0);
  }
  assert(singles==32 && pairs==496 && triples==4960 && hits==100);
  cout<<singles<<" singles and "<<pairs<<" pairs excluded, "<<hits<<" / "<<triples
      <<" triples pass the necessary test"<<endl;
}
int main(){
  setup();
  nc=int(coords.size())+1;
  assert(nc==2534);
  listWords();
  assert(types[2].size()==2 && types[3].size()==4 && types[4].size()==5);
  assert(types[5].size()==16 && types[6].size()==32);
  for(auto &q:excluded)assert(types[5].count(q));
  for(auto &q:X)assert(types[6].count(q) && !Y.count(q));
  for(auto &q:Y)assert(types[6].count(q));
  marks();
  Basis b;
  law(b,A);law(b,B);
  for(int k=2;k<=5;k++)for(const string &q:types[k])
    if(!excluded.count(q))law(b,spell(q));
  phaseModel(b);
  for(auto &q:excluded)law(b,spell(q));
  six(b);
  cout<<"All partial-model checks passed. Ordinary extension remains open."<<endl;
}
