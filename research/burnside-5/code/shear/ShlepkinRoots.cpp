// codex-8e3d, #697. See ../../notes/SHLEPKINTRANSFER.md.
#include "ExceptionalModel.hpp"
#include <fstream>
#include <sstream>

// Adapted from the affine high-coordinate solver in burnside-star/rank/Phases.cpp.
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
 int total=0,hits=0;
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
   for(size_t t=0;t<targets.size();t++){
     Row y=targets[t];subtract(y,c,1);
     if(!b.independent(y)){
       for(int id:labels[t])single.insert(id);
       assert(p[1]==2 && p[4]==3);
       hits++;
     }
   }
 }
 vector<set<int>> labels;
 set<int> single;
 void take(int id,const E &z){
   for(int k=1;k<=4;k++){
     Row r=remainder(base,logrow(pw(z,k)));
     size_t i=find(targets.begin(),targets.end(),r)-targets.begin();
     if(i==targets.size()){targets.push_back(r);labels.emplace_back();}
     labels[i].insert(id);
   }
 }
 void run(){
   for(int j=1;j<int(gen.size());j++){
     E g=gen[j].e;
     if(g.wt()>=5 && !base.b[lower_bound(coords.begin(),coords.end(),g.f())-coords.begin()].empty())continue;
     (g.wt()<=5?low:high).push_back(j);
   }
   assert(low.size()==7 && gen[low[0]].s=="aab" && gen[low[1]].s=="abb");
   E q=A;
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

   assert(targets.size()==60);
   assert(count_if(labels.begin(),labels.end(),[](auto &s){return s.count(29);})==4);
   int old=nc;nc=int(targets[0].size());
   solve(0,p);
   nc=old;
   assert(total==78125 && hits==12500 && gen[low[4]].s=="abbb");
   cout<<"Tested "<<total<<" prefixes, "<<hits<<" prefix and target matches"<<endl;
 }
};

// Construct actual roots. The second root, when present, occurs with
// sign +1 or -1. Only the first root is varied in the negative case.
struct Family{
  Basis &q;
  E p,r;
  int sign;
  vector<W> high;
  Mat basis;
  Row constant;
  int m;
  explicit Family(Basis &b,const E &p0,const E &r0=E(),int s=0):
      q(b),p(p0),r(r0),sign(s){
    for(auto &g:gen)if(g.e.wt()>=6){
      int j=int(lower_bound(coords.begin(),coords.end(),g.e.f())-coords.begin());
      if(q.b[j].empty())high.push_back(g);
    }
    constant=remainder(q,logrow(pw(p,5)*pw(r,5*sign)));
    m=int(constant.size());
    basis.resize(m);
    for(int k=0;k<width();k++){
      const auto &h=high[k%int(high.size())];
      Row v=remainder(q,k<int(high.size())?fifth(p*h.e):fifth(r*h.e));
      subtract(v,remainder(q,fifth(k<int(high.size())?p:r)),1);
      v.resize(m+width());
      v[m+k]=4;
      reduce(v,true);
    }
  }
  int width()const{return int(high.size())*(sign==1?2:1);}
  bool reduce(Row &v,bool insert){
    for(int j=0;j<m;j++)if(v[j]){
      if(!basis[j].empty()){subtract(v,basis[j],v[j]);continue;}
      if(insert){
        int t=rec[v[j]];
        for(auto &c:v)c=(c*t)%5;
        basis[j]=v;
      }
      return false;
    }
    return true;
  }
  bool match(const E &z,int id){
    Row v=remainder(q,logrow(z));
    subtract(v,constant,1);
    v.resize(m+width());
    if(!reduce(v,false))return false;
    E a=p,b=r;
    for(int k=0;k<width();k++)if(v[m+k]){
      const auto &h=high[k%int(high.size())];
      E &root=k<int(high.size())?a:b;
      root=root*pw(h.e,v[m+k]);
      if(!sign)cout<<id<<" "<<h.s<<"^"<<int(v[m+k])<<" ";
    }
    if(!sign)cout<<endl;
    E defect=pw(a,5)*pw(b,5*sign)*inv(z);
    assert(defect.wt()>=5 && !q.independent(logrow(defect)));
    return true;
  }
};

void upper(Basis &q,const map<int,E> &tests,const set<int> &central){
  E v=bracket("abb"),w=bracket("abbb");
  Family one(q,A),special(q,A*pw(v,2)*pw(w,3)),opposite(q,A*w,A*w,-1);
  vector<Family> plus;
  for(int j=1;j<=3;j++)plus.emplace_back(q,spell("Bab"),A*pw(v,j)*pw(w,5-j),1);
  array<int,6> count{};
  for(auto &[id,z]:tests){
    if(id<0)continue; // Conjugacy and inversion of a generator cover these in the note.
    if(central.count(id)){
      assert(one.match(z,id));count[0]++;continue;
    }
    if(id==29){
      assert(special.match(ad(pw(B,2),z),id));count[1]++;continue;
    }
    if(opposite.match(z,id)){count[2]++;continue;}
    int j=0;
    while(j<3&&!plus[j].match(z,id))j++;
    assert(j<3);
    count[3+j]++;
  }
  assert((array<int,6>{4,1,10,47,12,15}==count));
  cout<<"certificate counts";
  for(int t:count)cout<<" "<<t;
  cout<<endl;
}

// Precompute the commutator tests for an element in D12. On this layer
// all third differences vanish, so Ad(ab^j c^k) is quadratic in the
// two first differences (c=[a,b]). The returned pair denotes j,k with
// j=5 for the vertical direction b. Omit the zero exponent vector.
set<pair<int,int>> directions(Basis &q,const E &l){
  E a=delta(l,0),b=delta(l,1);
  Row x=remainder(q,project(a)),y=remainder(q,project(b));
  Row xy=remainder(q,project(delta(b,0))),yx=remainder(q,project(delta(a,1)));
  Row yy=remainder(q,project(delta(b,1)));
  set<pair<int,int>> result;
  for(int j=0;j<6;j++)for(int k=0;k<5;k++){
    Row d=j==5?y:x;
    if(j!=5){
      subtract(d,y,(5-j)%5);
      subtract(d,yy,(5-choose(j,2))%5);
      subtract(d,xy,(5-j)%5);
    }
    subtract(d,xy,(5-k)%5);
    subtract(d,yx,k);
    if(none_of(d.begin(),d.end(),[](auto v){return v!=0;}))result.insert({j,k});
  }
  return result;
}

// Fifth powers on H=<a,bab^-1>. Use the filtered letters a and z=a^-1 bab^-1
// with costs 1 and 2. Add D_m on the right, varying its generators separately.
Mat adjacentGrid(int m){
  E z=spell("AbaB");
  vector<W> ambient=gen;
  gen.clear();
  gen.push_back({"z",z});
  for(auto &t:ambient){
    int cost=int(t.s.size()+count(t.s.begin(),t.s.end(),'b'));
    if(cost>10 || t.s=="aaaaa" || t.s=="bbbbb")continue;
    E b=B;
    B=z;
    E u=bracket(t.s);
    B=b;
    assert(u.wt()==cost);
    gen.push_back({t.s,u});
  }
  sort(gen.begin(),gen.end(),[](auto &s,auto &t){return s.e.wt()<t.e.wt();});
  assert(gen.front().s=="z");
  // grid() reads the weight from the length field.
  for(auto &t:gen)t.s=string(t.e.wt(),'a');
  Mat rows;
  grid(A,0,1,0,rows);
  if(m==11)grid(z,1,2,0,rows);
  if(m<=10){
    // For each high generator only its first power is needed. The cost
    // paid for it leaves at most two for insertions into the H prefix.
    for(const auto &h:ambient)if(h.e.wt()>=m){
      int d=h.e.wt()-1;
      for(int i=0;i+d<=9;i++){
        E u=A*pw(z,i);
        rows.push_back(fifth(u*h.e));
        if(i+d+2<=9)rows.push_back(fifth(u*comm(A,z)*h.e));
      }
    }
  }
  gen=std::move(ambient);
  return rows;
}
void escape(Basis &q,Basis &zeros,const map<int,E> &tests,const set<int> &central){
  Basis pair=q;
  pair.add(adjacentGrid(11));
  assert(logOrder(pair)==55);
  for(auto &[id,w]:tests)assert(pair.independent(logrow(w)));
  for(auto &row:adjacentGrid(9))assert(!zeros.independent(row));
  E z=spell("AbaB"),k=pw(spell("AABBab"),5);
  for(int i=0;i<5;i++)for(int j=0;j<5;j++){
    E u=A*pw(z,i)*pw(comm(A,z),j);
    assert(!zeros.independent(fifth(u*k)));
  }
  Basis eight=q;
  eight.add(adjacentGrid(8));
  for(const auto &h:gen)if(h.e.wt()==8)
    impose(eight,logarithm(pw(A*h.e,5)));
  for(auto &[id,w]:tests)if(id>0){
    assert(zeros.independent(logrow(w))==!central.count(id));
    assert(!eight.independent(logrow(w)));
  }
  cout<<"Adjacent escape through class eight verified"<<endl;
}

int main(int argc,char **argv){
  assert(argc==2);
  setup();
  nc=int(coords.size());
  Basis q;
  shortLaws(q);
  assert(logOrder(q)==56);
  Basis d12=modDegree(q,12),zeros=q;
  Mat zero;
  grid(gen[0].e,1,2,0,zero);
  zeros.add(zero);
  assert(logOrder(zeros)==50);
  // S150 common pair, and representatives of its four closure classes.
  Basis shared=q;
  E g=A*bracket("abb")*inv(bracket("abbb"));
  impose(shared,logarithm(pw(g,5)));
  impose(shared,logarithm(pw(g*bracket("ababbabb"),5)));
  assert(shared.depth()==q.depth()+11);
  auto norm=[](int j){
    E h=comm(A,B),p;
    for(int t=0;t<5;t++)p=p*A*pw(h,(12-j-t)%5-2);
    return p;
  };
  vector<Basis> four;
  for(int j=1;j<5;j++){
    four.push_back(q);
    impose(four.back(),logarithm(comm(norm(0),norm(j))));
    assert(four.back().depth()==q.depth()+3);
  }
  assert(!q.independent(fifth(spell("aBAAbaBab"))));
  Solver search(q);
  set<int> split,noRoot,remaining,central;
  map<int,E> tests;
  auto inspect=[&](int id,const string &word){
    E z=spell(word),l=logarithm(z);
    Row r=project(l);
    assert(q.independent(r) && !d12.independent(r) && !shared.independent(r));
    Basis orbit=q;
    impose(orbit,l);
    int size=orbit.depth()-q.depth();
    int match=0;
    for(auto &b:four)if(!b.independent(r)){
      assert(size==3);
      match++;
    }
    assert(match<=1);
    if(match)split.insert(id);
    auto paths=directions(q,l);
    if(!zeros.independent(r)){
      assert(size==1 && paths.size()==30);
      central.insert(id);
    }else if(paths.empty()){
      assert(size==3);
      noRoot.insert(id);
    }else{
      assert(size==4 && paths.size()==1 && paths.begin()->first==0);
      int k=paths.begin()->second;
      E w=ad(pw(B,k),z);
      assert(!q.independent(logrow(comm(w,A))));
      search.take(id,w);
      remaining.insert(id);
    }
    assert(tests.emplace(id,z).second);
  };
  ifstream f(argv[1]);
  string line;
  assert(getline(f,line) && line.find("catalogue_id,")==0);
  assert(line.find(",signed_relator,changed_generators_relator,changed_length,")!=string::npos);
  while(getline(f,line)){
    stringstream ss(line);
    string id,word;
    assert(getline(ss,id,','));
    for(int i=1;i<=9;i++)assert(getline(ss,word,','));
    inspect(stoi(id),word);
  }
  assert(tests.size()==89 && split.size()==37 && noRoot.size()==47 && remaining.size()==38);
  assert((central==set<int>{250,251,1859,1893}));
  assert(includes(noRoot.begin(),noRoot.end(),split.begin(),split.end()));
  inspect(-1,"aBaabaaBabAABabaaBaabaBaabABAbABaabABAbABaab");
  inspect(-2,"BabaBAAbaBabaBAAbaBabaaBaabABAbaaBAbaaBAbABaabaa");
  assert(split.count(1)&&split.count(-1)&&split.count(-2));
  escape(q,zeros,tests,central);
  search.run();
  assert((search.single==set<int>{29}));
  upper(q,tests,central);
  auto show=[](const char *name,const set<int> &ids){
    cout<<name;
    for(int i:ids)if(i>0)cout<<" "<<i;
    cout<<endl;
  };
  show("Inherit S150",split);
  show("No nonzero direction",noRoot);
  show("Unique direction",remaining);
  show("Zero-vector powers",central);
  show("Single fifth among the unique directions",search.single);
}
