// research/burnside-star/rank/TwoLines.cpp
// codex-2127, #754 and #761. All root lengths. See TwoLines.md for the reductions.
#include "../../burnside-5/code/shear/ExceptionalModel.hpp"

constexpr int m=42;
using V=array<unsigned char,m>;
vector<int> cols;
int degree[m+1];
int lead(const V &v){
  for(int i=0;i<m;i++)if(v[i])return i;
  return m;
}
V plusTimes(V x,const V &y,int t=1){
  for(int i=0;i<m;i++)x[i]=(x[i]+t*y[i])%5;
  return x;
}
struct Span {
  V rows[m]{};
  vector<int> piv;
  V reduce(V x)const{
    for(int i:piv)if(x[i]){
      int t=5-x[i];
      for(int j=i;j<m;j++)x[j]=(x[j]+t*rows[i][j])%5;
    }
    return x;
  }
  bool add(V x){
    x=reduce(x);
    int i=lead(x);
    if(i==m)return false;
    rows[i]=plusTimes({},x,rec[x[i]]);
    piv.insert(lower_bound(piv.begin(),piv.end(),i),i);
    return true;
  }
  void extend(const Span &b){for(int i:b.piv)add(b.rows[i]);}
};

// Log coordinates on D5/D13 in the partial group Q of S150.
V projectQ(const Basis &q,const E &l){
  Row r=project(l);
  for(int i=0;i<nc && len[coords[i]]<=12;i++)if(r[i]&&!q.b[i].empty()){
    int t=5-r[i];
    for(int j=i;j<nc && len[coords[j]]<=12;j++)r[j]=(r[j]+t*q.b[i][j])%5;
  }
  V v{};
  for(int j=0;j<m;j++)v[j]=r[cols[j]];
  return v;
}
V diff[m][2];
V shift(const V &x,int bit){
  V v{};
  for(int i=0;i<m;i++)if(x[i])v=plusTimes(v,diff[i][bit],x[i]);
  return v;
}
void normal(Span &s,const V &x){
  if(s.add(x))for(int bit:{0,1})normal(s,shift(x,bit));
}
void initAction(const Basis &q){
  for(int j=0;j<nc;j++)if(q.b[j].empty()&&len[coords[j]]<=12)cols.push_back(j);
  assert(cols.size()==m);
  degree[m]=13;
  for(int i=m-1;i>=0;i--){
    int k=coords[cols[i]];
    degree[i]=len[k];
    string w;
    for(int j=len[k]-1;j>=0;j--)w+="ab"[(k>>j)&1];
    E l=logarithm(lyndon(w)?bracket(w):pw(bracket(w.substr(0,w.size()/5)),5));
    V x=projectQ(q,l);
    assert(lead(x)==i && x[i]==1);
    // Solve the unitriangular system for Ad_a-1 and Ad_b-1.
    for(int bit:{0,1}){
      V v=projectQ(q,delta(l,bit));
      for(int j=i+1;j<m;j++)if(x[j])v=plusTimes(v,diff[j][bit],5-x[j]);
      assert(degree[lead(v)]>degree[i]);
      diff[i][bit]=v;
    }
  }
}

V target;
Span commutators,top,tails[5];
set<V> powers[5];
set<V> translates(const V &v,const Span &s){
  set<V> images{v};
  for(int k:s.piv){
    auto previous=images;
    for(const V &x:previous)for(int t=1;t<=4;t++)
      images.insert(plusTimes(x,s.rows[k],t));
  }
  return images;
}
struct Family {
  Span coarse;
  vector<Span> fine;
};
vector<Family> lines[5];
void record(const V &x){
  assert(degree[lead(x)]>=8);
  for(int bit:{0,1})normal(commutators,shift(x,bit));
}
E prefix(int slope,int i,int j){
  return A*pw(B,slope)*pw(bracket("abb"),i)*pw(bracket("abbb"),j);
}
void prepare(const Basis &q,int slope){
  Span gauge;
  for(string w:{"aaab","aabb","abbb"}){
    V u=projectQ(q,logarithm(comm(A*pw(B,slope),bracket(w))));
    for(int k=0;k<m;k++)if(degree[k]!=5)u[k]=0;
    gauge.add(u);
  }
  assert(gauge.piv.size()==2 && degree[2]==6);

  int count=0;
  for(int i=0;i<5;i++)for(int j=0;j<5;j++){
    E h=prefix(slope,i,j);
    V u=projectQ(q,logarithm(pw(h,5)));
    record(u);
    Span fixed,free,all;
    for(int k=0;k<m;k++)if(degree[k]>=6&&degree[k]<=8){
      // A representative with a new leading column, no choice of lift needed.
      int id=coords[cols[k]];
      const auto it=find_if(gen.begin(),gen.end(),[&](const W &z){return z.e.f()==id;});
      assert(it!=gen.end());
      V v=plusTimes(projectQ(q,logarithm(pw(h*it->e,5))),u,4);
      assert(degree[lead(v)]>=degree[k]+4);
      record(v);
      if(slope==1||slope==4){
        all.add(v);
        if(degree[k]==8){top.add(v);tails[slope].add(v);}
      }
      if(degree[k]==6)fixed.add(v);
      else normal(free,v);
    }

    if(slope==1||slope==4){
      // For every prefix on a diagonal, all degree-seven lift
      // changes already lie in its central degree-eight image.
      assert(tails[slope].piv.size()==1);
      for(int k:free.piv)assert(tails[slope].reduce(free.rows[k])==V{});
      auto orbit=translates(u,all);
      powers[slope].insert(orbit.begin(),orbit.end());
    }
    Family family;
    family.coarse=free;
    normal(family.coarse,u);
    for(int k:fixed.piv)normal(family.coarse,fixed.rows[k]);
    set<V> images;
    for(const V &v:translates(u,fixed))images.insert(free.reduce(v));
    for(const V &v:images){
      Span s=free;
      normal(s,v);
      family.fine.push_back(s);
    }
    count+=int(images.size());
    lines[slope].push_back(std::move(family));
  }
  assert(count==(slope==0?525:625));
}
bool contains(const Span &a,const Span &b,bool head=false){
  Span s=a;
  s.extend(b);
  if(head)s.extend(commutators);
  return s.reduce(target)==V{};
}
void pairs(){
  assert(commutators.piv.size()==6);
  for(auto &row:lines)for(auto &u:row)for(auto &s:u.fine)assert(s.reduce(target)!=V{});
  for(int d=0;d<5;d++)for(int e=d;e<5;e++){
    if(d==0&&e==0)continue;
    int coarse=0,heads=0,hits=0;
    for(auto &p:lines[d])for(auto &r:lines[e]){
      if(!contains(p.coarse,r.coarse))continue;
      coarse++;
      for(auto &s:p.fine)for(auto &t:r.fine)if(contains(s,t,true)){
        heads++;
        if(contains(s,t))hits++;
      }
    }
    cout<<" slopes "<<d<<","<<e<<" : "<<coarse<<" "<<heads<<" "<<hits<<endl;
    int expected=(d==0||d==e||(d==1&&e==4))?0:(d==2&&e==3?64:16);
    assert(coarse==expected && heads==expected && hits==0);
  }
}


// One class on d, two on e. Work modulo all degree-eight lift
// differences. This enlarges every allowed placement space.
void triples(int d,int e){
  assert(top.piv.size()==2);
  for(int i:top.piv)assert(degree[i]==12);
  Span head=commutators;
  head.extend(top);
  // A single C8 class on d with zero coefficient contributes
  // only commutators. Two coarse classes on e cannot then suffice.
  for(const auto &p:lines[e])for(const auto &r:lines[e])
    assert(!contains(p.coarse,r.coarse,true));
  // If either repeated class has zero coefficient, the two
  // remaining coarse spaces fail even with every top correction.
  for(const auto &p:lines[d])for(const auto &r:lines[e]){
    Span s=head;
    s.extend(p.coarse);
    s.extend(r.coarse);
    assert(s.reduce(target)!=V{});
  }
  set<V> first,second;
  for(V v:powers[d])first.insert(top.reduce(v));
  for(V v:powers[e])second.insert(top.reduce(v));
  assert(first.size()==621 && second.size()==621);

  // Normalize the coefficient on x to one. In the head we need
  // x + r*y + s*z = t*target for r,s,t nonzero.
  map<V,vector<V>> index;
  for(const V &z:second)for(int s=1;s<=4;s++)
    index[head.reduce(plusTimes({},z,s))].push_back(z);
  vector<pair<V,V>> ys;
  for(const V &y:second)for(int r=1;r<=4;r++)
    ys.emplace_back(y,head.reduce(plusTimes({},y,5-r)));
  int matches=0;
  for(const V &x:first){
    Span sx=top;
    normal(sx,x);
    for(int t=1;t<=4;t++){
      V residual=head.reduce(plusTimes(plusTimes({},target,t),x,4));
      for(const auto &[y,minusRY]:ys){
        auto it=index.find(plusTimes(residual,minusRY));
        if(it==index.end())continue;
        Span xy=sx;
        normal(xy,y);
        for(const V &z:it->second){
          matches++;
          Span all=xy;
          normal(all,z);
          assert(all.reduce(target)!=V{});
        }
      }
    }
  }
  assert(matches==134400);
  cout<<"slopes "<<d<<e<<e<<" : "<<matches<<" head matches, zero placements"<<endl;
}

// The first differences start in degree 11 on these slopes.
// Consequently C_[a,b]-1 is the commutator of the two differences.
V bracketShift(const V &v){
  return plusTimes(shift(shift(v,1),0),shift(shift(v,0),1),4);
}
void placements(int d,int e){
  const Span &tail=tails[d];
  assert(tail.piv.size()==1 && degree[tail.piv.front()]==12);
  for(int s:{d,e})for(const V &v:powers[s])for(int k:{0,1})
    assert(degree[lead(shift(v,k))]>=11);

  // The two classes on e both have nonzero coefficient. Include
  // their possible degree-eight tails before rescaling.
  set<V> weighted;
  for(const V &v:powers[e])for(int t=1;t<=4;t++)
    weighted.insert(tail.reduce(plusTimes({},v,t)));
  assert(weighted.size()==3105);
  Span head=commutators;
  head.extend(tail);
  map<V,vector<V>> index;
  for(const V &v:weighted)index[head.reduce(v)].push_back(v);

  // Match weighted powers before the placement terms. For all
  // matches the b and commutator differences cancel between y,z.
  // Hence only differences of the two normalized measures enter.
  auto enumerate=[&](const V &x,const auto &visit){
    V a=shift(x,1),b=shift(a,1),c=bracketShift(x);
    for(int p=0;p<5;p++)for(int q=0;q<5;q++)for(int r=0;r<5;r++){
      V w=plusTimes(plusTimes(plusTimes({},a,p),b,q),c,r);
      visit(w,p,q);
    }
  };
  auto slot=[](int j){
    int code=coords[cols[j]];
    string name;
    for(int k=len[code]-1;k>=0;k--)name+="ab"[(code>>k)&1];
    return name;
  };
  assert(slot(31)=="aabababaabb" && slot(32)=="aabbababbab");
  // For each residual keep both projected coordinates for every
  // presentation on the opposite slope, after scaling by U_e.
  map<V,set<pair<int,int>>> residuals;
  set<V> bad;
  set<array<int,4>> quadruples;
  int matches=0;
  for(const V &y:weighted){
    V r=plusTimes(target,y,4);
    auto it=index.find(head.reduce(r));
    if(it==index.end())continue;
    for(const V &z:it->second){
      matches++;
      V sum=plusTimes(y,z);
      assert(shift(sum,1)==V{} && bracketShift(sum)==V{});
      V w=plusTimes(r,z,4);
      V by=shift(y,1);
      enumerate(y,[&](const V &v,int p,int q){
        V t=tail.reduce(plusTimes(w,v,4));
        residuals[t].emplace(q*by[31]%5,q*by[32]%5);
        if(p!=0 || q==0)bad.insert(t);
      });
    }
  }
  assert(matches==500 && residuals.size()==615);
  set<V> possible,common;
  for(const V &x:powers[d]){
    enumerate(x,[&](const V &v,int p,int q){
      V w=tail.reduce(v);
      possible.insert(w);
      assert(!bad.count(w));
      if(residuals.count(w)){
        assert(p==0 && q!=0);
        common.insert(w);
        V bx=shift(x,1);
        int a=q*bx[31]%5,b=q*bx[32]%5;
        for(auto [c,f]:residuals.at(w)){
          assert((f+e*c)%5==1 && (a*f-b*c-c*f-d)%5==0);
          assert((a*f-b*c)%5!=0);
          quadruples.insert({a,b,c,f});
        }
      }
    });
  }

  assert(possible.size()==745 && common.size()==15 && quadruples.size()==25);
  cout<<"singleton slope "<<d<<": 500 pairs, 15 residuals, 25 quadruples, moment tests passed"<<endl;
}

string freeReduce(const string &word){
  string r;
  for(char c:word){
    if(!r.empty() && (r.back()^32)==c)r.pop_back();
    else r.push_back(c);
  }
  return r;
}
string L(const string &s){
  if(s.size()==1)return s;
  for(size_t i=1;i<s.size();i++)if(lyndon(s.substr(i))){
    string x=L(s.substr(0,i)),y=L(s.substr(i));
    return freeReduce(inverseWord(x)+inverseWord(y)+x+y);
  }
  abort();
}
void products(Basis &q,const string &word){
  auto verify=[&](const vector<string> &roots,size_t length){
    string product;
    E value;
    set<int> slopes;
    for(const auto &root:roots){
      string w=freeReduce(root);
      for(int i=0;i<5;i++)product+=w;
      E h=spell(w),v=pw(h,5);
      assert(h.a[2] && q.independent(logrow(v)));
      slopes.insert(rec[h.a[2]]*h.a[3]%5);
      value=value*v;
    }
    assert((slopes==set<int>{1,4}));
    assert(!q.independent(logrow(inv(spell(word))*value)));
    string residual=freeReduce(inverseWord(word)+product);
    assert(residual.size()==length);
    cout<<roots.size()<<" fifths in Q, free residual "<<length<<endl;
  };
  string c=L("abb"),d=L("abbb"),u=L("aaabab"),v=L("aababb");
  string w=L("aabbab"),z=L("ababbb");
  auto C=[](const string &h,const string &g){return h+g+inverseWord(h);};
  string r="ab"+v+w+w+inverseWord(z),s="aB"+inverseWord(u)+v+z+z;
  string t="ab"+c+d+u+v+v+inverseWord(z),l="aB"+c+u+w;
  verify({r,C("bb",s),inverseWord(t),C("bb",l+l)},3494);

  string x="ab"+u,y="aB"+u,h="aB"+c+d+d+d+u+v+v+v;
  string f=L("aaab"),g=L("aab"),k=L("ab"),m8=L("aabababb"),n8=L("aabaabab");
  verify({C(f+f+f+c+c+c,inverseWord(x+m8+m8+m8)),C("b"+c+g,inverseWord(x)),
          C("bbb"+k,x+x),y+n8+n8+n8,C("bb",h+h),C("bbb"+k+k,h+h)},6500);
}

// For upper bounds check normal generation in the original Q, through 14,
// without using the action matrices or reducing modulo D13.
bool generates(Basis &q,const E &j,const vector<E> &words,int omit=-1){
  int level=q.depth();
  for(int i=0;i<int(words.size());i++)if(i!=omit)impose(q,logarithm(pw(words[i],5)));
  bool ok=!q.independent(logrow(j));
  q.pop(level);
  return ok;
}
void witness(Basis &q,const E &j,string labels,vector<string> words){
  assert(words.size()==labels.size());
  vector<E> roots;
  for(size_t i=0;i<words.size();i++){
    E u=spell(words[i]);
    int x=u.a[2],y=u.a[3];
    int d=x?rec[x]*y%5:(y?5:6);
    assert(d==labels[i]-'0');
    roots.push_back(u);
  }
  assert(generates(q,j,roots));
  for(int i=0;i<int(roots.size());i++)assert(!generates(q,j,roots,i));
  cout<<"essential laws "<<labels<<endl;
}
void examples(Basis &q,const E &j){
  witness(q,j,"5",{"AABAAbaaBaabb"});
  witness(q,j,"00",{"AABBabb","ABABBAbbAb"});
  witness(q,j,"111",{"AABBab","AABAAbabb","ABAbAbbab"});
  witness(q,j,"222",{"AABBAb","AAbABab","ABAbaBAbb"});
  witness(q,j,"333",{"AABAbb","AABAbaB","ABBAbABab"});
  witness(q,j,"444",{"AABabb","AABBaBAAb","ABABBaBAb"});
  vector<string> first={"AABBAbb","AABAbaBB","ABABBab","ABBaBab","AAbABabb"};
  vector<string> mixed={"","AABABB","AABBAb","AABAbb","AABabb"};
  for(int i=0;i<5;i++){
    string label=to_string(i);
    witness(q,j,label+"5",{first[i],"ABaBABab"});
    witness(q,j,label+"6",{first[i],"ABBabb"});
    if(i)witness(q,j,"0"+label+"0",{"AABBAbb",mixed[i],"ABABBAbbAb"});
  }
  witness(q,j,"122",{"AABABBAbaB","AABAbAbb","AABAbbabbAb"});
  witness(q,j,"131",{"AAbABAbab","AABABAbaBaaB","AABABAbabaBB"});
  witness(q,j,"232",{"AABABBaab","AABBabAAbb","AABAbabABB"});
  witness(q,j,"244",{"AABABAbaBBaB","AABAbABaB","AAbAbABaBabb"});
  witness(q,j,"343",{"AABBABAb","AAbAbbABab","AABABBaBBAb"});
  // Slopes 1,4. Each pair agrees in C7.
  E u=bracket("aaabab"),v=bracket("aababb"),t=bracket("aabaabab");
  E x=A*B*u,y=A*inv(B)*u;
  E z=A*inv(B)*bracket("abb")*pw(bracket("abbb"),3)*u*pw(v,3);
  assert(generates(q,j,{x,x*t,y,y*t,z}));
  assert(!generates(q,j,{x,x*t,y,y*t}));
  assert(!generates(q,j,{x,x*t,z}));
  assert(!generates(q,j,{y,y*t,z}));

  // Four actual laws also work. The extra short spelling has slope 1.
  E extra=spell("AABabbAbb");
  assert(extra.a[2] && extra.a[2]==extra.a[3]);
  vector<E> four={x*bracket("aabaabb"),y,z,extra};
  assert(generates(q,j,four));
  for(int i=0;i<4;i++)assert(!generates(q,j,four,i));

  // Sharpness in C5. Within each family all differences start in degree six.
  E h=prefix(1,4,1),k=prefix(2,4,0),w=bracket("aabbab");
  assert(generates(q,j,{h,h*w,k,k*u,k*w}));

  // A root with zero vector lies in D2. Normalize its degree-two
  // component then conjugate to remove degree three (see the note).
  Span zero;
  E c=bracket("ab");
  assert(projectQ(q,logarithm(pw(c,5)))==V{});
  for(string s:{"aaab","aabb","abbb"})
    normal(zero,projectQ(q,logarithm(pw(c*bracket(s),5))));
  assert(zero.piv.size()==3 && zero.reduce(target)!=V{});
  cout<<"Remaining witnesses and zero direction verified"<<endl;
}
int main(){
  setup();
  nc=int(coords.size());
  Basis q;
  shortLaws(q);
  assert(logOrder(q)==56);
  initAction(q);
  string word="aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
  E j=spell(word);
  target=projectQ(q,logarithm(j));
  assert(degree[lead(target)]==12);
  for(int d=0;d<5;d++)prepare(q,d);
  pairs();
  triples(1,4);
  triples(4,1);
  placements(1,4);
  placements(4,1);
  products(q,word);
  examples(q,j);
}
