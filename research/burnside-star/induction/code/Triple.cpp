// codex-2f29, local Star dependency experiment.
// Magnus, interpolation and collection adapted from codex-2127's
// research/burnside-star/code/StarSlopes.cpp. See Support.md for the argument.
// Run with assertions enabled and a 32 MiB stack.
#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#include <utility>
#include <map>
using namespace std;
constexpr int n=14, N=2<<n;
int len[N];
// a[0] holds the extra additive character, a[1] is unused.
// Entries 2 to N-1 are the nonconstant part of a truncated Magnus unit.
struct E{
 unsigned char a[N]={};
 int f() const{int i=2;while(i<N&&!a[i])i++;return i;}
 int wt()const{return len[f()<N?f():0];}
};
E A,B;
E operator*(E const&x,E const&y){
 E r;
 r.a[0]=(x.a[0]+y.a[0])%5;
 int m=y.f();
 unsigned short d[N]={};
 for(int i=2;i<N;i++)d[i]=x.a[i]+y.a[i];
 for(int i=x.f();i<N&&len[i]+len[m<N?m:0]<=n;i++)if(x.a[i]){
  int end=N>>len[i];
  for(int j=m;j<end;j++) if(y.a[j])d[((i-1)<<len[j])+j]+=x.a[i]*y.a[j];
 }
 for(int j=2;j<N;j++)r.a[j]=d[j]%5;
 return r;
}
E inv(E const&x){
 E y;y.a[0]=(5-x.a[0])%5;
 int m=x.f();
 for(int i=m;i<N;i++){
 int v=x.a[i];
 for(int k=1;k<len[i];k++)v+=x.a[i>>k]*y.a[(i&((1<<k)-1))+(1<<k)];
 y.a[i]=(5-v%5)%5;
 }
 return y;
}
E pw(E x,int k){
 if(k<0)return pw(inv(x),-k);
 E y;
 for(;k;k>>=1){if(k&1)y=y*x;if(k>1)x=x*x;}
 return y;
}
E comm(E const&x,E const&y){return inv(y*x)*(x*y);}
E ad(E const&x,E const&y){return x*y*inv(x);}
int rec[5]={0,1,3,2,4};
// A triangular generating sequence, with the extra tag ordered last.
// An independent new pivot enlarges the sequence. A pure nonzero tag
// means a relation contradicting lambda. Closure enforces powers and swaps.
struct Group{
 vector<E> b,bi;vector<int> pivot;bool bad=0;
 Group(){pivot.assign(N,-1);}
 bool add(E x){
  while(1){
   int i=x.f();
   if(i==N){if(x.a[0])bad=1;return false;}
   if(pivot[i]<0){
    E q=pw(x,rec[x.a[i]]);
    pivot[i]=b.size();b.push_back(q);bi.push_back(inv(q));return true;
   }
   int j=pivot[i];
   while(x.a[i])x=x*bi[j];
  }
 }
 void close(){
  for(int i=0;i<int(b.size())&&!bad;i++){
   int w=b[i].wt();
   if(5*w<=n)add(pw(b[i],5));
   for(int j=0;j<i&&!bad;j++)if(w+b[j].wt()<=n)add(comm(b[i],b[j]));
  }
 }
};

// Monomial ids use the leading bit as a sentinel. X=0, Y=1.
using Row=vector<unsigned char>;
vector<int> coords;
using Mat=vector<Row>;
// Ordinary row operations in log coordinates. The last coordinate
// is a tag. A zero projected vector with nonzero tag sets bad.
struct Space {
 Mat basis;
 bool bad=false;
 int rank=0;
 Space(){basis.resize(coords.size());}
 Row rem(Row r) const{
  int nc=coords.size();
  for(int j=0;j<nc;j++)if(r[j]){
    auto &b=basis[j];int t=r[j];if(b.empty())continue;t=5-t;
    for(int k=j;k<=nc;k++)r[k]=(r[k]+t*b[k])%5;
  }
  return r;
 }
 void add(Row r){
  int nc=coords.size();
  for(int j=0;j<nc;j++)if(r[j]){
    auto &b=basis[j];int t=r[j];
    if(b.empty()){
      for(int k=j;k<=nc;k++)r[k]=r[k]*rec[t]%5;
      b=std::move(r);rank++;return;
    }
    t=5-t;
    for(int k=j;k<=nc;k++)r[k]=(r[k]+t*b[k])%5;
  }
  if(r[nc])bad=true;
 }
};

struct W{string s;E e;};
vector<W> gen;
// Ordinary concatenation of positive augmentation terms (constant coefficient 0).
E dotp(E const&x,E const&y){
 E r;
 int m=y.f();
 unsigned short d[N]={};
 for(int i=x.f();i<N&&len[i]+len[m<N?m:0]<=n;i++)if(x.a[i]){
  int end=N>>len[i];
  for(int j=m;j<end;j++) if(y.a[j])d[((i-1)<<len[j])+j]+=x.a[i]*y.a[j];
 }
 for(int j=2;j<N;j++)r.a[j]=d[j]%5;
 return r;
}
Row logrow(E const&x){
 Row v(coords.size()+1);
 int j=0;for(int k:coords)v[j++]=x.a[k];
 v.back()=x.a[0];
 E r=x;
 for(int i=2;i*x.wt()<=n;i++){
  r=dotp(r,x);j=0;int t=i%2?rec[i]:5-rec[i];
  for(int k:coords){v[j]=(v[j]+t*r.a[k])%5;j++;}
 }
 return v;
}
bool lyndon(const string &s){
 for(size_t i=1;i<s.size();i++)if(s>=s.substr(i))return false;
 return true;
}
E bracket(const string&s){
 if(s.size()==1)return s=="a"?A:B;
 for(size_t i=1;i<s.size();i++)if(lyndon(s.substr(i)))return comm(bracket(s.substr(0,i)),bracket(s.substr(i)));
 abort();
}
void setup(){
 len[0]=100;
 for(int i=1;i<N;i++)len[i]=31-__builtin_clz(i);
 A.a[2]=1;B.a[3]=1;
 for(int i=2;i<N;i++){
  string w;for(int j=len[i]-1;j>=0;j--)w+=((i>>j)&1)?'b':'a';
  bool ordinary=lyndon(w),fifth=false;
  string v=w.substr(0,w.size()/5);
  if(!v.empty()&&w==v+v+v+v+v)fifth=lyndon(v);
  if(!ordinary&&!fifth)continue;
  if(len[i]>=5)coords.push_back(i);
  if(len[i]>=2&&len[i]<=n-4){
   E g=ordinary?bracket(w):pw(bracket(v),5);
   assert(g.f()==i && g.a[i]==1);
   gen.push_back({w,g});
  }
 }
}
int roots=0;
int which;vector<E> reps[7];
// Evaluate on a downward-closed interpolation grid. Changing one
// exponent by one finite difference costs at least weight(g)-d.
void rootsOf(E x,int start,int d,int cost,Space &s){
 roots++;
 E sq=dotp(x,x);
 E r=dotp(dotp(sq,sq),x);
 int rk=s.rank;
 s.add(logrow(r));
 if(rk<s.rank)reps[which].push_back(r);
 for(int i=start;i<(int)gen.size();i++){
  int w=gen[i].s.size()-d;
  if(cost+w>n-5*d)break;
  E y=x;
  for(int k=1;k<=4&&cost+k*w<=n-5*d;k++){
   y=y*gen[i].e;
   rootsOf(y,i+1,d,cost+k*w,s);
  }
 }
}
// Both entries have weight at least five, so the exact group commutator
// through degree 14 is 1 + x*y - y*x on augmentation parts.
Row logcomm(const E &x,const E &y){
 assert(x.wt()>=5 && y.wt()>=5);
 E p=dotp(x,y),q=dotp(y,x);
 Row r(coords.size()+1);
 int j=0;
 for(int k:coords)r[j++]=(p.a[k]+5-q.a[k])%5;
 return r;
}
// Modes 0,1 check lambda and lambda_star on U. Modes 2,3,4
// check chi, beta, beta_star on all of the marked group.

vector<Row> words(int mode){
 E L=ad(A,B),R=ad(inv(A),B),V[5];
 for(int i=0;i<5;i++)V[i]=pw(R,-i)*pw(B,-i)*L*pw(B,i-1)*pw(R,i+1);
 // b_i, c_i, d_i in slots 1,2,3. Uppercase in the note means inverse.

 Group h;
 if(mode>=2){
   const int chars[3][5]={{1,0,0,0,4},{0,1,0,4,0},{0,0,1,4,0}};
   for(int i=0;i<5;i++){
     E g=V[i];g.a[0]=chars[mode-2][i];h.add(g);
   }
 }else{
   const int tags[2][4]={{0,1,0,4},{0,0,1,4}};
   for(int i=0;i<5;i++)for(int j=1;j<=3;j++){
     E v=ad(pw(V[0],i),V[j]);
     v.a[0]=i*tags[mode][j]%5;
     h.add(v);
   }
 }
 h.close();
 assert(!h.bad);
 Mat parts;
 for(auto &e:h.b)if(e.wt()>=5)parts.push_back(logrow(e));
 cout<<"mode "<<mode<<" pivots="<<h.b.size()<<" intersection="<<parts.size()<<"\n";
 return parts;
}
// Weighted root exponents in the fixed Lyndon order. Repetitions encode
// binomial coefficients of the corresponding order.
using Key=vector<int>;
using Entries=map<Key,Row>;

struct Scan {
 const Space& quotient;
 Entries grid;
 Key key;
 void visit(const E& x,int start,int remaining){
   E sq=dotp(x,x);
   E r=dotp(dotp(sq,sq),x);
   grid.emplace(key,quotient.rem(logrow(r)));
   for(int i=start;i<(int) gen.size();i++){
     const int w=int(gen[i].s.size())-1;
     if(w>remaining)break;
     E y=x;auto saved=key.size();
     for(int k=1;k<=4&&k*w<=remaining;k++){
        y=y*gen[i].e;
        key.push_back(i);visit(y,i+1,remaining-k*w);
     }
     key.resize(saved);
   }
 }
 // The coefficient of a binomial monomial is the origin difference.
 Row diff(const Key& g)const{
   int d=g.size();assert(d<=4);
   Row out(coords.size()+1);
   for(int mask=0;mask<(1<<d);mask++){
     Key small;
     for(int j=0;j<d;j++)if(mask&(1<<j))small.push_back(g[j]);
     auto &v=grid.at(small);int c=((d-int(small.size()))%2?4:1);
     for(int j=0;j<int(out.size());j++)out[j]=(out[j]+c*v[j])%5;
   }
   return out;
 }
};

string monomial(const Key& g){
  string out;
  for(int j:g){if(!out.empty())out+="*";out+=gen[j].s;}
  return out;
}

void signature(const Space& q,const Space& ambient,int slope){
 Scan scan{q,{},{}};
 // Omit [a,b]. Its exponent has been set to zero by v_0 conjugation.
 scan.visit(A*pw(B,slope),1,9);
 Entries poly;
 int special=0;
 for(auto&kv:scan.grid)if(!kv.first.empty()){
   auto v=scan.diff(kv.first);
   int cost=0;
   for(auto i:kv.first)cost+=int(gen[i].s.size())-1;
   if(v==Row(v.size()))continue;
   assert(kv.first.size()<=2&&cost<=6);
   if(cost==6){
     special++;
     assert(v.back()!=0);
     assert(all_of(v.begin(),v.end()-1,[](int x){return x==0;}));
   }
   poly.emplace(kv.first,std::move(v));
 }
 cout<<"slope "<<slope<<" normalized_grid="<<scan.grid.size()
     <<" terms="<<poly.size()<<" top="<<special<<endl;
 // The non-tag rows are linear forms on the polynomial coefficients.
 // Compute their reduced row echelon form to expose the six equations.
 int width=poly.size();
 map<int, Row> rows;
 for(int u=0;u<int(coords.size());u++){
    Row row;for(auto&kv:poly)row.push_back(kv.second[u]);
    for(auto&kv:rows){
       int c=row[kv.first];if(!c)continue;
       for(int j=0;j<width;j++)row[j]=(row[j]+(5-c)*kv.second[j])%5;
    }
    int pivot=0;while(pivot<width&&!row[pivot])pivot++;
    if(pivot==width)continue;
    int factor=rec[row[pivot]];for(auto&v:row)v=v*factor%5;
    for(auto&kv:rows){
       int c=kv.second[pivot];if(!c)continue;
       for(int j=0;j<width;j++)kv.second[j]=(kv.second[j]+(5-c)*row[j])%5;
    }
    rows.emplace(pivot,row);
 }
 assert(rows.size()==6&&special>0);
 vector<string> keys;for(auto&kv:poly)keys.push_back(monomial(kv.first));
 auto display=[&](Row const&r){for(int j=0;j<width;j++)if(r[j])cout<<" "<<int(r[j])<<":"<<keys[j];cout<<endl;};
 for(auto &kv:rows){cout<<"zero";display(kv.second);}
 for(string v:{"aab","abb","aaab"}){
   auto index=find(keys.begin(),keys.end(),v)-keys.begin();
   Row unit(width);unit.at(index)=1;
   assert(rows.at(index)==unit);
 }
 // The residual tag uses the opposite sign from the character on U.
 Row tag;for(auto&kv:poly)tag.push_back((5-kv.second.back())%5);
 for(auto&kv:rows){
    int c=tag[kv.first];
    for(int j=0;j<width;j++)tag[j]=(tag[j]+(5-c)*kv.second[j])%5;
 }
 cout<<"value";display(tag);
 // One common functional for all slopes outside this mask. Keep the
 // same echelon basis for every root. No slope-specific row operations.
 Row amplitude;
 for(auto const& kv:poly){
    const auto v=ambient.rem(kv.second);
    amplitude.push_back((5-v.back())%5);
 }
 cout<<"ambient_value";display(amplitude);
}

int main(){
 setup();
 assert(coords.size()==2533 && gen.front().s=="ab");
 auto parts=words(0);auto star=words(1);
 Mat chars[]={words(2),words(3),words(4)};
 assert(parts.size()==153 && star.size()==153);
 Space powers[7];
 for(int j=0;j<7;j++){
   which=j;roots=0;
   // At degree 14 a root of weight >=3 makes no contribution.
   // In weight two there is only one possible leading bracket up to scaling.
   if(j==6)rootsOf(gen[0].e,1,2,0,powers[6]);
   else rootsOf(j==5?B:A*pw(B,j),0,1,0,powers[j]);
   assert(roots==(j==6?72:1354));
   assert(powers[j].rank==(j==6?72:1220));
   cout<<"type "<<j<<", grid "<<roots<<", rank "<<powers[j].rank<<endl;
 }

 E L=ad(A,B),R=ad(inv(A),B),V[5];
 for(int i=0;i<5;i++)V[i]=pw(R,-i)*pw(B,-i)*L*pw(B,i-1)*pw(R,i+1);

 Space total=powers[6];
 for(int i=0;i<6;i++)for(auto const& row:powers[i].basis)if(!row.empty())total.add(row);
 assert(total.rank==2507 && !total.bad);
 for(auto const& bits:chars){
    Space test=total;
    for(auto const& row:bits)test.add(row);
    cout<<"character "<<test.rank<<" "<<test.bad<<"\n";
    assert(test.rank==2516 && !test.bad);
 }
 for(int j=0;j<8;j++){
    Space test=total;
    for(auto row:chars[0]){row.back()=row[j];test.add(std::move(row));}
    cout<<"monomial "<<coords[j]<<" "<<test.rank<<" "<<test.bad<<"\n";
    assert(test.rank==2516 && test.bad==(coords[j]==63));
 }
 for(int mask:{35,37,39,43}){
   Space s=powers[6];
   for(int i=0;i<6;i++)if((mask>>i)&1)
     for(const auto &row:powers[i].basis)if(!row.empty())s.add(row);
   const int start=s.rank;
   Space h=s; vector<E> p;
   // Choose a basis of actual fifths modulo N_S.
   for(int i=0;i<6 && h.rank<2507;i++)if(!((mask>>i)&1)) for(auto &e:reps[i]){
     int rk=h.rank;h.add(logrow(e)); if(rk<h.rank)p.push_back(e);
     if(h.rank==2507)break;
   }
   assert(h.rank==2507 && h.rank-start==(int)p.size());
   Space z=s;
   for(const auto &row:parts)s.add(row);
   for(const auto &row:star)z.add(row);
   const int urank=s.rank;
   cout<<"mask "<<mask<<" P "<<start<<" reps "<<p.size()<<" U "<<urank<<" bad="<<s.bad<<endl;
   for(int i=0;i<int(p.size());i++)for(int j=0;j<i;j++)
      {auto row=logcomm(p[i],p[j]);s.add(row);z.add(row);}
   cout<<"after NN "<<s.rank<<" "<<s.bad<<endl;
   for(int i=0;i<5;i++){
      for(auto &e:p){auto row=logrow(comm(e,V[i]));s.add(row);z.add(row);}
      cout<<"after V_"<<i<<" "<<s.rank<<" "<<s.bad<<endl;
   }
   cout<<"star "<<z.rank<<" "<<z.bad<<endl;
   bool triple=mask==39||mask==43;
   assert(start==(triple?2487:2422));
   assert(urank==(triple?2505:2458));
   assert(s.rank==(triple?2511:2504));
   assert(s.bad==triple && z.bad);
   if(!triple){
     Space u=s;
     for(E const* g:{&A,&B}){
       for(auto &e:p)u.add(logrow(comm(e,*g)));
       cout<<"ambient "<<mask<<" "<<u.rank<<" "<<u.bad<<endl;
       assert(u.rank==2511&&!u.bad);
     }
     for(int j=0;j<5;j++)if(!(mask&(1<<j)))signature(s,u,j);
   }
 }
}
