// codex-8e3d, #560.
constexpr int n=12;
#include "../../../burnside-star/code/Magnus.hpp"
#include <fstream>
#include <sstream>
#include <map>
void axpy(Row &a,const Row &b,int f){
 for(int i=0;i<nc;i++)a[i]=(a[i]+(f%5+5)*b[i])%5;
}
E word(const string &s){
 E v;
 for(char c:s){
   assert(c=='a'||c=='b');
   v=v*(c=='a'?A:B);
 }
 return v;
}
// First log coordinates at XY, XXY, XYY, XXXY, XXYY, XYYY.
// Ordinary Magnus variables, so the signs/offsets can differ from exponential coordinates.
const int pick[]={5,9,11,17,19,23};
Row labels(E const &x){
 Row r;
 E u=x;
 for(int k:pick)r.push_back(x.a[k]);
 for(int d=2;d<=4;d++){
   u=dotp(u,x);
   for(int j=0;j<6;j++)r[j]=(r[j]+(d%2?rec[d]:5-rec[d])*u.a[pick[j]])%5;
 }
 return r;
}
Row divided(const string &x,const string &y){
 // Compute xy^-1 in Z/25 through degree four by appending letters.
 int v[32]={};v[1]=1;
 for(char c:x)for(int j=15;j>0;--j){
   int k=2*j+(c=='b');v[k]=(v[k]+v[j])%25;
 }
 for(auto i=y.rbegin();i!=y.rend();i++)for(int j=1;j<=15;j++){
   int k=2*j+(*i=='b');v[k]=(v[k]+25-v[j])%25;
 }
 for(int j=2;j<32;j++)assert(v[j]%5==0);
 Row r;
 for(int j:pick)r.push_back(v[j]/5);
 return r;
}
map<int,Row> targets,totals;
void readcsv(const char *file){
 ifstream in(file); string line;
 getline(in,line);
 while(getline(in,line)){
   replace(line.begin(),line.end(),',',' ');
   istringstream f(line);
   int id,flag,zi,m,v,t,bound;string x,y;
   f>>id>>flag>>zi>>m>>v>>t>>bound>>x>>y;
   assert(f);
   if(bound!=12)continue;
   E r=word(x)*inv(word(y));assert(r.wt()>=6);
   targets[id]=logrow(r);totals[id]=divided(x,y);
 }
 assert(targets.size()==30);
}

int through(int deg){
 return count_if(coords.begin(),coords.end(),[&](int k){return len[k]<=deg;});
}
E mark(int i){return i==5?B:A*pw(B,i);}
// A trailing block of seven tags per slope records the weight and six labels.
void samples(Basis &b,int i,const E &x,int start,int remaining){
 Row r=fifth(x),l=labels(x);
 int off=through(8);
 r.resize(off);
 r.insert(r.end(),l.begin(),l.end());
 r.resize(nc);
 int tag=off+6+7*i;
 r[tag]=1;
 copy(l.begin(),l.end(),r.begin()+tag+1);
 b.add(r);
 for(int j=start;j<int(gen.size());j++){
    int cost=gen[j].s.size()-1;
    if(cost>remaining)break;
    E y=x;
    for(int k=1;k*cost<=remaining;k++){
      y=y*gen[j].e;
      samples(b,i,y,j+1,remaining-k*cost);
    }
 }
}
void moments(){
 int d=through(8);
 nc=d+6+42;
 Basis b;
 for(int i=0;i<6;i++)samples(b,i,mark(i),0,3);
 assert(b.depth()==57);
 for(int j:b.piv)assert(j<d+6);
 for(auto &[id,w]:targets){
    Row r=w;
    r.resize(d);
    Row l=totals[id];
    r.insert(r.end(),l.begin(),l.end());
    r.resize(nc);
    copy(l.begin(),l.end(),r.begin()+d+6+7+1);
    assert(!b.independent(r));
 }
 nc=coords.size();
}

// Sample a root minus its truncation through cut. For the first varying
// generator of degree > cut, root still equals that truncation.
void collect(Mat &out,const E &root,int start,int cost,int cut){
 for(int i=start;i<int(gen.size());i++){
  int w=int(gen[i].s.size())-1;
  if(cost+w>n-5)break;
  E x=root;
  for(int k=1;k<=4&&cost+k*w<=n-5;k++){
    x=x*gen[i].e;
    if(w<cut)collect(out,x,i+1,cost+k*w,cut);
    else{
      Mat m;grid(x,i+1,1,cost+k*w,m);
      Row base=fifth(root);
      for(Row &r:m){
         axpy(r,base,-1);
         out.push_back(move(r));
      }
    }
  }
 }
}

Mat shrink(Basis &b,const Mat &rows){
 int d=b.depth();
 b.add(rows);
 Mat out;
 for(int k=d;k<b.depth();k++)out.push_back(b.b[b.piv[k]]);
 b.pop(d);
 return out;
}
struct Prefix {
 Row tags,base;
 Mat changes;
};
vector<Prefix> prefixes;
void makePrefixes(){
 assert(gen[0].s=="ab"&&gen[1].s=="aab"&&gen[2].s=="abb"&&gen[3].s.size()==4);
 for(int i=0;i<125;i++){
   E x=A*B;
   int t=i;
   for(int j=0;j<3;j++){x=x*pw(gen[j].e,t%5);t/=5;}
   Mat m;grid(x,3,1,0,m);
   Row base=m.front();
   for(auto &r:m)axpy(r,base,-1);
   prefixes.push_back({labels(x),base,move(m)});
 }
}
bool nonzero(Row const&r){return any_of(r.begin(),r.end(),[](int c){return c!=0;});}
void exceptional(){
 // Slopes other than 1 have opposite weights and match through four.
 Basis b;
 for(int i:{0,2,3,4,5}){
   Mat m;collect(m,mark(i),0,0,4);b.add(m);
 }
 makePrefixes();
 Basis small=b;
 for(auto &p:prefixes){
   p.changes=shrink(b,p.changes);
   small.add(p.changes);
 }

 int count=0,cases=0,passed=0;
 for(auto &[id,w]:targets)if(nonzero(totals[id])){
   int seen=0,num=0;
   for(int k:{1,2})for(auto &p:prefixes)for(auto &q:prefixes){
      bool ok=true;
      for(int j=0;j<3;j++)
        if((k*(p.tags[j]-q.tags[j])+25)%5!=totals[id][j])ok=false;
      if(!ok)continue;
      ++seen;
      Row r=w;
      axpy(r,p.base,-k);axpy(r,q.base,k);
      if(small.independent(r))continue;
      ++num;
      int d=b.depth();
      b.add(p.changes);b.add(q.changes);
      assert(b.independent(r));
      b.pop(d);
   }
   assert(seen==250);

   ++count;cases+=seen;passed+=num;
 }
 assert(count==22&&cases==5500&&passed==32);
 cout<<"22 nonzero totals, "<<cases<<" pairs, "<<passed<<" needed fixed prefixes."<<endl;
}

Mat fixedLabel[6][5];
int leaves=0;
void scan(Basis &b,int i){
 if(i==6){
   for(auto &[id,r]:targets)if(!nonzero(totals.at(id)))assert(b.independent(r));
   ++leaves;return;
 }
 int d=b.depth();
 for(int j=0;j<5;j++){
   b.add(fixedLabel[i][j]);scan(b,i+1);b.pop(d);
 }
}
void zeroTotals(){
 // Project to degree 11. Preload a common enlargement allowing
 // arbitrary pairs matching through five, to speed up the label scan.
 nc=through(11);
 Basis b;
 for(int i=0;i<6;i++){
   Mat stable;
   collect(stable,mark(i),0,0,5);
   b.add(stable);
 }
 assert(b.depth()==141);
 for(int i=0;i<6;i++)for(int a=0;a<5;a++){
   Mat m;
   collect(m,mark(i)*pw(gen.front().e,a),1,0,4);
   fixedLabel[i][a]=shrink(b,m);
 }
 scan(b,0);
 assert(leaves==15625);
 cout<<"Eight zero totals excluded on "<<leaves<<" common-label choices."<<endl;
}
int main(int argc,char **argv){
 assert(argc==2);
 setup();nc=coords.size();readcsv(argv[1]);
 moments();
 exceptional();
 zeroTotals();
}
