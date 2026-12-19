// Radius.cpp
#include "p18.h"
string alphabet="xXyY";
string rawtarget="YxyXYXyxYxyxYXyXYxyxYXyxYxyXYXyyxYYxyxYXyXYxyXYXyxYxyXYXyXYxyxYXyXXyxxYxyxxYxxyxYxyxYXXyxYxxyxYXXyxY";
string relstring="X Y Xy XY XXy XXY Xyy XYY XXyy XXYY XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY";
using U=uint64_t;
U pack(const P &z){
  U h=0;for(int j=5;j>=1;j--)h=h*5+z[j];
  for(int j=6;j<=18;j++)h|=U(z[j])<<(12+4*(j-6));
  return h;
}
P unpack(U h){
  P v{};U a=h&4095;for(int j=1;j<=5;j++){v[j]=a%5;a/=5;}assert(!a);
  for(int j=6;j<=18;j++)v[j]=(h>>(12+4*(j-6)))&15;
  return v;
}
inline U add(U a,U b){
  U r=a+b, mask=(r+0x3333333333333000ULL)&0x8888888888888000ULL;
  return r-(mask>>3)*5;
}
U transition[4][3125], conjtab[4][3][4096];
inline U step(U v,int j){
  return add(add(add(transition[j][v&4095],conjtab[j][0][(v>>12)&4095]),add(conjtab[j][1][(v>>24)&4095],conjtab[j][2][(v>>36)&4095])),v&0xffff000000000000ULL);
}
void pre(){
 init();
 for(int j=0;j<4;j++){
   P g=j<2?x:y;if(j%2)g=iv(g);
   for(U h=0;h<3125;h++)transition[j][h]=pack(unpack(h)*g);
   for(int k=0;k<3;k++)for(U code=0;code<4096;code++){
     if((code&15)>=5||((code>>4)&15)>=5||(code>>8)>=5)continue;
     auto a=unpack(code<<(12*k+12));
     conjtab[j][k][code]=pack(iv(g)*a*g);
     assert(!(conjtab[j][k][code]&4095));
   }
   for(int i=6;i<=18;i++)for(int k=6;k<=18;k++)assert(T[i][k].empty()||*min_element(T[i][k].begin(),T[i][k].end())>18);
   for(int i=15;i<=18;i++)for(int k=1;k<=2;k++)assert(T[i][k].empty()||*min_element(T[i][k].begin(),T[i][k].end())>18);
   for(int i=0;i<100;i++){
      P a{};for(int k=1;k<=18;k++)a[k]=(i*(k+1)+(i/5)*(k+2)+i/25)%5;
      assert(step(pack(a),j)==pack(a*g));
   }
 }
}
map<U,int> flow(const string&s){
 U v=0;map<U,int> m;
 for(int i=0;i<s.size();i++){
    int z=alphabet.find(s[i]);
    if(z<2)m[v]--;
    v=step(v,z);if(z<2)m[v]++;
 }
 assert(v==0);return m;
}
U inv(U v){return pack(iv(unpack(v)));}
template<int n>
void put(P&a,int i){
 P old=a;a[i]=(a[i]+1)%5;int j=i+1;
 while(j<=n&&(!a[j]||T[j][i].empty()))j++;
 if(j>n)return;
 fill(a.begin()+j,a.end(),0);
 for(;j<=n;j++)for(int k=0;k<old[j];k++) {put<n>(a,j);for(int l:T[j][i])if(l<=n)put<n>(a,l);}
}
template<int n>
P mult(P a,const string&s){
 for(char c:s){
  int i=alphabet.find(c);
  for(int j=0;j<(i%2?4:1);j++)put<n>(a,i/2+1);
 }
 return a;
}
string inverse(string s){reverse(s.begin(),s.end());for(char&c:s)c=alphabet[alphabet.find(c)^1];return s;}
template<int n>struct Lift{
 vector<P> source;
 P target;
 Lift(){}
 void init(const vector<string>&s,const string&t){
  for(auto&w:s)source.push_back(mult<n>(P{},inverse(w)));
  target=mult<n>(P{},inverse(t));
 }
 bool eq(int i,const string&u,const string&v){return mult<n>(source[i],v)==mult<n>(target,u);}
};
struct Record{unsigned path,prev;};
struct Ball{
  int bits;
  vector<U> keys;
  vector<unsigned> head;
  vector<Record> data;
  U total=0;
  Ball(int d,long long m):bits(d),keys(1ULL<<d,~0ULL),head(1ULL<<d,0){
    data.reserve(m+1);data.push_back({0,0});
  }
  inline U slot(U v)const{
   U h=v;h=(h^(h>>30))*0xbf58476d1ce4e5b9ull;h=(h^(h>>27))*0x94d049bb133111ebull;h^=h>>31;h>>=64-bits;
   while(keys[h]!=~0ULL&&keys[h]!=v)h=(h+1)&(keys.size()-1);
   return h;
  }
  void insert(U v,unsigned idx){
   U h=slot(v);if(keys[h]==~0ULL){keys[h]=v;total++;assert(total*10<keys.size()*9);}
   data.push_back({idx,head[h]});head[h]=data.size()-1;
  }
};
template<class Fn> void visit(const Fn&fn,U v,int r,int d,int j0,U path=1){
 fn(v,path);if(d>=r)return;
 for(int j=0;j<4;j++)if(j/2!=j0){
   auto t=step(v,j);
   visit(fn,t,r,d+1,j/2,path*4+j);
   if(d+1<r)visit(fn,step(t,j),r,d+2,j/2,path*16+j*5);
 }
}
string pathstr(U v){string t;while(v>1){t+=alphabet[v%4];v/=4;}assert(v==1);reverse(t.begin(),t.end());return t;}
int main(int argc,char**argv){
 pre();
 int h=9,k=17,bits=24,rot=1,pos=42;
 set<string> roots;
 stringstream ss(relstring);
 for(string s;ss>>s;){
   assert(mult<34>(P{},s+s+s+s+s)==P{});
   for(int j=0;j<(rot?s.length():1);j++){
     string w=s+s+s+s+s;
     for(int i=0;i<w.size();i++)if(tolower(w[(i+w.size()-1)%w.size()])!=tolower(w[i]))roots.insert(w.substr(0,i));
     rotate(s.begin(),s.begin()+1,s.end());
   }
 }
 assert(mult<34>(P{},rawtarget)==P{});
 vector<string> rr(roots.begin(),roots.end());
 cerr<<"Root supports "<<rr.size()<<endl;
 auto at=rawtarget.substr(0,pos);
 auto needle=pack(mult<18>(P{},at));
 int cnt=0;
 for(int i=0;i<rawtarget.size();i++)if(tolower(rawtarget[(i+99)%100])!=tolower(rawtarget[i])&&needle==pack(mult<18>(P{},rawtarget.substr(0,i))))cnt++;
 assert(cnt==1&&flow(rawtarget)[needle]==1);
 cerr<<"target "<<pos<<" voltage "<<flow(rawtarget)[needle]<<" at "<<needle<<endl;
 Lift<22> M;M.init(rr,at);
 Lift<28> N;N.init(rr,at);
 
 int sh=2*h+1;assert(h<=10&&U(rr.size())<<sh<1ULL<<32&&k<=30);
 long long nw=0;visit([&](U x,U s){nw++;},0,h,0,-1);
 cerr<<"records "<<nw*rr.size()<<" start "<<clock()/(double)CLOCKS_PER_SEC<<"s"<<endl;
 Ball b(bits,nw*rr.size());
 for(int i=0;i<rr.size();i++){
    auto u=pack(mult<18>(P{},inverse(rr[i])));
    visit([&](U x,U path){b.insert(x,(unsigned(i)<<sh)+path);},u,h,0,-1);
 }
 cerr<<"Ball "<<b.total<<" at "<<clock()/(double)CLOCKS_PER_SEC<<"s"<<endl;
 long long count=0,hits=0,pass=0,pass2=0,pass3=0;
 auto needleInv=pack(mult<18>(P{},inverse(at)));
 int best=h+k+1;
 visit([&](U z,U path){
   count++;
   for(unsigned u=b.head[b.slot(z)];u;u=b.data[u].prev){
    unsigned code=b.data[u].path;
    int i=code>>sh;
    auto p=pathstr(path),q=pathstr(code&((1u<<sh)-1));
    if(p.size()+q.size()>=best)continue;
    hits++;
    if(!M.eq(i,p,q))continue;
    pass++;
    if(!N.eq(i,p,q))continue;
    pass2++;
    assert(false && "Unseparated Q28 hit");
   }
   if((count&((1<<22)-1))==0)cerr<<"progress "<<count<<" "<<hits<<" "<<pass<<" "<<pass2<<" "<<pass3<<" t="<<clock()/(double)CLOCKS_PER_SEC<<"s"<<endl;
 },needleInv,k,0,-1);
 assert(rr.size()==2022 && hits==29004 && pass==64 && pass2==0);
 cerr<<"bound "<<best<<" tests "<<count<<" "<<hits<<" "<<pass<<" "<<pass2<<" "<<pass3<<" t="<<clock()/(double)CLOCKS_PER_SEC<<"s"<<endl;
}
