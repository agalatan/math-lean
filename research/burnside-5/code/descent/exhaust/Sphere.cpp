// Sphere.cpp
#include "p18.h"
using U=uint64_t;
struct E{int lo; unsigned char d[16];};
E base[4][3125],blocks[4][5][125];
const char* letters="aAbB";
string unpack(U w,int n){string s(n,' ');while(n){s[--n]=letters[w&3];w>>=2;}return s;}
E pack(P p){E a{};for(int j=5;j>=1;j--)a.lo=5*a.lo+p[j];copy(p.begin()+6,p.begin()+19,a.d);return a;}
P get(int u,int i){P a{};while(u){a[i++]=u%5;u/=5;}return a;}
void setup(){
 init();
 for(int i=6;i<=18;i++)for(int j=6;j<i;j++)for(int t:T[i][j])assert(t>18);
 for(int c=0;c<4;c++){
   auto go=[c](P w){for(int i=0;i<((c&1)?4:1);i++)ins(w,1+(c>>1));return pack(w);};
   for(int j=0;j<3125;j++)base[c][j]=go(get(j,1));
   for(int m=0;m<5;m++)for(int j=0;j<(m==4?5:125);j++){
      E a=go(get(j,6+3*m));assert(a.lo==go(P{}).lo);blocks[c][m][j]=a;
   }
 }
}
inline E step(const E& s,int c){
 E r=base[c][s.lo];const unsigned char*d=s.d;
 for(int i=0;i<5;i++){
  int j=3*i;
  const auto&t=blocks[c][i][d[j]+5*d[j+1]+25*d[j+2]];
  for(int m=0;m<16;m++)r.d[m]+=t.d[m];
 }
 for(auto&q:r.d)q%=5;
 return r;
}
inline U hashE(const E& s){
 U a,b;memcpy(&a,s.d,8);memcpy(&b,s.d+8,8);
 U k=(a*0x9e3779b97f4a7c15ull)^(b*0x2545F4914F6CDD1Dull)^(s.lo*0x94d049bb133111ebull);
 k^=k>>32;k*=0xbf58476d1ce4e5b9ull; return k^(k>>32);
}
inline bool cut(U w,int n){
 for(int k=2;k<=8;k++){
  int m=5*k/2+1;
  if(n<m)break;
  if(!((w^(w>>(2*k)))&((1ull<<(2*(m-k)))-1)))return true;
 }
 return false;
}
constexpr int L=21;
inline int dig(U w,int i){return (w>>(2*(L-1-i)))&3;}
bool minimal(U w){
 for(int i=1;i<L;i++)if(dig(w,i)==dig(w,i-1)){
  for(int t:{1,-1}){
    int j=t==1?i:i-1;
    if(j+t<0||j+t>=L)continue;
    int a=dig(w,j),b=dig(w,j+t);assert((a^b)&2);
    for(int k=2;j+t*k>=0&&j+t*k<L;k++){
       int z=dig(w,j+t*k);int v=((z^a)&2)?(2+(z^b)):(z^a);
       if(v<dig(w,k))return false;
       if(v>dig(w,k))break;
    }
  }
 }
 return true;
}
constexpr int bits=25;
vector<unsigned> head(1u<<bits);
struct Row {U w;unsigned hash,next;};
vector<Row> rows(1);
long long cnt[2][22],hits=0;
int maxright=21;
template<int side>void search(const E &s,U w,int n,bool alt){
 cnt[side][n]++;
 if(!side&&n==L){
   if(!minimal(w))return;
   U h=hashE(s);auto &q=head[h&((1u<<bits)-1)];
   rows.push_back({w,(unsigned)(h>>32),q});q=(unsigned)rows.size()-1;return;
 }
 if(side){
   U h=hashE(s);auto q=head[h&((1u<<bits)-1)];
   while(q){
    auto r=rows[q];if(r.hash==(unsigned)(h>>32)&&((r.w^w)&3)!=0){
      hits++;string u=unpack(r.w,L),v=unpack(w,n);reverse(v.begin(),v.end());for(char&c:v)c^=32;cout<<u<<v<<'\n';
    }
    q=r.next;
   }
   if(n==maxright)return;
 }
 for(int c=0;c<4;c++){
   if(((w^c)&3)==1)continue;
   if(((w^c)&3)==0&&(alt||((w^(w>>2))&3)==0))continue;
   U u=4*w+c;if(cut(u,n+1))continue;
   search<side>(step(s,c),u,n+1,alt);
 }
}
int main(int argc,char**argv){
 if(argc>1)maxright=atoi(argv[1]);
 setup();
 rows.reserve(34000000);
 E s{};search<0>(step(step(s,0),2),2,2,false);
 cerr<<"left "<<cnt[0][L]<<" rows "<<rows.size()-1<<" "<<(float)clock()/CLOCKS_PER_SEC<<"s\n";
 for(int c:{2,3}){
   search<1>(step(s,c),c,1,true);
   search<1>(step(step(s,1),c),4+c,2,false);
   cerr<<"through "<<c<<" right "<<cnt[1][maxright]<<" hits "<<hits<<" "<<(float)clock()/CLOCKS_PER_SEC<<"s\n";
 }
 return 0;
}
