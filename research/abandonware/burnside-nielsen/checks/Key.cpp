//  Burnside-Nielsen/Key.cpp
// Havas, Wall and Wamsley, Bull. Austral. Math. Soc. 10 (1974), 465-468.
// 1..34 are encoded in tables as '1'..'9','a'..'y'.
// g_j g_i = g_i g_j tail[j][i], all g_i^5 = 1.
#include <array>
#include <vector>
#include <iostream>
#include <string>
#include <algorithm>
#include <cstdlib>
using namespace std;
using W = array<int,35>;
constexpr int wt[]={0,1,1,2,3,3,4,4,4,5,5,6,6,6,6,7,7,7,7,8,8,8,8,9,9,9,9,9,9,10,10,10,11,11,12};
vector<int> tail[35][35];
int last[35];
void check(bool b){if(!b)abort();}
void table(){
 for(string s:{
  "213","314","325","416",
  "42799abbbbcdddefgghiijjjllmmmmnoooqqqquuuvvvwy","43999bccccddfhhhiiijjjjkkkkllllmmmmnnooppqqqqrrrrttuuwxxxx","517","528",
  "53aaaadeeeefhhjkklmmnooppqqqrtuuvvwwwx","54cddffffggghhhiiiijjjjkkkklnnnoppqqqqrrrtttuuuuwwwwx","61bbbgggjjnnoppqqttuuuuvwwwxxyy","62999bbbccddffgghiijjmnnppprrtttvvwwwwxxxy",
  "63bbbffffggkkkllloooppprrrrtttwwwxxx","64jjnnnnoooopppptuuwwy","65fggjjjjllllooooqqrttttuuvvvwwwwxyyy","719",
  "72aacddeeghhiiijkkkklnnnnossssttuuuwwwxxxyyyy","73ccccddffffgggghhjjjkklpppqqqqrrrrttuuuuvvwwwx","74ffggggjjjjkkklllnnnpqqrtvvvwwwwxxxyyyy","75hhikkllmmoooqqqtuxxxx",
  "76jjjjnooouuuxyyy","81a","82ehhikkllllmopppqqqqssttttuuuvvvxxy","83eeeehkkkkllmooopqqqtttvwwxxx",
  "84hiiiklmmmmoppppruuuvvvvyy","85mmmmqqqrrrssssuwwwxxxxyy","86kkkklllooopppqqrrrrtttuuvvvvwwxxx","87mmqrrruvwwyyyy",
  "91b","92c","93ffgggjjkkkkllnppppqqqrrrrtvvwyy","94jjjnnnnpppttttuuuwwwxy",
  "95kklopppprruuuuwwwwy","96nnnntwwyyyy","97oppptttuwwyyy","98qruuuuvvvvwwwxyyy",
  "a1d","a2e","a3hhhhikkkllllmoooopppqqqrrrtttuvxxxxyyy","a4kkooooqqquuvyy",
  "a5mmmqqqrrrvvvvy","a6ooooppptttuuwwwwx","a7qrrruuvvvvwwwwxyy","a8ssssvvvvxyyy",
  "a9xxxyy","b1tw","b2ffffggjjjjkkkllloopppqqqqrrrrtuuuuvvvvwwxy","b3jjjjnnnnooooppppttttuwwxx",
  "b4nnnnttttwyy","b5opppttuwyy","b7tw","b8uwwwxxxx",
  "bawyyyy","c1f","c2hhiikkllpppqqqqsttttuuuwwwxxxyyy","c3kkkqqqrrtuuvvvvwwxxy",
  "c4ooooptuuuuwwwwxxx","c5qquuuvvvvwxxy","c6twwwwyy","c7uwwww",
  "c8vvvvxyyy","c9wwwwyyyy","caxx","d1g",
  "d2h","d3kkloppqqrttvvvvwwwxxxyyy","d4oooppttuuuwwwxyyyy","d5qqqquuuvxyyy",
  "d6ttttyyyy","d7uuuwxxxyyy","d8vvvvxx","d9wyy",
  "daxxy","e1i","e2mqqqrrssssuwwwxxxxy","e3mmmmquuuvvvwwwxyyy",
  "e4qrrruvxxxxyy","e5ssssvvvxxyyyy","e6uuuwwwxxy","e7vvvvxyyy",
  "e9xx","f1j","f2kkkkllooopppqrrrrtttuuwwxxxxyyy","f3oooopppptuuuwxxyyyy",
  "f4ttty","f5uuuuwwxxxyyy","f7wwy","f8xxyyyy",
  "fayy","g1yy","g2kkkkllllppppqqqqrrrtttuvvvvwwxxxyyyy","g3ooooppppuuuwwwwxxy",
  "g4ttttwwwyy","g5uuxy","g7wwy","g8xxyyyy",
  "gayy","h1k","h2mmmmqqqrssuuuvvwwwxyyyy","h3qqqqruvvwwwwxxy",
  "h4uuxyyy","h5vvxxxyyy","h6wwwyy","h7xxyyyy",
  "h9yy","i1l","i2m","i3qqqqruuuuvvvvwwwxxxyy",
  "i4xyy","i6wwwyy","i7xxyyyy","i9yy",
  "j1n","j2ppptuuuwwx","j3twwwy","j5wwyy",
  "k1o","k2qrrruvwwxy","k3uuuuwwxxxx","k4wwwwyyyy",
  "k5yyyy","l1p","l2q","l3uwwxyy",
  "l4wwyyyy","l5xxxy","m1r","m2s",
  "m3vxx","m4xxxyy","n2ttttwwwyyyy","o1t",
  "o2uuuuwwwwx","p2uuuuwwwwxxy","p3wwwwyy","p5yyy",
  "q1xxy","q2vvvvxy","q3xxxxy","q4yyyy",
  "r1u","r2yyy","r3xxxyy","r4yyy",
  "s1v","t2wwwwy","u1w","u2xxyyy",
  "v1x","w2yy","x1y",
 }){
  auto dig=[](char c){return c<='9'?c-'0':10+c-'a';};
  int j=dig(s[0]),i=dig(s[1]); last[i]=max(last[i],j);
  for(unsigned h=2;h<s.size();h++){
   int k=dig(s[h]);check(k>j&&wt[k]>=wt[i]+wt[j]);tail[j][i].push_back(k);
  }
 }
 // Each g_3,...,g_34 occurs as a defining commutator.
 for(int k=3;k<=34;k++){
  bool found=false;
  for(int j=2;j<k;j++)for(int i=1;i<=2&&i<j;i++)
   if(tail[j][i]==vector<int>{k}&&wt[j]+1==wt[k])found=true;
  check(found);
 }
}
// Append g_i and collect. Generators of weight >12-wt[i] commute past it.
void append(W& v,int i){
 if(!last[i]){v[i]=(v[i]+1)%5;return;} int j=34;while(j>i&&wt[j]+wt[i]>12)--j;while(j>i&&!v[j])--j;
 if(j<=i){v[i]=(v[i]+1)%5;return;}
 W u=v;
 fill(v.begin()+i+1,v.begin()+j+1,0);
 v[i]=(v[i]+1)%5;
 // Collect the conjugated letters g_k tail[k][i].
 for(int k=i+1;k<=j;k++)for(int c=u[k];c--;){
  append(v,k);
  for(int t:tail[k][i])append(v,t);
 }
}
W mul(W v,const W& u){
 for(int i=1;i<=34;i++)for(int k=u[i];k--;)append(v,i);
 return v;
}
W gen(int i,int p=1){W v{};v[i]=p;return v;}
W swapfirst(int j,int i){W v=gen(i);append(v,j);for(int k:tail[j][i])append(v,k);return v;}
void overlaps(){
 for(int j=2;j<=34;j++)for(int i=1;i<j;i++){
  W t=swapfirst(j,i);check(mul(gen(j,4),t)==gen(i));check(mul(t,gen(i,4))==gen(j));
  for(int k=j+1;k<=34;k++)check(mul(gen(k),t)==mul(swapfirst(k,j),gen(i)));
 }
}
long tests=0;
void fifth(W& v,int i=1,int d=12){
 W z=v;for(int a=1;a<5;a++)z=mul(z,v);check(z==W{});tests++;
 for(int k=i;k<=34&&wt[k]<=d;k++)if(v[k]<4){
  v[k]++;fifth(v,k,d-wt[k]);v[k]--;
 }
}
// Split a prefix through g8 and six blocks of the normal class-two suffix.
// (p s)c = (p c)(c^{-1}s c). Cache both sorts of factors as needed.
W prefix[4][78125], block[4][6][3125];
W conjugates[4][9][5];
W low(int ix,int d,int i,int e){
 W& p=prefix[d][ix];
 if(!p[0]){
  if(ix==0)p[i]=e;
  else{
   int k=8,n=ix,q=1;
   while(n%5==0){--k;n/=5;q*=5;}
   int m=n%5;
   W& u=conjugates[d][k][m];
   if(!u[0]){
    u[i]=5-e;u[k]=(u[k]+m)%5;
    for(int l=0;l<e;l++)append(u,i);
    u[0]=1;
   }
   p=mul(low(ix-m*q,d,i,e),u);
  }
  p[0]=1;
 }
 return p;
}
void fast(W& v,char c,bool inverse){
 if(c=='.')return;
 check(c=='x'||c=='y'||c=='X'||c=='Y');
 int i=(c=='x'||c=='X')?1:2;
 int d=(i-1)+2*((c<'a')!=inverse), e=d<2?1:4;
 int index=0;
 for(int k=2;k<=8;k++)index=index*5+v[k];
 W w=low(index,d,i,e);w[1]=(w[1]+v[1])%5;
 for(int a=9;a<=34;a+=5){
  int b=min(35,a+5),ix=0;
  for(int k=a;k<b;k++)ix=5*ix+v[k];
  if(!ix)continue;
  W& u=block[d][(a-9)/5][ix];
  if(!u[0]){
   u[i]=5-e;
   copy(v.begin()+a,v.begin()+b,u.begin()+a);
   for(int l=0;l<e;l++)append(u,i);
   u[0]=1;
  }
  // All commutators internal to the suffix are central there.
  for(int k=a;k<=14;k++)if(u[k])for(int j=k+1;j<=18;j++)
   for(int t:tail[j][k])w[t]+=u[k]*w[j];
  for(int k=a;k<=34;k++)w[k]+=u[k];
 }
 for(int k=9;k<=34;k++)w[k]%=5;
 w[0]=0;v=w;
}
int main(int argc,char** argv){
 table();
 if(argc>1&&string(argv[1])=="--check"){
  overlaps();W v{};fifth(v);
  // Compare the cached algorithm to direct collection along a fixed walk.
  unsigned seed=1;
  for(int j=0;j<2048;j++){
   seed=1664525u*seed+1013904223u;
   int t=(seed>>16)&3;
   W z=v;fast(z,"xyXY"[t],false);
   for(int a=0;a<(t<2?1:4);a++)append(v,1+t%2);
   check(v==z);
  }
  cerr<<"Overlaps passed, "<<tests<<" fifth powers passed.\n";return 0;
 }
 string a,b;
 while(cin>>a>>b){
  W v{};
  for(auto it=a.rbegin();it!=a.rend();++it)fast(v,*it,true);
  for(char c:b)fast(v,c,false);
  for(int i=1;i<=34;i++)cout<<char('0'+v[i]);
  cout<<'\n';
 }
 return 0;
}
