// Signed search at 38, 40 and 42 syllables. See Minimum.md for replay.
#include <atomic>
#ifdef _OPENMP
#include <omp.h>
#else
#include <chrono>
double omp_get_wtime(){
 return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
#endif
// Alternating syllable relations in the Havas-Wall-Wamsley R(2,5).
// Agent ID codex-2f29.
// x=x_1, y=x_2, x_j x_i = x_i x_j [x_j,x_i] for j>i.
// A word 1423 means x y^4 x^2 y^3. We use only cyclically reduced
// alternating lists starting with x. List lengths are even.
// g++ -O3 -std=c++17 -fopenmp Letters.cpp -o Letters
// OMP_NUM_THREADS=16 ./Letters 38 > letters38.txt
// Run also for 40 and 42. This scans weight <=42 using independent signs.
// Report every surviving representative for the follow-up check.
// The replay checks the representatives but skips the exhaustive search.
// Independently rescaling x,y, swapping, inverting and cyclically
// rotating preserve relator status both in R and in B. Each orbit
// has a lexicographic minimum with first two exponents 11.
// The HWW presentation is a mathematical input, not proved here.
// Source of the embedded data is agalatan/math-lean at 27fbc3ceea4e46ee5c5312c97a1ab97dc8f76cde,
// research/burnside-pentagon/hww.json (Apache-2.0), SHA-256
// 10648ff923fe8d017e90ab99468d390318b0231e40f72b43785e2760d1befd3d.
#ifdef NDEBUG
#error Run with assertions enabled.
#endif
#include <cstdint>
#include <vector>
#include <string>
#include <array>
#include <map>
#include <cstdlib>
#include <cctype>
#include <cassert>
#include <iostream>
#include <algorithm>
#include <sstream>
#include <set>
#include <ctime>
using namespace std;
using U=uint64_t;
using V=array<uint8_t,35>;
vector<int> rel[35][35];
const char *hww();
void readTable() {
 istringstream in(hww());
 string s;int cnt=0;
 while(getline(in,s)) {
  for(char& c:s) if(!isdigit(c)) c=' ';
  istringstream row(s); int j,i,k;
  if(!(row>>j>>i)) continue;
  assert(i>0&&i<j&&j<=34&&rel[j][i].empty());
  int prev=j+1;
  while(row>>k){
    assert(prev<=k&&k<=34); prev=k;
    if(i>=6) assert(i<=10&&j<=18&&k>=19);
    rel[j][i].push_back(k);
  }
  assert(!rel[j][i].empty()); cnt++;
 }
 assert(cnt==151);
}
// Full HWW multiplication. Slide one generator left via ji = ij[j,i].
// The subgroup from 6 has class <=2 with corrections in 19..34.
void append(V& v,int i){
 v[i]=(v[i]+1)%5;
 if(i>=6) {
  if(i<=10)for(int j=i+1;j<=18;j++) if(v[j])
   for(int k:rel[j][i])v[k]=(v[k]+v[j])%5;
  return;
 }
 int b=i+1;while(b<=34&&(!v[b]||rel[b][i].empty()))b++;
 if(b>34)return;
 V t=v;fill(v.begin()+b,v.end(),0);
 for(int j=b;j<=34;j++)for(int a=0;a<t[j];a++){
   append(v,j);for(int k:rel[j][i])append(v,k);
 }
}
bool exact(string s) {
 V v={};
 for(int i=0;i<int(s.size());i++)
  for(int j='0';j<s[i];j++)append(v,1+i%2);
 return v==V{};
}
// Mod generators 19..34, generators 6..18 commute. Cache the
// right product with the head, and conjugation of three tail blocks.
// Index 0 is padding. All coordinates fit one byte per digit at addition.
struct Q {array<uint8_t,19> d={};};
Q cache[2][4][3125];
int pack(const Q& q, int p, int e){
 int v=0;
 for(;p<=e;p++)v=5*v+q.d[p];
 return v;
}
const int blocks[4][2]={{2,5},{6,10},{11,14},{15,18}};
void setup(){
 for(int g=1;g<=2;g++)for(int b=0;b<4;b++){
  int p=blocks[b][0],e=blocks[b][1];
  int z=1; for(int j=p;j<=e;j++)z*=5;
  for(int key=0;key<z;key++){
   V v={};int u=key;
   for(int j=e;j>=p;j--){v[j]=u%5;u/=5;}
   append(v,g);
   // For tail block b, compute x_g^-1 block x_g.
   if(b>0)v[g]=(v[g]+4)%5;
   copy_n(v.begin(),19,cache[g-1][b][key].d.begin());
  }
 }
}
Q step(Q v,int g){
 auto& t=cache[g-1];
 const Q& a=t[0][pack(v,2,5)];
 const Q& b=t[1][pack(v,6,10)];
 const Q& c=t[2][pack(v,11,14)];
 const Q& d=t[3][pack(v,15,18)];
 v.d[1]=(v.d[1]+a.d[1])%5;
 for(int k=2;k<=5;k++)v.d[k]=a.d[k];
 for(int k=6;k<=18;k++)v.d[k]=(a.d[k]+b.d[k]+c.d[k]+d.d[k])%5;
 return v;
}
U signature(const Q& q){
 U h=0;
 for(int i=1;i<=18;i++)h=h*5+q.d[i];
 h ^= h>>25; h *= 0x9e3779b97f4a7c15ULL; h ^= h>>32;
 return h;
}
string inv(string s){reverse(s.begin(),s.end());for(char& c:s)c='5'-(c-'0');return s;}
// Normalize the first two exponents by signs so their costs are preserved.
// At most four letters can have cost 2. Some cyclic adjacent pair costs 1+1.
int recip[5]={0,1,1,4,4};
int heavy(const string& s){return count_if(s.begin(),s.end(),[](char c){return c=='2'||c=='3';});}
string canon(string s, set<string>* orbit=nullptr){
 string ans=s;
 for(string w:{s,inv(s)})for(int i=0;i<int(s.size());i++){
  string v=w.substr(i)+w.substr(0,i);
  int a[]={recip[v[0]-'0'],recip[v[1]-'0']};
  for(int j=0;j<int(v.size());j++)v[j]='0'+(v[j]-'0')*a[j%2]%5;
  if(orbit)orbit->insert(v);
  ans=min(ans,v);
 }
 return ans;
}
bool prune;
int n; atomic<U>* table;U mask,low;set<string> reps;
atomic<U> put{0},hits{0};
string digits(U code,int n){string v(n,'1');for(int i=n-1;i>=0;i--){v[i]+=code%4;code/=4;}return v;}
// Keep only halves which can be the prefix of a lexicographically
// minimal cyclic representative. Compare normalized internal subwords.
bool minimal(U code,int p){
 auto v='1'+digits(code,p);int n=v.size();
 for(int i=0;i<n;i++)for(int dir:{1,-1}){
   if(i+dir<0||i+dir>=n)continue;
   int a[]={recip[v[i]-'0'],recip[v[i+dir]-'0']};
   // Sign normalization preserves costs. The normalized pair can
   // begin with 2 or end in 2, so the first two comparisons matter.
   for(int j=0,k=i;k>=0&&k<n;j++,k+=dir){
    int u=(v[k]-'0')*a[j%2]%5, w=v[j]-'0';
    if(u<w)return false;
    if(u>w)break;
   }
 }
 return true;
}
// For a canonical list s=11..., split after the initial x:
// A = s[1..n] (starts y), C = s[n+1..2n-1], D = inv(x) inv(C).
// Then s = x A C is a relator iff A=D. Both lengths equal n.
// Store all admissible A (L=true), then query all D (L=false).
// The partial scan only skips 5 consecutive powers a b a b a.
// The skipped relator shortens in B by substitution from (ab)^5.
// Code digits are the exponents minus 1, two bits each.
// A fixed first digit 0 gives A at most 2n-2 bits. Its code+1
// occupies at most 2n-1 bits in the hash table, with 0 for empty.
// All collisions are retained and checked using all HWW coordinates.
template<bool L>void visit(Q v,U code,int p,int cost){
 if(cost>42-2*n)return;
 if(L&&prune&&p==4&&code==0)return;
 if(prune && p>=5 && (((code>>4)^code)&63)==0)return;
 if(L&&p<n&&(p==7||p==11||p==14||p==16)&&!minimal(code,p))return;
 if(p==5){
    #pragma omp task firstprivate(v,code,p,cost)
    {
      int g=1+((p+L)%2);
      for(int j=0;j<4;j++){
        v=step(v,g);visit<L>(v,4*code+j,p+1,cost+(j==1||j==2));
      }
    }
    return;
 }
 if(p==n){
  U h=signature(v), i=h&mask;
  if(L){
   if(!minimal(code,p))return;
   U blank=0, entry=(h&~low)|(code+1);
   while(!table[i].compare_exchange_strong(blank,entry,memory_order_relaxed)){
    blank=0; i=(i+1)&mask;
   }
   ++put;
  }else{

   for(;table[i];i=(i+1)&mask)if(!((h^table[i])&~low)){
    string s='1'+digits((table[i]&low)-1,n)+inv(digits(code,n).substr(1));
    if(heavy(s)<=42-2*n && canon(s)==s){
      hits++;
      if(exact(s)){
       #pragma omp critical
       {reps.insert(s);}
      }
    }
   }
  }
  return;
 }
 int g=1+((p+L)%2);
 for(int j=0;j<4;j++){
   v=step(v,g);if(p || j==(L?0:3))visit<L>(v,4*code+j,p+1,cost+(j==1||j==2));
 }
}
// A length k=5m/2 periodic substring with period m (m even)
// may be replaced by the inverse of the remaining half of the fifth
// power. As long as k<length, the new endpoints merge with the
// neighbours on both sides, strictly shortening the cyclic list.
// At k=5m/2-1 both merges yield a length-preserving substitution.
// If a merge vanishes, a longer match already gives a direct shortening.
bool direct(const string& s){
 int len=s.size();
 const string t=s+s;
 for(int m=2;m<=6&&5*m/2<len;m+=2){
  int overlap=5*m/2-m;
  for(int i=0;i<len;i++)
   if(t.compare(i,overlap,t,i+m,overlap)==0)return true;
 }
 return false;
}
vector<string> neutral(const string& s){
 int len=s.size();
 vector<string> out;
 for(int m=2;m<=6&&5*m/2<len;m+=2)for(int i=0;i<len;i++){
  int k=5*m/2-1;
  string v=s.substr(i)+s.substr(0,i);
  string r=v.substr(0,m);
  r=r+r+r+r+r;
  if(r.compare(0,k,v,0,k))continue;
  // v = u w, r = u t. Replace u by inverse(t) and combine
  // the two equal-generator pairs across the cyclic boundaries.
  string a=inv(r.substr(k)),b=v.substr(k);
  assert(a.size()>=2 && b.size()>=2);
  auto merge=[](char x,char y){
   int z=(x-'0'+y-'0')%5;
   assert(z!=0);
   return char('0'+z);
  };
  string q=merge(b.back(),a.front())+a.substr(1,a.size()-2)
           +merge(a.back(),b.front())+b.substr(1,b.size()-2);
  assert(q.size()==s.size());
  out.push_back(q);
 }
 return out;
}
int distanceToShortening(const string& s){
 set<string> seen{s};
 vector<pair<string,int>> queue{{s,0}};
 for(size_t i=0;i<queue.size();i++){
  auto [v,d]=queue[i];
  if(direct(v))return d;
  for(auto q:neutral(v))if(seen.insert(q).second)
   queue.push_back({q,d+1});
 }
 return -1;
}
// The only other moves used at length 32 are invertible substitutions
// on B and R. Fix y, send x to (xy)^sign, sign = 1 or -1.
// Its inverse fixes y and sends x to x^sign y^-1.
// Reduce powers of xy using (xy)^5=1 and then cyclically reduce.
string shear(const string& s,int sign){
 vector<pair<int,int>> word;
 auto push=[&](int factor,int power){
  if(!word.empty()&&word.back().first==factor){
   power=(power+word.back().second)%5;
   word.pop_back();
  }
  if(power)word.push_back({factor,power});
 };
 for(int i=0;i<int(s.size());++i){
  int power=s[i]-'0';
  if(i%2){push(2,power);continue;}
  power=(sign*power+5)%5;
  if(power<=2)for(int j=0;j<power;++j){push(1,1);push(2,1);}
  else for(int j=0;j<5-power;++j){push(2,4);push(1,4);}
 }
 while(word.size()>1&&word[0].first==word.back().first){
  auto t=word.front();
  word.erase(word.begin());
  push(t.first,t.second);
 }
 string v;
 for(auto t:word)v+=char('0'+t.second);
 // When the reduced image starts in y, interchange x and y.
 return v;
}
bool complete=true;
void report(){
 map<int,int> counts;
 for(const string &s:reps){
  assert(canon(s)==s && int(s.size())+heavy(s)<=42);
  ++counts[int(s.size())+heavy(s)];
  cout<<s<<'\n';
 }
 cerr<<2*n<<" pruned classes="<<reps.size();
 for(auto [d,k]:counts)cerr<<" weight"<<d<<"="<<k;
 cerr<<endl;
}
void audit(){
 // Signed canonical reduction of (xyXY)^5 (YXyx)^5. The internal
 // substring 1311441 in the first eight digits normalizes to 1214411.
 // Skipping the first two comparisons used to reject this prefix.
 const string s="11311441144114411441131144114411441144";
 assert(s.size()==38 && s.size()+heavy(s)==40);
 assert(exact(s) && canon(s)==s && direct(s));
 const string t=s+s;
 for(int i=0;i<38;i++)assert(t.compare(i,3,t,i+2,3)!=0);
 U code=0;
 for(int p=1;p<=19;p++){
  code=4*code+(s[p]-'1');
  assert(minimal(code,p));
 }
 // Exercise the compressed update on a deterministic sample of words
 // and compare it with the direct collector.
 uint32_t z=7;
 for(int i=0;i<128;++i){
  V v={};Q q={};
  for(int j=0;j<64;++j){
   z=z*1664525u+1013904223u;
   int g=1+(z>>31);
   append(v,g); q=step(q,g);
   assert(equal(q.d.begin(),q.d.end(),v.begin()));
  }
 }
}
int main(int argc,char**argv){
 readTable();setup();audit();
 if(argc==2 && string(argv[1])=="--replay"){
  map<int,set<string>> words;
  string s;
  while(cin>>s){
   assert(s.size()%2==0&&s.size()>=4&&s.size()<=42);
   assert(s.find_first_not_of("1234")==string::npos);
   assert(exact(s));
   bool fresh=words[s.size()/2].insert(s).second;
   assert(fresh);
  }
  assert(!words.empty());
  for(auto& row:words){
   n=row.first; prune=n>14; reps=std::move(row.second);report();
  }
 }else{
  assert(argc==2); n=atoi(argv[1])/2;
  assert(n>=19&&n<=21);
  prune=n>14;
  mask=(U(1)<<(n==19?28:n==20?25:20))-1;
  low=(U(1)<<(2*n-1))-1;
  table=new atomic<U>[mask+1];
  double start=omp_get_wtime();
  #pragma omp parallel for schedule(static)
  for(U i=0;i<=mask;i++)table[i].store(0,memory_order_relaxed);
  #pragma omp parallel
  {
   #pragma omp single
   {
    visit<true>({},0,0,0);
    #pragma omp taskwait
    cerr<<"n="<<n<<" left="<<put<<" seconds="<<omp_get_wtime()-start<<endl;
    assert(put*10<(mask+1)*9);
    visit<false>({},0,0,0);
    #pragma omp taskwait
   }
  }
  cerr<<"checked="<<hits<<" sec="<<omp_get_wtime()-start<<endl;
  delete[] table;
  report();
 }
 if(!complete)return 1;
 return 0;
}

const char *hww(){return R"hww([
  [[2,1],[3]],
  [[3,1],[4]],
  [[3,2],[5]],
  [[4,1],[6]],
  [[4,2],[7,9,9,10,11,11,11,11,12,13,13,13,14,15,16,16,17,18,18,19,19,19,21,21,22,22,22,22,23,24,24,24,26,26,26,26,30,30,30,31,31,31,32,34]],
  [[4,3],[9,9,9,11,12,12,12,12,13,13,15,17,17,17,18,18,18,19,19,19,19,20,20,20,20,21,21,21,21,22,22,22,22,23,23,24,24,25,25,26,26,26,26,27,27,27,27,29,29,30,30,32,33,33,33,33]],
  [[5,1],[7]],
  [[5,2],[8]],
  [[5,3],[10,10,10,10,13,14,14,14,14,15,17,17,19,20,20,21,22,22,23,24,24,25,25,26,26,26,27,29,30,30,31,31,32,32,32,33]],
  [[5,4],[12,13,13,15,15,15,15,16,16,16,17,17,17,18,18,18,18,19,19,19,19,20,20,20,20,21,23,23,23,24,25,25,26,26,26,26,27,27,27,29,29,29,30,30,30,30,32,32,32,32,33]],
  [[6,1],[11,11,11,16,16,16,19,19,23,23,24,25,25,26,26,29,29,30,30,30,30,31,32,32,32,33,33,34,34]],
  [[6,2],[9,9,9,11,11,11,12,12,13,13,15,15,16,16,17,18,18,19,19,22,23,23,25,25,25,27,27,29,29,29,31,31,32,32,32,32,33,33,33,34]],
  [[6,3],[11,11,11,15,15,15,15,16,16,20,20,20,21,21,21,24,24,24,25,25,25,27,27,27,27,29,29,29,32,32,32,33,33,33]],
  [[6,4],[19,19,23,23,23,23,24,24,24,24,25,25,25,25,29,30,30,32,32,34]],
  [[6,5],[15,16,16,19,19,19,19,21,21,21,21,24,24,24,24,26,26,27,29,29,29,29,30,30,31,31,31,32,32,32,32,33,34,34,34]],
  [[7,1],[9]],
  [[7,2],[10,10,12,13,13,14,14,16,17,17,18,18,18,19,20,20,20,20,21,23,23,23,23,24,28,28,28,28,29,29,30,30,30,32,32,32,33,33,33,34,34,34,34]],
  [[7,3],[12,12,12,12,13,13,15,15,15,15,16,16,16,16,17,17,19,19,19,20,20,21,25,25,25,26,26,26,26,27,27,27,27,29,29,30,30,30,30,31,31,32,32,32,33]],
  [[7,4],[15,15,16,16,16,16,19,19,19,19,20,20,20,21,21,21,23,23,23,25,26,26,27,29,31,31,31,32,32,32,32,33,33,33,34,34,34,34]],
  [[7,5],[17,17,18,20,20,21,21,22,22,24,24,24,26,26,26,29,30,33,33,33,33]],
  [[7,6],[19,19,19,19,23,24,24,24,30,30,30,33,34,34,34]],
  [[8,1],[10]],
  [[8,2],[14,17,17,18,20,20,21,21,21,21,22,24,25,25,25,26,26,26,26,28,28,29,29,29,29,30,30,30,31,31,31,33,33,34]],
  [[8,3],[14,14,14,14,17,20,20,20,20,21,21,22,24,24,24,25,26,26,26,29,29,29,31,32,32,33,33,33]],
  [[8,4],[17,18,18,18,20,21,22,22,22,22,24,25,25,25,25,27,30,30,30,31,31,31,31,34,34]],
  [[8,5],[22,22,22,22,26,26,26,27,27,27,28,28,28,28,30,32,32,32,33,33,33,33,34,34]],
  [[8,6],[20,20,20,20,21,21,21,24,24,24,25,25,25,26,26,27,27,27,27,29,29,29,30,30,31,31,31,31,32,32,33,33,33]],
  [[8,7],[22,22,26,27,27,27,30,31,32,32,34,34,34,34]],
  [[9,1],[11]],
  [[9,2],[12]],
  [[9,3],[15,15,16,16,16,19,19,20,20,20,20,21,21,23,25,25,25,25,26,26,26,27,27,27,27,29,31,31,32,34,34]],
  [[9,4],[19,19,19,23,23,23,23,25,25,25,29,29,29,29,30,30,30,32,32,32,33,34]],
  [[9,5],[20,20,21,24,25,25,25,25,27,27,30,30,30,30,32,32,32,32,34]],
  [[9,6],[23,23,23,23,29,32,32,34,34,34,34]],
  [[9,7],[24,25,25,25,29,29,29,30,32,32,34,34,34]],
  [[9,8],[26,27,30,30,30,30,31,31,31,31,32,32,32,33,34,34,34]],
  [[10,1],[13]],
  [[10,2],[14]],
  [[10,3],[17,17,17,17,18,20,20,20,21,21,21,21,22,24,24,24,24,25,25,25,26,26,26,27,27,27,29,29,29,30,31,33,33,33,33,34,34,34]],
  [[10,4],[20,20,24,24,24,24,26,26,26,30,30,31,34,34]],
  [[10,5],[22,22,22,26,26,26,27,27,27,31,31,31,31,34]],
  [[10,6],[24,24,24,24,25,25,25,29,29,29,30,30,32,32,32,32,33]],
  [[10,7],[26,27,27,27,30,30,31,31,31,31,32,32,32,32,33,34,34]],
  [[10,8],[28,28,28,28,31,31,31,31,33,34,34,34]],
  [[10,9],[33,33,33,34,34]],
  [[11,1],[29,32]],
  [[11,2],[15,15,15,15,16,16,19,19,19,19,20,20,20,21,21,21,24,24,25,25,25,26,26,26,26,27,27,27,27,29,30,30,30,30,31,31,31,31,32,32,33,34]],
  [[11,3],[19,19,19,19,23,23,23,23,24,24,24,24,25,25,25,25,29,29,29,29,30,32,32,33,33]],
  [[11,4],[23,23,23,23,29,29,29,29,32,34,34]],
  [[11,5],[24,25,25,25,29,29,30,32,34,34]],
  [[11,7],[29,32]],
  [[11,8],[30,32,32,32,33,33,33,33]],
  [[11,10],[32,34,34,34,34]],
  [[12,1],[15]],
  [[12,2],[17,17,18,18,20,20,21,21,25,25,25,26,26,26,26,28,29,29,29,29,30,30,30,32,32,32,33,33,33,34,34,34]],
  [[12,3],[20,20,20,26,26,26,27,27,29,30,30,31,31,31,31,32,32,33,33,34]],
  [[12,4],[24,24,24,24,25,29,30,30,30,30,32,32,32,32,33,33,33]],
  [[12,5],[26,26,30,30,30,31,31,31,31,32,33,33,34]],
  [[12,6],[29,32,32,32,32,34,34]],
  [[12,7],[30,32,32,32,32]],
  [[12,8],[31,31,31,31,33,34,34,34]],
  [[12,9],[32,32,32,32,34,34,34,34]],
  [[12,10],[33,33]],
  [[13,1],[16]],
  [[13,2],[17]],
  [[13,3],[20,20,21,24,25,25,26,26,27,29,29,31,31,31,31,32,32,32,33,33,33,34,34,34]],
  [[13,4],[24,24,24,25,25,29,29,30,30,30,32,32,32,33,34,34,34,34]],
  [[13,5],[26,26,26,26,30,30,30,31,33,34,34,34]],
  [[13,6],[29,29,29,29,34,34,34,34]],
  [[13,7],[30,30,30,32,33,33,33,34,34,34]],
  [[13,8],[31,31,31,31,33,33]],
  [[13,9],[32,34,34]],
  [[13,10],[33,33,34]],
  [[14,1],[18]],
  [[14,2],[22,26,26,26,27,27,28,28,28,28,30,32,32,32,33,33,33,33,34]],
  [[14,3],[22,22,22,22,26,30,30,30,31,31,31,32,32,32,33,34,34,34]],
  [[14,4],[26,27,27,27,30,31,33,33,33,33,34,34]],
  [[14,5],[28,28,28,28,31,31,31,33,33,34,34,34,34]],
  [[14,6],[30,30,30,32,32,32,33,33,34]],
  [[14,7],[31,31,31,31,33,34,34,34]],
  [[14,9],[33,33]],
  [[15,1],[19]],
  [[15,2],[20,20,20,20,21,21,24,24,24,25,25,25,26,27,27,27,27,29,29,29,30,30,32,32,33,33,33,33,34,34,34]],
  [[15,3],[24,24,24,24,25,25,25,25,29,30,30,30,32,33,33,34,34,34,34]],
  [[15,4],[29,29,29,34]],
  [[15,5],[30,30,30,30,32,32,33,33,33,34,34,34]],
  [[15,7],[32,32,34]],
  [[15,8],[33,33,34,34,34,34]],
  [[15,10],[34,34]],
  [[16,1],[34,34]],
  [[16,2],[20,20,20,20,21,21,21,21,25,25,25,25,26,26,26,26,27,27,27,29,29,29,30,31,31,31,31,32,32,33,33,33,34,34,34,34]],
  [[16,3],[24,24,24,24,25,25,25,25,30,30,30,32,32,32,32,33,33,34]],
  [[16,4],[29,29,29,29,32,32,32,34,34]],
  [[16,5],[30,30,33,34]],
  [[16,7],[32,32,34]],
  [[16,8],[33,33,34,34,34,34]],
  [[16,10],[34,34]],
  [[17,1],[20]],
  [[17,2],[22,22,22,22,26,26,26,27,28,28,30,30,30,31,31,32,32,32,33,34,34,34,34]],
  [[17,3],[26,26,26,26,27,30,31,31,32,32,32,32,33,33,34]],
  [[17,4],[30,30,33,34,34,34]],
  [[17,5],[31,31,33,33,33,34,34,34]],
  [[17,6],[32,32,32,34,34]],
  [[17,7],[33,33,34,34,34,34]],
  [[17,9],[34,34]],
  [[18,1],[21]],
  [[18,2],[22]],
  [[18,3],[26,26,26,26,27,30,30,30,30,31,31,31,31,32,32,32,33,33,33,34,34]],
  [[18,4],[33,34,34]],
  [[18,6],[32,32,32,34,34]],
  [[18,7],[33,33,34,34,34,34]],
  [[18,9],[34,34]],
  [[19,1],[23]],
  [[19,2],[25,25,25,29,30,30,30,32,32,33]],
  [[19,3],[29,32,32,32,34]],
  [[19,5],[32,32,34,34]],
  [[20,1],[24]],
  [[20,2],[26,27,27,27,30,31,32,32,33,34]],
  [[20,3],[30,30,30,30,32,32,33,33,33,33]],
  [[20,4],[32,32,32,32,34,34,34,34]],
  [[20,5],[34,34,34,34]],
  [[21,1],[25]],
  [[21,2],[26]],
  [[21,3],[30,32,32,33,34,34]],
  [[21,4],[32,32,34,34,34,34]],
  [[21,5],[33,33,33,34]],
  [[22,1],[27]],
  [[22,2],[28]],
  [[22,3],[31,33,33]],
  [[22,4],[33,33,33,34,34]],
  [[23,2],[29,29,29,29,32,32,32,34,34,34,34]],
  [[24,1],[29]],
  [[24,2],[30,30,30,30,32,32,32,32,33]],
  [[25,2],[30,30,30,30,32,32,32,32,33,33,34]],
  [[25,3],[32,32,32,32,34,34]],
  [[25,5],[34,34,34]],
  [[26,1],[33,33,34]],
  [[26,2],[31,31,31,31,33,34]],
  [[26,3],[33,33,33,33,34]],
  [[26,4],[34,34,34,34]],
  [[27,1],[30]],
  [[27,2],[34,34,34]],
  [[27,3],[33,33,33,34,34]],
  [[27,4],[34,34,34]],
  [[28,1],[31]],
  [[29,2],[32,32,32,32,34]],
  [[30,1],[32]],
  [[30,2],[33,33,34,34,34]],
  [[31,1],[33]],
  [[32,2],[34,34]],
  [[33,1],[34]]
]
)hww";}
