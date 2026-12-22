// Copy of research/burnside-infinity/j2/search/Saturate.cpp (codex-2f29) with two changes by claude-3afe:
// the starting minimum is the shortest input word (it was the constant 42), the 42-letter report is gone,
// and a queued word keeps its full 128-bit masks, so the cap may go up to 120 letters (it was 76).
// A sixth argument bounds the length of the roots used in the moves (the first argument bounds only the roots
// of the starting insertions).  With it the search stays inside G_L = <a, b | k^5, |k| <= L>.
// With SATURATE_MEET set and several input words, the program stops when the first word and another one reach
// the same cyclic word (they are then conjugate modulo the fifth powers used); the input words themselves are
// entered too in that mode.
// Further arguments: single longer roots that the moves may use as well.
// Search after a single fifth-power multiplication at any cyclic cut.
// Uses exact visited keys, unsigned 128-bit masks and a queue.
#include <set>
#include <tuple>
#include <cstdint>
#include <cassert>
#include <cstring>
#include <algorithm>
#include <iostream>
#include <vector>
#include <string>
#include <fstream>
using namespace std;
using B=unsigned __int128;
using I=uint64_t;
struct Word { B a,b;int n; };
B low(int n){return (B(1)<<n)-1;}
B rot(B v,int k,int n){return (v>>k)|((v<<(n-k))&low(n));}
int first(B v){assert(v);return I(v)?__builtin_ctzll(I(v)):64+__builtin_ctzll(I(v>>64));}
int anchor(Word s){
  B z=low(s.n);
  for(int j=0;j<s.n && (z&(z-1));j++){
    B t=z&rot(s.a,j,s.n);if(t)z=t;
    t=z&rot(s.b,j,s.n);if(t)z=t;
  }
  return first(z);
}
struct Row{B a,b;unsigned next,parent;unsigned char n,cut,p,k,turn,org;}; // org: the input word it comes from
vector<Row> q;
#ifndef TABLE_BITS
#define TABLE_BITS 23   // compile with -DTABLE_BITS=28 for searches of several hundred million words
#endif
constexpr int L=1<<TABLE_BITS;
unsigned table[L];
I moves=0,growths=0,ties=0,expanded=0,roots=0,tries=0,costs[128]={};
int cap,rootLen,best=42,freeGrowth;
bool meet=false; // set by the environment variable SATURATE_MEET: stop when the first input word meets another one
unsigned limit;
bool allrot,stopped=false;
vector<string> words;
vector<pair<string,int>> source;
Word unpack(const Row& r){ return {r.a,r.b,int(r.n)}; }
string show(Word s){
 string w;
 for(int i=0;i<s.n;i++)w+="BAba"[int((s.a>>i)&1)+2*int((s.b>>i)&1)];
 return w;
}
void path(unsigned id){
 auto& r=q[id];
 if(r.p==0)cout<<"seed "<<source[r.parent].first<<" at "<<int(r.cut)<<" on "<<words[source[r.parent].second]<<endl;
 else path(r.parent);
 cout<<int(r.cut)<<" "<<int(r.p)<<" "<<int(r.k)<<" shift "<<int(r.turn)<<" -> "<<show(unpack(r))<<endl;
}
void put(Word s,unsigned parent,int cut,int p,int k,const string* base=nullptr,int seed=0){
 if(s.n>cap || stopped)return;
 assert(s.n<=120);
 int turn=s.n?anchor(s):0;
 B a=rot(s.a,turn,s.n),b=rot(s.b,turn,s.n);
 I lo=I(a)^(I(a>>64)*0x100000001B3ULL),hi=I(b)^(I(b>>64)*0x9E3779B97F4A7C15ULL);unsigned top=unsigned(s.n);
 I h=(lo*0x9E3779B97F4A7C15ULL+hi)*0xC2B2AE3D27D4EB4FULL+top;
 h^=h>>23;h*=0xC2B2AE3D27D4EB4FULL;h^=h>>34;
 auto& slot=table[h&(L-1)];
 for(unsigned z=slot;z;z=q[z].next){
    const auto& r=q[z];
    if(r.a==a&&r.b==b&&r.n==s.n){
      int org=base?seed:q[parent].org;
      if(meet&&(r.org==0)!=(org==0)){   // the first input word and another one reach the same cyclic word
        cout<<"MEET at "<<show(s)<<"\nfirst path:"<<endl;path(z);
        cout<<"second path, ending with the move "<<cut<<" "<<p<<" "<<k<<" to the same word:"<<endl;
        if(base)cout<<"seed "<<*base<<" at "<<cut<<" on "<<words[seed]<<endl;else path(parent);
        exit(0);
      }
      return;
    }
 }
 if(base){parent=source.size();source.push_back({*base,seed});}
 unsigned id=q.size();unsigned char org=base?seed:q[parent].org;
 q.push_back({a,b,slot,parent,(uint8_t)s.n,(uint8_t)cut,(uint8_t)p,(uint8_t)k,(uint8_t)turn,org});
 slot=id;costs[s.n]++;
 if(s.n<best){best=s.n;cout<<"NEW "<<best<<" id "<<id<<endl;path(id);if(best==0)exit(0);}
 if(id>=limit)stopped=true;
}
I rev(I x){
#ifdef __clang__
 return __builtin_bitreverse64(x);
#else
 x=__builtin_bswap64(x);
 for(I d:{1,2,4}){I mask=~I(0)/((I(1)<<d)+1);x=((x&mask)<<d)|((x>>d)&mask);}
 return x;
#endif
}
static int extraMax=0; static set<tuple<int,I,I>> extra; // argv[7..]: longer roots allowed in the moves, with rotations and inverses
static int maxPeriod=1000; // argv[6]: only fifth powers of roots of at most this length are used in the moves
void expand(unsigned id){
 Word s=unpack(q[id]);int n=s.n; B mask=low(n);
 ++expanded;
 for(int m=1;2*m<n&&m<=max(maxPeriod,extraMax);++m){
   int req=max(m+1,(n+5*m-cap+1)/2-m);
   if(!freeGrowth)req=(3*m+1)/2;
   if(req+m>n)req=n-m; // whole-word matches can cyclically cancel after replacement
   B eq=mask^((s.a^rot(s.a,m,n))|(s.b^rot(s.b,m,n)));
   B z=eq;
   for(int d=1;d<req && z;d*=2)z&=rot(z,min(d,req-d),n);
   if(!z)continue;
   B start=eq==mask?B(1):z&~rot(eq,n-1,n);
   while(start){
     int i=first(start);start&=start-1;
     if(m>maxPeriod&&!extra.count({m,I(rot(s.a,i,n)&low(m)),I(rot(s.b,i,n)&low(m))}))continue;
     B stop=mask^rot(eq,i,n);
     int k=min({n,5*m,stop?m+first(stop):n});
     if(k<=2*m||(!freeGrowth&&2*k<5*m))continue;
     int r=5*m-k,nn=n-k+r;
     if(nn>cap&&k<n)continue;
     B A=rot(s.a,i,n),D=rot(s.b,i,n);
     auto suffix=[&](I x){B t=rev(x)>>(64-m);return (t|(t<<m)|(t<<(2*m)))&low(r);};
     B aa=((A>>k)<<r)|suffix(A),bb=((D>>k)<<r)|suffix(~D);
     if((r==0||k==n)&&nn>=2){
       int d=nn/2;
       I bad=(I(aa)^(rev(aa>>(nn-d))>>(64-d)))|(~I(bb)^(rev(bb>>(nn-d))>>(64-d)));
       int diff=__builtin_ctzll(bad|(I(1)<<d));
       nn-=2*diff;aa=(aa>>diff)&low(nn);bb=(bb>>diff)&low(nn);
     }
     if(nn>cap)continue;
     moves++;growths+=nn>n;ties+=nn==n;
     put({aa,bb,nn},id,i,m,k);
   }
 }
}
void initial(const string&r,int j,int cut){
 const auto& w=words[j];int n=w.size();
 char buf[192];int l=0;
 auto add=[&](char c){
    if(l&&(buf[l-1]^32)==c)l--;else buf[l++]=c;
 };
 for(int k=0;k<5;k++)for(char c:r)add(c);
 for(int k=cut;k<n;++k)add(w[k]);
 for(int k=0;k<cut;++k)add(w[k]);
 int i=0;while(i+1<l&&(buf[i]^32)==buf[l-1]){i++;l--;}
 ++tries;
 if(l-i>cap)return;
 B a=0,b=0;
 for(int k=l-1;k>=i;--k){a=(a<<1)|(buf[k]&1); b=(b<<1)|((buf[k]>>5)&1);}
 put({a,b,l-i},0,cut,0,0,&r,j);
}
void gen(string u,int n){
 if(n){for(char c:string("abAB"))if(u.empty()||c!=(u.back()^32))gen(u+c,n-1);return;}
 ++roots;
 for(int i=0;i<words.size();i++)for(int j=0;j<(allrot?words[i].size():1);j++)initial(u,i,j);
}
int main(int argc,char**argv){
 assert(argc>=6);
 rootLen=atoi(argv[1]);cap=atoi(argv[2]);allrot=atoi(argv[3]);freeGrowth=atoi(argv[4]);limit=atoi(argv[5]);
 if(argc>6)maxPeriod=atoi(argv[6]);
 meet=getenv("SATURATE_MEET")!=nullptr;
 for(int t=7;t<argc;t++){string r=argv[t],ri(r.rbegin(),r.rend());for(char&c:ri)c^=32;int m=r.size();assert(m<=60);extraMax=max(extraMax,m);
  for(const string& x:{r,ri})for(int j=0;j<m;j++){I a=0,b=0;for(int k=0;k<m;k++){char c=x[(j+k)%m];if((c|32)=='a')a|=I(1)<<k;if(c&32)b|=I(1)<<k;}extra.insert({m,a,b});}}
 assert(cap<=120&&rootLen<=12);q.reserve(limit+1);q.push_back({});
 string v;best=1000;while(cin>>v){assert(v.size()<=120);words.push_back(v);best=min(best,(int)v.size());}
 if(meet)for(int j=0;j<(int)words.size();j++){const string&w=words[j];B a=0,b=0;static const string none="input";
   for(int k=(int)w.size()-1;k>=0;--k){a=(a<<1)|(w[k]&1);b=(b<<1)|((w[k]>>5)&1);}
   put({a,b,(int)w.size()},0,0,0,0,&none,j);}
 for(int n=1;n<=rootLen;++n)gen("",n);
 cout<<"roots "<<roots<<" tests "<<tries<<" seeds "<<source.size()<<endl;
 for(unsigned i=1;i<q.size()&&!stopped;++i){
  expand(i);
  if(i%2000000==0)cout<<"expanded "<<i<<" queued "<<q.size()-1<<endl;
 }
 for(int n=0;n<=cap;n++)if(costs[n])cout<<n<<" "<<costs[n]<<endl;
 cout<<(stopped?"LIMIT":"DONE")<<" expanded "<<expanded<<" moves "<<moves<<" growth "<<growths<<" ties "<<ties<<" minimum "<<best<<endl;
 return 0;
}
