// jsearch.cpp  (claude-7c94, task #552)
// Best-first search, with a cap on syllable length, for a derivation "w = 1 in B(2,5)" of a word w that is
// trivial in R(2,5). States are cyclic syllable words in C_5*C_5, stored as one representative per class under
// rotation, inversion, exchange of the generators and the power maps x->x^i, y->y^j.
//
// WHAT THE PROGRAM IMPLEMENTS (narrower than the moves one would want; see README, "Known limits"):
//   T  replace a window u by a word u' equal to u in R(2,5), |u|+|u'|<=34. Implemented only as: a direct table
//      lookup for windows of at most m syllables (m = first argument, 14 in the runs), and for longer windows
//      only replacements that do not lengthen the word. Lengthening replacements with a long right side are
//      NOT generated, and windows equal to the identity get no nonempty alternative.
//      Sound only GIVEN that every relation of R of at most 34 syllables holds in B
//      (research/burnside-infinity/routes/short/Minimum.md, conditional on search coverage).
//   P  insert the inverse fifth power of a prefix of a rotation, prefixes of at most 40 syllables (always sound).
//   A  x->x y^b, x->y^b x, y->y x^b, y->x^b y, applied to the stored representative ONLY. The set of A moves is
//      therefore not closed under the power maps the states are quotiented by: edges that need a rescaling
//      first are missing (always sound, but incomplete).
// A search stops at the first state of at most 34 syllables and names the ending: PROVED-UNCONDITIONAL (the
// empty word, reached by P and A only), CONDITIONAL-SHORT (a nonempty short word, by P and A only), CONDITIONAL-T
// (the path uses T). T moves are generated first and states are not revisited, so a conditional path can still
// hide an unconditional one: the program is not a search for unconditional proofs.
// CONSEQUENCE: the status FRONTIER-EMPTY (printed as EXHAUSTED before 23 December 2026) means that the frontier of THIS graph emptied under the cap. It is not a statement
// about all derivations by fifth powers, relations of R and automorphisms under that cap. Missing edges were
// exhibited in the review of PR #808 by codex-8e3d, codex-2f29 and codex-c94b.
// HWW data and the collector `append` are taken from routes/short/Parallel.cpp.
// g++ -O3 -std=c++17 -fopenmp jsearch.cpp -o jsearch
// ./jsearch <m> <threads> <jobs-file> [table-file]
// Job file: one job per line, `name cap maxstates word`; the word as in validWord below. The whole file is checked
// first; a malformed line stops the program (exit 2) before any job runs. maxstates is a soft limit: it is
// tested before each batch of expansions, so a run can end with somewhat more states (it then says LIMIT).
#include <bits/stdc++.h>
#include <parallel/algorithm>
#include <omp.h>
using namespace std;
typedef unsigned __int128 u128; typedef uint64_t U;
using V=array<uint8_t,35>; using W=vector<uint8_t>;
vector<int> rel[35][35];
#include "hww.inc"
void readTable(){
 istringstream in(hww()); string s; int cnt=0;
 while(getline(in,s)){
  for(char&c:s) if(!isdigit(c)) c=' ';
  istringstream row(s); int j,i,k;
  if(!(row>>j>>i)) continue;
  int prev=j+1;
  while(row>>k){ if(!(prev<=k&&k<=34)) abort(); prev=k; rel[j][i].push_back(k);}
  cnt++;
 }
 if(cnt!=151) abort();
}
void append(V&v,int i){
 v[i]=(v[i]+1)%5;
 if(i>=6){
  if(i<=10) for(int j=i+1;j<=18;j++) if(v[j]) for(int k:rel[j][i]) v[k]=(v[k]+v[j])%5;
  return;
 }
 int b=i+1; while(b<=34&&(!v[b]||rel[b][i].empty())) b++;
 if(b>34) return;
 V t=v; fill(v.begin()+b,v.end(),0);
 for(int j=b;j<=34;j++) for(int a=0;a<t[j];a++){ append(v,j); for(int k:rel[j][i]) append(v,k); }
}

// Fast right multiplication by x or y. H=<g6..g34> is normal of class two with g19..g34 central in it,
// so v*g = (head*g) * prod_blocks (g^-1 block g), all products after the head taken in H.
V HEADT[2][3125]; V PH[2][6][3125]; const int blk[6][2]={{6,10},{11,15},{16,20},{21,25},{26,30},{31,34}};
static inline void Hmul(V&a,const V&b){
 int corr[35]={0};
 for(int i=6;i<=10;i++) if(b[i]) for(int j=i+1;j<=18;j++) if(a[j]){ int q=a[j]*b[i]; for(int k:rel[j][i]) corr[k]+=q; }
 for(int t=6;t<=34;t++) a[t]=(a[t]+b[t]+corr[t])%5;
}
void initFast(){
 for(int i=6;i<=34;i++) for(int j=i+1;j<=34;j++) if(!rel[j][i].empty()){ if(!(i<=10&&j<=18)) abort(); for(int k:rel[j][i]) if(k<19) abort(); }
 #pragma omp parallel for collapse(2) schedule(dynamic,16)
 for(int g=1;g<=2;g++) for(int key=0;key<3125;key++){
  { V v={}; int u=key; for(int j=5;j>=1;j--){v[j]=u%5;u/=5;} append(v,g); HEADT[g-1][key]=v; }
  for(int b=0;b<6;b++){ int p=blk[b][0],e=blk[b][1]; int z=1; for(int j=p;j<=e;j++) z*=5; if(key>=z) continue;
   int ex[35]={0}; int u=key; for(int j=e;j>=p;j--){ex[j]=u%5;u/=5;}
   V v={}; for(int r=0;r<4;r++) append(v,g); for(int j=p;j<=e;j++) for(int r=0;r<ex[j];r++) append(v,j); append(v,g);
   for(int j=1;j<=5;j++) if(v[j]) abort();
   PH[g-1][b][key]=v; }
 }
}
static inline void fa(V&v,int g){
 int hk=0; for(int j=1;j<=5;j++) hk=5*hk+v[j];
 V r=HEADT[g-1][hk];
 for(int b=0;b<6;b++){ int k=0; for(int j=blk[b][0];j<=blk[b][1];j++) k=5*k+v[j]; if(k) Hmul(r,PH[g-1][b][k]); }
 v=r;
}
static inline int G(int c){return c>>2;} static inline int Ex(int c){return (c&3)+1;}
static inline int mk(int g,int e){return (g<<2)|(e-1);}
static inline void mulSyl(V&v,int c){int g=G(c)+1; for(int e=Ex(c);e>0;--e) fa(v,g);}
static inline void keyOf(const V&v,U&lo,U&hi){u128 k=0; for(int i=1;i<=34;i++) k=k*5+v[i]; lo=(U)k; hi=(U)(k>>64);}
static inline U mix(U x){x^=x>>32; x*=0x9e3779b97f4a7c15ULL; x^=x>>29; x*=0xbf58476d1ce4e5b9ULL; x^=x>>32; return x;}
struct E{U h,hw;};
int m; U N; E*T; uint32_t*IDX; const int IB=26;
static inline U packWord(const uint8_t*s,int len){U p=len|((U)G(s[0])<<4); for(int j=0;j<len;j++) p|=(U)(s[j]&3)<<(5+2*j); return p;}
static inline void unpack(U p,W&o){int len=p&15,g=(p>>4)&1; o.resize(len); for(int j=0;j<len;j++) o[j]=((g^(j&1))<<2)|((p>>(5+2*j))&3);}
static void dfs(const V&v,uint8_t*s,int len,E*&out){
 U lo,hi; keyOf(v,lo,hi); out->h=mix(lo); out->hw=(hi<<48)|packWord(s,len); ++out;
 if(len==m) return;
 int g=1-G(s[len-1]); V c=v;
 for(int e=0;e<4;e++){ fa(c,g+1); s[len]=(g<<2)|e; dfs(c,s,len+1,out);}
}
void buildTable(const char*file){
 N=0; for(int n=1;n<=m;n++) N+=8ULL<<(2*(n-1));
 T=(E*)malloc(N*sizeof(E)); if(!T) abort();
 FILE*f=file?fopen(file,"rb"):nullptr;
 if(f){ if(fread(T,sizeof(E),N,f)!=N) abort(); fclose(f); fprintf(stderr,"table loaded\n"); }
 else{
  U S=0; for(int n=3;n<=m;n++) S+=1ULL<<(2*(n-3));
  E*out=T; int savem=m; m=2;
  for(int g=0;g<2;g++){ V v={}; uint8_t s[16]; for(int e=0;e<4;e++){ append(v,g+1); s[0]=(g<<2)|e; dfs(v,s,1,out);} }
  m=savem; if(out!=T+40) abort();
  #pragma omp parallel for schedule(dynamic,1)
  for(int t=0;t<128;t++){
   int g=t>>6,e1=(t>>4)&3,e2=(t>>2)&3,e3=t&3; uint8_t s[16]={uint8_t((g<<2)|e1),uint8_t(((1-g)<<2)|e2),uint8_t((g<<2)|e3)};
   V v={}; for(int j=0;j<3;j++) mulSyl(v,s[j]);
   E*o=T+40+t*S; E*o0=o; dfs(v,s,3,o); if(U(o-o0)!=S) abort();
  }
  fprintf(stderr,"table enumerated: %llu words\n",(unsigned long long)N);
  __gnu_parallel::sort(T,T+N,[](const E&a,const E&b){return a.h<b.h||(a.h==b.h&&a.hw<b.hw);});
  if(file){ FILE*o=fopen(file,"wb"); if(o){fwrite(T,sizeof(E),N,o); fclose(o);} }
 }
 IDX=(uint32_t*)calloc((1ULL<<IB)+1,4);
 for(U i=0;i<N;i++) IDX[(T[i].h>>(64-IB))+1]++;
 for(U i=0;i<(1ULL<<IB);i++) IDX[i+1]+=IDX[i];
 fprintf(stderr,"table ready\n");
}
template<class F> static inline void lookup(const V&v,F f){
 U lo,hi; keyOf(v,lo,hi); U h=mix(lo); uint32_t a=IDX[h>>(64-IB)],b=IDX[(h>>(64-IB))+1];
 for(uint32_t i=a;i<b;i++) if(T[i].h==h&&(T[i].hw>>48)==hi) f(T[i].hw&((1ULL<<48)-1));
}
static void linPush(W&o,int c){
 if(!o.empty()&&G(o.back())==G(c)){int e=(Ex(o.back())+Ex(c))%5; if(e==0) o.pop_back(); else o.back()=mk(G(c),e);} else o.push_back(c);
}
static W cyc(const W&o){
 size_t a=0,b=o.size();
 while(b-a>=2&&G(o[a])==G(o[b-1])){int e=(Ex(o[a])+Ex(o[b-1]))%5; --b; if(e==0) ++a; else { W t(o.begin()+a,o.begin()+b); t[0]=mk(G(t[0]),e); return cyc(t);} }
 return W(o.begin()+a,o.begin()+b);
}
static W invw(const W&w){W o(w.rbegin(),w.rend()); for(auto&c:o) c=mk(G(c),5-Ex(c)); return o;}
static const int recip[5]={0,1,3,2,4};
static string canon(const W&w){
 int n=w.size(); if(n==0) return ""; if(n&1) abort();  /* an odd syllable count is a bug */
 string best,t(n,'0');
 for(int iv=0;iv<2;iv++){ W v=iv?invw(w):w;
  for(int i=0;i<n;i++){ int a0=recip[Ex(v[i])],a1=recip[Ex(v[(i+1)%n])];
   for(int j=0;j<n;j++) t[j]='0'+Ex(v[(i+j)%n])*((j&1)?a1:a0)%5;
   if(best.empty()||t<best) best=t; } }
 return best;
}
static W fromDigits(const string&s){W w; for(size_t j=0;j<s.size();j++) w.push_back(mk(j&1,s[j]-'0')); return w;}
// A word is one token in exactly one alphabet: letters a b A B, or letters x y X Y (read as a b A B), or digits
// 1-4 (alternating syllable exponents, starting with x). Anything else, or a mix, is an input error (review of
// PR #808: before, every letter other than a/A was read as b/B, so a word in x, y became a different word).
static bool validWord(const string&s){
 if(s.empty()) return false;
 auto all=[&](const char*set){ return s.find_first_not_of(set)==string::npos; };
 return all("abAB")||all("xyXY")||all("1234");
}
static W parseWord(const string&s){
 W o; if(isdigit((unsigned char)s[0])){ for(size_t j=0;j<s.size();j++) linPush(o,mk(j&1,s[j]-'0')); }
 else for(char ch:s){ int g=(ch=='a'||ch=='A'||ch=='x'||ch=='X')?0:1; linPush(o,mk(g,islower((unsigned char)ch)?1:4)); }
 return cyc(o);
}
static bool trivialR(const W&w){V v={}; for(int c:w) mulSyl(v,c); return v==V{};}
int cap;
struct Succ{string s; char tag;};
static void emit(const W&lin,vector<Succ>&out,unordered_set<string>&seen,char tag){
 W c=cyc(lin); if((int)c.size()>cap) return; string s=canon(c); if(seen.insert(s).second) out.push_back({s,tag});
}
static void mitm(const V&v,W&A,int depth,const W&u,const W&rest,vector<Succ>&out,unordered_set<string>&seen){
 if(!A.empty()){ W C;
  lookup(v,[&](U p){ unpack(p,C); W up; for(int c:A) linPush(up,c); for(int j=(int)C.size()-1;j>=0;j--) linPush(up,mk(G(C[j]),5-Ex(C[j])));
   if(up.size()>u.size()||up==u) return; W s=up; for(int c:rest) linPush(s,c); emit(s,out,seen,'T'); }); }
 if(depth==0) return;
 for(int g=0;g<2;g++){ if(!A.empty()&&G(A.back())==g) continue; V c=v;
  for(int e=1;e<=4;e++){ fa(c,g+1); A.push_back(mk(g,e)); mitm(c,A,depth-1,u,rest,out,seen); A.pop_back(); } }
}
static void expand(const string&st,vector<Succ>&out){
 out.clear(); unordered_set<string> seen; seen.insert(st);
 W w=fromDigits(st); int n=w.size();
 // T moves
 for(int i=0;i<n;i++){ V v={}; W u,rest,up;
  for(int L=1;L<=min(17,n-1);L++){ int c=w[(i+L-1)%n]; mulSyl(v,c); u.push_back(c);
   rest.clear(); for(int j=L;j<n;j++) rest.push_back(w[(i+j)%n]);
   if(v==V{}){ emit(rest,out,seen,'T'); continue; }
   int maxlen=34-L;
   lookup(v,[&](U p){ if((int)(p&15)>maxlen) return; unpack(p,up); if(up==u) return; W s=up; for(int c2:rest) linPush(s,c2); emit(s,out,seen,'T'); });
   if(L>m){ V vi={}; W ui=invw(u); for(int c2:ui) mulSyl(vi,c2); W A; mitm(vi,A,min(17-m,3),u,rest,out,seen); }
  } }
 // P moves
 for(int i=0;i<n;i++){ W rot(n); for(int j=0;j<n;j++) rot[j]=w[(i+j)%n];
  for(int p=1;p<=min(n,40);p++){ W ui=invw(W(rot.begin(),rot.begin()+p)); W s;
   for(int k=0;k<5;k++) for(int c:ui) linPush(s,c);
   for(int c:rot) linPush(s,c); emit(s,out,seen,'P'); } }
 // A moves
 for(int t=0;t<16;t++){ int b=(t&3)+1,kind=t>>2; W s;
  for(int c:w){ int g=G(c),e=Ex(c);
   for(int r=0;r<e;r++){
    if(kind==0){ if(g==0){linPush(s,mk(0,1)); linPush(s,mk(1,b));} else linPush(s,mk(1,1)); }
    if(kind==1){ if(g==0){linPush(s,mk(1,b)); linPush(s,mk(0,1));} else linPush(s,mk(1,1)); }
    if(kind==2){ if(g==1){linPush(s,mk(1,1)); linPush(s,mk(0,b));} else linPush(s,mk(0,1)); }
    if(kind==3){ if(g==1){linPush(s,mk(0,b)); linPush(s,mk(1,1));} else linPush(s,mk(0,1)); }
   } }
  emit(s,out,seen,'A'); }
}
int main(int argc,char**argv){
 if(argc<4){fprintf(stderr,"usage: jsearch <m> <threads> <jobs-file> [table-file]\n");return 2;}
 // claude-7c94 (review of PR #808): read and check the whole job file before the table is built. Each nonblank
 // line must be exactly four tokens: name, cap, maxstates, word; both numbers fully decimal and in range; the word
 // as in validWord. Any bad line stops the program with its line number, so no job runs on a misread word.
 struct Job{string name; int cap; long maxStates; string word;};
 vector<Job> jobList;
 { ifstream in(argv[3]); if(!in){fprintf(stderr,"input error: cannot open %s\n",argv[3]);return 2;}
   string line; int ln=0;
   auto num=[](const string&t,long lo,long hi,long&out){ if(t.empty()||t.size()>12) return false;
     for(char c:t) if(!isdigit((unsigned char)c)) return false; out=stol(t); return lo<=out&&out<=hi; };
   while(getline(in,line)){ ln++;
     istringstream ss(line); vector<string> tok; string t; while(ss>>t) tok.push_back(t);
     if(tok.empty()) continue;
     long c=0,ms=0;
     if(tok.size()!=4||!num(tok[1],2,10000,c)||!num(tok[2],1,4000000000L,ms)||!validWord(tok[3])){
       fprintf(stderr,"input error in %s line %d: need `name cap maxstates word`, cap 2..10000, maxstates >= 1, word in one alphabet (abAB, xyXY or digits 1-4)\n",argv[3],ln);
       return 2; }
     jobList.push_back({tok[0],int(c),ms,tok[3]}); }
   if(jobList.empty()){fprintf(stderr,"input error: no job in %s\n",argv[3]);return 2;} }
 m=atoi(argv[1]); int threads=atoi(argv[2]); omp_set_num_threads(threads);
 if(m<5||m>14) return 2;
 readTable(); initFast();
 { mt19937 rng(7); for(int it=0;it<3000;it++){ V a={},b={}; for(int j=0;j<40;j++){int g=1+(rng()&1); append(a,g); fa(b,g); if(a!=b) abort();} } fprintf(stderr,"fast multiplication agrees with the collector on 120000 steps\n"); }
 buildTable(argc>4?argv[4]:nullptr);
 { W t=parseWord("1111111111"); if(!trivialR(t)) abort(); W t2=parseWord("1111111112"); if(trivialR(t2)) abort();
   // every table word is found under its own key
   mt19937 rng(1); for(int it=0;it<1000;it++){ int len=1+rng()%m; W u; int g=rng()&1; for(int j=0;j<len;j++){u.push_back(mk(g,1+rng()%4)); g^=1;}
    V v={}; for(int c:u) mulSyl(v,c); bool ok=false; W x; lookup(v,[&](U p){unpack(p,x); if(x==u) ok=true;}); if(!ok) abort(); } }
 for(const Job&job:jobList){ const string&name=job.name,&word=job.word; long maxStates=job.maxStates; cap=job.cap;
  double t0=omp_get_wtime();
  if(!validWord(word)){ printf("RESULT %s INPUT-ERROR word must be in one alphabet: abAB, xyXY or digits 1-4\n",name.c_str()); fflush(stdout); continue; }
  W w0=parseWord(word);
  if(!trivialR(w0)){ printf("RESULT %s NOT-IN-K\n",name.c_str()); fflush(stdout); continue; }
  vector<string> st; vector<uint32_t> par; vector<char> tg; unordered_map<string,uint32_t> idx;
  vector<deque<uint32_t>> bucket(cap+1);
  string s0=canon(w0); st.push_back(s0); par.push_back(0); tg.push_back('S'); idx[s0]=0;
  int n0=s0.size(); long found=-1; const char*status="FRONTIER-EMPTY";
  if(n0>cap) status="START-ABOVE-CAP"; else if(n0<=34) found=0; else bucket[n0].push_back(0);
  vector<long> byLen(cap+1,0), doneLen(cap+1,0); if(n0<=cap) byLen[n0]++;
  long expanded=0; double last=t0;
  while(found<0){
   int L=-1; for(int l=0;l<=cap;l++) if(!bucket[l].empty()){L=l;break;}
   if(L<0) break;
   if((long)st.size()>=maxStates){status="LIMIT";break;}
   vector<uint32_t> batch; while(!bucket[L].empty()&&batch.size()<size_t(8*threads)){batch.push_back(bucket[L].front()); bucket[L].pop_front();}
   vector<vector<Succ>> res(batch.size());
   #pragma omp parallel for schedule(dynamic,1)
   for(size_t b=0;b<batch.size();b++){ string s=st[batch[b]]; expand(s,res[b]); }
   for(size_t b=0;b<batch.size()&&found<0;b++){ doneLen[L]++; expanded++;
    for(auto&x:res[b]){ if(idx.count(x.s)) continue; uint32_t id=st.size(); idx[x.s]=id; st.push_back(x.s); par.push_back(batch[b]); tg.push_back(x.tag);
     int l=x.s.size(); if(l<=34){found=id;break;} byLen[l]++; bucket[l].push_back(id); } }
   double now=omp_get_wtime();
   if(now-last>300){ last=now; fprintf(stderr,"%s: %ld states, %ld expanded, front length %d, %.0f s\n",name.c_str(),(long)st.size(),expanded,L,now-t0); }
  }
  // claude-7c94 (review of PR #808): name the kind of ending. Only PROVED-UNCONDITIONAL is a proof in B(2,5).
  if(found>=0){ bool usedT=false; for(uint32_t x=found;x!=0;x=par[x]) if(tg[x]=='T') usedT=true;
   status = usedT ? "CONDITIONAL-T" : st[found].empty() ? "PROVED-UNCONDITIONAL" : "CONDITIONAL-SHORT"; }
  printf("RESULT %s canon=%s start=%d cap=%d %s states=%ld expanded=%ld time=%.0fs lengths:",name.c_str(),s0.c_str(),n0,cap,status,(long)st.size(),expanded,omp_get_wtime()-t0);
  for(int l=36;l<=cap;l+=2) printf(" %d:%ld/%ld",l,doneLen[l],byLen[l]);
  printf("\n");
  if(found>=0){ vector<uint32_t> path; for(uint32_t x=found;;x=par[x]){path.push_back(x); if(x==0)break;}
   for(int i=path.size()-1;i>=0;i--) printf("  %c %s\n",tg[path[i]],st[path[i]].c_str()); }
  fflush(stdout);
 }
}
