// Degree-12 verification. Build with assertions enabled.
#ifdef NDEBUG
#error Assertions required
#endif
#include <iostream>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <string>
using namespace std;
using Row=vector<uint16_t>;
using Mat=vector<Row>;
// Pivot rows are reduced modulo five. Delayed arithmetic adds at most 16 per pivot.
struct Span{
 Mat b; int n;
 Span(int N):b(N),n(N){}
 vector<int> freeCols() const{
  vector<int> f;for(int i=0;i<n;++i)if(b[i].empty())f.push_back(i);return f;
 }
 bool reduce(Row& v,bool add=false){
  static int inv[]={0,1,3,2,4};
  assert(int(v.size())==n&&n<=4000);
  bool nz=0;
  for(int i=0;i<n;i++){
   int c=v[i]%5;
   if(!c)continue;
   if(!b[i].empty()){
    const uint16_t *d=b[i].data();
    const int m=5-c;
    for(int j=i;j<n;j++)v[j]+=m*d[j];
   } else{
    nz=1;
    if(add){
     b[i]=v;
     for(int j=0;j<n;j++)b[i][j]=(b[i][j]%5)*inv[c]%5;
     return true;
    }
   }
  }
  for(auto& c:v)c%=5;
  return nz;
 }
 void add(const Mat&m){for(auto v:m)reduce(v,true);}
 Mat basis()const{Mat w;for(const Row&r:b)if(!r.empty())w.push_back(r);return w;}
 bool contains(Row v){return !reduce(v);}
 Mat project(const Mat&m,bool basis=true){
  auto f=freeCols();int k=f.size();
  Span s(k);
  Mat output;
  for(auto v:m){
   reduce(v);Row w;
   for(auto i:f)w.push_back(v[i]);
   if(basis)s.reduce(w,true);
   else output.push_back(w);
  }
  return basis?s.basis():output;
 }
};
vector<Mat> mats;
vector<unsigned> keys,first;
unsigned N;
int main(){
 FILE*fp=fopen("vectors.bin","rb");assert(fp);
 auto get=[&](){unsigned v;assert(fread(&v,4,1,fp)==1);return v;};
 N=get();int m=get();assert(m==69&&N==786); vector<unsigned> cnt;
 for(int i=0;i<m;i++)cnt.push_back(get());
 for(unsigned i=0;i<cnt[0];i++)keys.push_back(get());
 for(unsigned i=0;i<cnt[0];i++)first.push_back(get());
 for(int i=0;i<m;i++){
  Mat data;for(int j=0;j<int(cnt[i]);j++){
   Row r(N);for(auto&c:r){c=fgetc(fp);assert(c<5);};data.push_back(r);
  }
  if(i==0||i==68)mats.push_back(data);
  else {Span s(N);s.add(data);mats.push_back(s.basis());}
 }
 assert(keys.size()==89 && fgetc(fp)==EOF);
 fclose(fp);
 // Every choice of four lines, allowing arbitrary zero-vector factors.
 for (int j=0;j<6;j++)for(int k=j+1;k<6;k++){
   Span s(N);s.add(mats[1]);
   for(int i=0;i<6;i++)if(i!=j && i!=k)s.add(mats[2+i]);
   for(auto &t:mats[0])assert(!s.contains(t));
 }
 cout<<"Degree 12: 15 four-line supports excluded for all 89 rows."<<endl;
 // Test all five-line supports. First prefilter by choosing three fixed lines
 // and allowing unrestricted columns on the remaining two.
 for(int skip=0;skip<6;skip++){
  int S[5],pos=0;for(int j=0;j<6;j++)if(j!=skip)S[pos++]=j;
  int survivors=0;
  using Mask=__uint128_t;
  Mask eligible=0;
  for(int q=0;q<int(keys.size());q++)if(first[q]>6)eligible|=Mask(1)<<q;
  vector<Mask> sets[32];
  for(int bits=0;bits<32;bits++)if(__builtin_popcount(bits)==3){
    sets[bits].resize(125);
    Span P(N);P.add(mats[1]);int i[3],pos=0;
    for(int j=0;j<5;j++)if(bits>>j&1)i[pos++]=S[j];else P.add(mats[2+S[j]]);
    Mat T=P.project(mats[0],false);
    vector<Mat>Z[3];
    for(int j=0;j<3;j++)for(int k=0;k<5;k++)Z[j].push_back(P.project(mats[8+5*i[j]+k]));
    int M=T[0].size(),ix=0;
    for(auto&r:Z[0]){
     Span A(M);A.add(r);
     for(auto&w:Z[1]){
      Span B=A;B.add(w);
      for(auto&v:Z[2]){
       Span C=B;C.add(v);
       Mask ans=0;
       for(int q=0;q<int(keys.size());q++)if((eligible>>q&1)&&C.contains(T[q]))ans|=Mask(1)<<q;
       sets[bits][ix++]=ans;
      }
     }
    }
  }
  for(int j=0;j<3125;j++){
    int digits[5],p=j;
    for(int l=0;l<5;l++){digits[l]=p%5;p/=5;}
    Mask ans=eligible;
    for(int bits=0;bits<32&&ans;bits++)if(!sets[bits].empty()){
      int ix=0;for(int k=0;k<5;k++)if(bits>>k&1)ix=5*ix+digits[k];
      ans&=sets[bits][ix];
    }
    if(!ans)continue;
    survivors++;
    Span B(N);B.add(mats[1]);
    for(int l=0;l<5;l++)B.add(mats[8+5*S[l]+digits[l]]);
    for(int q=0;q<int(keys.size());q++)if(ans>>q&1)assert(!B.contains(mats[0][q]));
  }
  cout<<"Omitted line "<<skip<<". Of 3125 label assignments, "<<survivors
      <<" reached the last test for at least one of the 50 targets. Zero survivors."<<endl;
 }
 // The fourth matrix enlarges the span. Membership before adding it is
 // not a necessary condition. Count completed spans and hits per row.
 int visits6=0,visits9=0;
 vector<int> hits6(keys.size()),hits9(keys.size());
 for(bool specialPair:{false,true}){
  auto which=[&](int q){return first[q]==6 && ((keys[q]==250||keys[q]==251)==specialPair);};
 // For each extra line allow an arbitrary common degree-two prefix.
 // On the three other lines require matched through four.
 for(int skip=0;skip<6;skip++)if(skip!=1) for(int extra=0;extra<6;extra++)if(extra!=skip&&extra!=1){
  int i[4],pos=0;for(int j=0;j<6;j++)if(j!=1&&j!=skip&&j!=extra)i[pos++]=j;
  i[3]=extra;
  Span P(N);P.add(mats[1]);Mat targets=mats[0];
  if(specialPair){
    P.add(mats[8+5+4]);P.add(mats[8+5]);
    for(auto&t:targets)for(int j=0;j<N;j++)t[j]=(t[j]+mats[68][9][j]+4*mats[68][5][j])%5;
  } else P.add(mats[3]);
  Mat T=P.project(targets,false);
  vector<Mat>Z[4];
  for(int j=0;j<4;j++)for(int k=0;k<5;k++)Z[j].push_back(P.project(mats[(j==3?8:38)+5*i[j]+k]));
  int M=T[0].size();
  for(auto&r:Z[0]){
    Span A(M);A.add(r);
    for(auto&w:Z[1]){
      Span B=A;B.add(w);
      for(auto&v:Z[2]){
       Span C=B;C.add(v);
       for(auto&u:Z[3]){
        Span D=C;D.add(u);visits6++;
        for(int q=0;q<int(keys.size());q++)if(which(q)&&D.contains(T[q]))hits6[q]++;
       }
      }
    }
  }
 }
 }
 // Five lines at cost twelve and target order at least nine.
 for(int skip=0;skip<6;skip++) for(int extra=0;extra<6;extra++)if(extra!=skip){
  int i[4],pos=0;for(int j=0;j<6;j++)if(j!=skip&&j!=extra)i[pos++]=j;
  Span P(N);P.add(mats[2+extra]);
  Mat T=P.project(mats[0],false);
  vector<Mat>Z[4];
  for(int j=0;j<4;j++)for(int k=0;k<5;k++)Z[j].push_back(P.project(mats[38+5*i[j]+k]));
  int M=T[0].size();
  for(auto&r:Z[0]){
    Span A(M);A.add(r);
    for(auto&w:Z[1]){
      Span B=A;B.add(w);
      for(auto&v:Z[2]){
       Span C=B;C.add(v);
       for(auto&u:Z[3]){
        Span D=C;D.add(u);visits9++;
        for(int q=0;q<int(keys.size());q++)if(first[q]>=9&&D.contains(T[q]))hits9[q]++;
       }
      }
    }
  }
 }
 assert(visits6==2*5*4*625 && visits9==6*5*625);
 cout<<"Completed four-label spans: degree six "<<visits6<<", order >= 9 "<<visits9<<endl;
 vector<unsigned> pending6,pending9;
 for(int q=0;q<int(keys.size());q++){
   if(hits6[q]){
     assert(hits6[q]==12400);
     pending6.push_back(keys[q]);
     cout<<"Relaxed hits "<<keys[q]<<": "<<hits6[q]<<" (refined by Triples.cpp)"<<endl;
   }
   if(hits9[q]){
     assert(hits9[q]==3125);
     pending9.push_back(keys[q]);
     cout<<"Relaxed hits "<<keys[q]<<": "<<hits9[q]<<" (refined by Triangular.py)"<<endl;
   }
 }
 assert((pending6==vector<unsigned>{250,251}));
 assert((pending9==vector<unsigned>{1859,1893}));
 // On six matched pairs allow arbitrary labels on every line.
 Span up(N);
 for(int i=38;i<68;i++)up.add(mats[i]);
 vector<unsigned> remain;
 for(int i=0;i<89;i++)if(first[i]>=9&&up.contains(mats[0][i]))remain.push_back(keys[i]);
 for(unsigned k:remain)cout<<"Six-line relaxation retains "<<k<<endl;
 assert((remain==vector<unsigned>{223,228,284,295,1855,1861,1894,1902}));
 // Plans generated using the J2 moment test and integral logarithms.
 int key,n,lines,count11=0,count12=0,count6=0;
 while(cin>>key>>n>>lines){
    int q=find(keys.begin(),keys.end(),key)-keys.begin();
    assert(q<89 && first[q]==6);
    Row t=mats[0][q];Span s(N);
    if(n==11){assert(lines==5);count11++;s.add(mats[1]);}
    else {assert(n==12);if(lines==6)count6++;else {assert(lines==5&&key==29);count12++;}}
    for(int k=0;k<6;k++)if(lines==6||k!=1)for(int a=0;a<5;a++){
        int l;cin>>l;assert(cin&&l>=-1&&l<=4);if(l<0)continue;
        for(int j=0;j<N;j++)t[j]=(t[j]+(5-l)*mats[68][k*5+a][j])%5;
        s.add(mats[8+5*k+a]);
    }
    assert(!s.contains(t));
 }
 assert(count11==130 && count12==260 && count6==530);
 cout<<"Degree 6, omitted line 1, <=11 visible, plans excluded: "<<count11<<endl;
 cout<<"Degree 6, omitted line 1, <=12 total (#29), plans excluded: "<<count12<<endl;
 cout<<"Degree 6, six directions, 12 total and integral mismatch, plans excluded: "<<count6<<endl;
}
