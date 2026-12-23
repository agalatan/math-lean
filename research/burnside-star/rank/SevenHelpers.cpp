// research/burnside-star/rank/SevenHelpers.cpp
// codex-2127, #773. Sharp length-five cost on three diagonal classes.
constexpr bool retainLastPairs=true;
#include "LightSpace.hpp"
#include "FifthWords.hpp"

string power(string w,int n){
  if(n<0)return power(inverseWord(w),-n);
  string r;
  while(n--)r+=w;
  return r;
}
string conjugate(const string &g,const string &w){return g+w+inverseWord(g);}

size_t cyclicLength(const string &w){
  string v=freeReduce(w);
  size_t i=0;
  while(2*i<v.size()&&(v[i]^32)==v[v.size()-1-i])i++;
  return v.size()-2*i;
}

// Multiply a truncated unit on the right by a single letter.
// Last-bit deletion supplies the coefficient before appending X or Y.
// For an inverse solve new*(1+X)=old or new*(1+Y)=old in ascending order.
E expandWord(const string &w){
  E z;
  for(char c:w){
    assert(c=='a'||c=='b'||c=='A'||c=='B');
    int i=2+(c=='b'||c=='B');
    if(c=='a'||c=='b'){
      for(int j=N-4+i;j>=4;j-=2)z.a[j]=(z.a[j]+z.a[j/2])%5;
      z.a[i]=(z.a[i]+1)%5;
    }else{
      z.a[i]=(z.a[i]+4)%5;
      for(int j=i+2;j<N;j+=2)z.a[j]=(z.a[j]+5-z.a[j/2])%5;
    }
  }
  return z;
}
// BF37 matrices applied to the last basis vector, over Z[zeta_5].
// Track five coefficients, then set zeta^4 = -1-zeta-zeta^2-zeta^3.
using Translation=array<array<int,5>,5>;
Translation translation(const string &word){
  Translation v{};
  for(auto it=word.rbegin();it!=word.rend();it++){
    char c=*it;
    for(int t=0;t<((c=='a'||c=='b')?1:4);t++){
      if(c=='a'||c=='A'){
        rotate(v.begin(),v.end()-1,v.end());
        v[2][0]--;v[4][0]++;
      }else{
        assert(c=='b'||c=='B');
        for(int i=1;i<5;i++)rotate(v[i].begin(),v[i].end()-i,v[i].end());
      }
    }
  }
  for(auto &row:v){
    int last=row[4];
    for(int &x:row)x-=last;
  }
  return v;
}
int score(const Translation &v){
  const int weights[5][4]={
    {-2,-2,3,-2},{-2,3,-2,3},{-3,2,-3,2},{0,0,0,0},{2,-3,-3,2}
  };
  int r=0;
  for(int i=0;i<5;i++)for(int j=0;j<4;j++)r+=weights[i][j]*v[i][j];
  return r;
}
string shiftWord(int t){
  return power("a",t/25)+power("b",t/5%5)+power("ABab",t%5);
}
void affineBound(const string &heavyResidual,const string &residual){
  Translation test{};
  test[4]={10,5,5,5,0};
  assert(translation(J)==test);
  assert(score(translation(residual))==4075);
  assert(score(translation(heavyResidual))==4100);
  vector<string> words{""};
  int maximum=0;
  for(int length=1;length<=5;length++){
    vector<string> next;
    for(const string &s:words)for(char c:string("abAB")){
      string w=s+c;
      next.push_back(w);
      if(length<5)assert(translation(power(w,5))==Translation{});
      else if(cyclicLength(w)==5&&canonical(w)==w)
        for(int t=0;t<125;t++){
          string v=conjugate(shiftWord(t),power(w,5));
          maximum=max(maximum,abs(score(translation(v))));
        }
    }
    words.swap(next);
  }
  assert(maximum==25);

  // The affine lower bound is attained in that representation alone.
  struct Term {string w;int t,count;};
  const Term terms[]={
    {"AABAb",0,-1},{"AABAb",1,4},{"AABAb",19,8},{"AABab",10,1},
    {"AABab",6,4},{"ABBaB",103,-20},{"ABBab",76,-1},{"ABBaB",29,-7},
    {"ABBab",29,-1},{"ABBab",26,4},{"ABBaB",25,2},{"ABBab",103,-24},
    {"ABBaB",26,-1},{"ABBab",77,13},{"AABab",17,-7},{"AABab",0,-8},
    {"AABAb",14,-8},{"AABAb",21,-2},{"AABAb",18,-13},{"AABAb",7,5},
    {"AABAb",10,22},{"ABBab",50,-1},{"ABBaB",102,6},{"ABBaB",101,-1}
  };
  string r=heavyResidual;
  int count=0;
  for(const auto &[w,t,k]:terms){
    assert(cyclicLength(w)==5);
    r+=power(conjugate(shiftWord(t),power(w,5)),k);
    count+=abs(k);
  }
  assert(count==164&&translation(r)==Translation{});
  cout<<"Affine score 4100, maximum 25, matching count "<<count<<endl;
}

void upperBound(){
  // Work through degree fourteen and impose only the short laws through four.
  Basis q;
  imposeShort(q,4);
  assert(nc-q.depth()==162);
  string product;
  auto cell=[&](const string &g,const string &root,int k){
    string u=power(root,k);
    assert(cyclicLength(u)==5);
    product+=conjugate(g,power(u,5));
  };
  auto D=[](const string &s,int k=1){return power(L(s),s.size()!=2&&k>2?k-5:k);};
  cell(D("aaabab",2)+D("ababb",3)+D("abbb",2)+D("aabb")+D("aaab")+
       D("abb",2)+D("aab",3)+D("ab")+"bbb","AAbAB",-1);
  cell(D("aaab",4)+D("aab",4)+D("ab"),"AABAb",1);
  cell(D("ab",3)+"bbbb","AABAb",-1);
  cell(D("ab",2)+"bbb","AABAb",-1);
  cell(D("aabb",2)+D("aaab",4)+D("abb")+D("aab",3)+D("ab",2)+"aaaa","ABaBB",1);
  cell(D("aab",4)+D("ab")+"aa","ABBab",1);
  cell("a","ABBab",-1);

  size_t lightSize=product.size();
  vector<string> prefixWords;
  for(string digits:{"1210311","4210101","4133414"}){
    string h="a";
    int t=0;
    for(string w:{"b","abb","abbb","aaabab","aababb","aabbab","ababbb"})
      h+=D(w,digits[t++]-'0');
    prefixWords.push_back(freeReduce(h));
  }
  struct RowData {int i; string g; int k; string digits;};
  const RowData heavyWords[]={
    {0,"aa",2,"000000000000000"},
    {0,"aaba",1,"322020024300000"},
    {0,"aabb",1,"000000000000000"},
    {0,"baab",-1,"000000000000000"},
    {0,"baab",1,"034020030000000"},
    {0,"baba",-1,"000000000000000"},
    {0,"babb",-2,"133133243013043"},
    {0,"bbaa",-1,"212030040000000"},
    {1,"",-2,"004000000000000"},
    {1,"a",-1,"343132434000000"},
    {1,"aabb",2,"144420000000000"},
    {1,"abb",-1,"000000000000000"},
    {1,"ba",-1,"000000000000000"},
    {1,"ba",1,"342000000000000"},
    {1,"babb",2,"000000000000000"},
    {1,"bb",-2,"000000000000000"},
    {1,"bbbb",-2,"141000000000000"},
    {2,"aaa",-1,"004000000000000"},
    {2,"ab",-1,"000000000000000"},
    {2,"aba",1,"000000000000000"},
    {2,"baab",1,"000000000000000"},
    {2,"babb",1,"214000000000000"},
    {2,"bbb",-2,"000000000000000"},
  };
  set<int> used;
  for(const auto &row:heavyWords){
    const auto &[i,g,k,digits]=row;
    used.insert(i);
    string h=prefixWords.at(i);
    assert(digits.size()==15&&0<abs(k)&&abs(k)<=2);
    int t=0;
    auto digit=[&](){
      int v=row.digits[t++]-'0';
      assert(0<=v&&v<=4);
      return v<=2?v:v-5;
    };
    for(string w:{"aaaaabb","aaaabab","aaaabbb","aaabaab","aaababb","aaabbab"})
      h+=D(w,digit());
    for(string w:{"aaab","aabb","abbb","ababb","aabab","aaabab","aababb","aabbab","ababbb"})
      h=conjugate(D(w,digit()),h);
    string u=freeReduce(power(h,k));
    assert(cyclicLength(u)>5);
    product+=conjugate(g,power(u,5));
  }
  assert(used.size()==3&&size(heavyWords)==23);
  string residual=freeReduce(inverseWord(J)+product);
  assert((inv(expandWord(J))*spell(J)).f()==N);
  E v=expandWord(residual);
  assert(v.wt()>=5&&!q.independent(project(logarithm(v))));
  assert(residual.size()==71943);
  affineBound(freeReduce(inverseWord(J)+product.substr(lightSize)),residual);
  cout<<"7 helpers, 23 heavy fifths, free residual "<<residual.size()<<endl;
}
int main(){
  setup();
  nc=coords.size();
  upperBound();
  while(len[coords.back()]>12)coords.pop_back();
  nc=coords.size();
  Basis q;buildColumns(q);
  prepare(q,1);prepare(q,4);
  assert(helpers.piv.empty());
  for(int d:{1,4}){
    auto [tested,passed]=scanTriples(d,5-d,[](const Span &){});
    assert(tested==26550&&passed==0);
  }
}
