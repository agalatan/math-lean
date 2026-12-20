// codex-2f29. Regenerate the kernel from the binary linear system.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <unordered_map>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <map>
#include <vector>
#include <string>
using namespace std;
using Row=vector<int>;
using Chart=vector<array<int,4>>;
Chart G;
int N=0;
string alph="aAbB";
int invc(char c){return (int)alph.find(c)^1;}
string inverse(string w){reverse(w.begin(),w.end());for(char& c:w)c=alph[invc(c)];return w;}
void cleanup(Row& w){
 sort(w.begin(),w.end());int n=0;
 for(int k:w){if(n && w[n-1]==k)n--;else w[n++]=k;}
 w.resize(n);
}
Row add(const Row&x,const Row&y){
 Row w;w.reserve(x.size()+y.size());
 set_symmetric_difference(x.begin(),x.end(),y.begin(),y.end(),back_inserter(w));
 return w;
}
Row path(int g, const string&w){
 Row row;
 int h=g;
 for(char c:w){
   int i=alph.find(c),z=G[h][i];
   if(i<2){row.push_back(h);row.push_back(z);}
   h=z;
 }
 assert(h==g);cleanup(row);return row;
}
vector<string> roots;
void enumerate(string w,int n){
 if(!w.empty()&&w<inverse(w)&&w.find_first_of("aA")!=string::npos&&w.find_first_of("bB")!=string::npos)
    roots.push_back(w+w+w+w+w);
 if(int(w.size())==n)return;
 for(char c:alph){
    if(w.size() && w.back()==alph[invc(c)])continue;
    if(w.size()>1&&w.back()==c&&w[w.size()-2]==c)continue;
    enumerate(w+c,n);
 }
}

// Arithmetic in F_5⟨a,b⟩ truncated after degree four with optionally
// one more additive coordinate = coeff(aaabb)-coeff(aabab).
using State=array<unsigned char,32>;
struct Hash {
    size_t operator()(const State& s) const {
        size_t h=1;
        for(auto x:s) h=31*h+x;
        return h;
    }
};
void group(int degree){
    assert(degree==8 || degree==9);
    N=1;
    for(int i=0;i<degree;i++)N*=5;
    G.resize(N);
    State one{};one[0]=1;
    vector<State> elem;
    unordered_map<State,int,Hash> idx;idx.reserve(N);
    elem.reserve(N);elem.push_back(one);idx.emplace(one,0);
    for(int i=0;i<(int)elem.size();++i){
        for(int b=0;b<=1;b++){
            State x=elem[i];
            // Array indices encode a word by prefixing 1 in binary, then subtracting 1.
            // aaab and aaba have indices 16 and 17.
            if(degree==9 && b)x[31]=(x[31]+5+x[16]-x[17])%5;
            for(int j=14;j>=0;--j){
                int k=2*j+b+1;
                x[k]=(x[k]+x[j])%5;
            }
            auto newelt=idx.emplace(x,elem.size());
            if(newelt.second)elem.push_back(x);
            int k=newelt.first->second;
            assert(k<N);
            G[i][2*b]=k;
            G[k][2*b+1]=i;
        }
    }
    assert((int)elem.size()==N);
    for(int i=0;i<N;++i)for(int j=0;j<4;++j)assert(G[G[i][j]][j^1]==i);
}


vector<string> name;
Row inv;
int walk(int g,const string&w){for(char c:w)g=G[g][alph.find(c)];return g;}
string power(string w,int n){string z; while(n-->0)z+=w;return z;}
void build(int n){
 group(n);
 name.resize(N);inv.resize(N);
 Row q{0};
 for(int i=0;i<(int)q.size();i++){
    int g=q[i];
    for(int j=0;j<4;j++)if(int h=G[g][j];h&&name[h].empty()){
      name[h]=name[g]+alph[j];q.push_back(h);
    }
 }
 assert((int)q.size()==N);
 for(int g:q)inv[g]=walk(0,inverse(name[g]));
}
using Bits=vector<unsigned long long>;
void flip(Bits&b,int j){b[j/64]^=1ULL<<(j%64);}
int first(const Bits&b){for(int i=0;i<(int)b.size();i++)if(b[i])return 64*i+__builtin_ctzll(b[i]);return -1;}
struct Family{
 int L; string t1,t2;
 vector<int> id,rep;
 vector<Bits> mat;
 int dim=0,rank=0;
 vector<Row> inputs;
 map<int,Row> span;
 Family(int i,int j,int k=1,int l=1){
    t1=power("ab",i)+power("a",k);
    t2=power("ab",j)+power("a",l);
    id.resize(N,-1);
    string it=inverse(t1);
    for(int g=0;g<N;g++)if(id[g]<0){
       rep.push_back(g);
       for(int x=g,m=0;m<5;m++,x=inv[walk(inv[x],it)]){
         for(int y=x,n=0;n<5;n++,y=walk(y,t2)){
            assert(id[y]==-1||id[y]==dim);
            id[y]=dim;
         }
       }
       dim++;
    }
    mat.resize(dim+1);L=dim/64+1;
    left=k;right=l;
 }
 int left=1,right=1;
 void prod(Bits&b,const Row&r,const Row&s){
   for(int x:r)for(int y:s){
      int t=walk(inv[x],name[y]);
      for(int i=0;i<left;i++){
        for(int j=0,h=t;j<right;j++,h=G[h][0])flip(b,id[h]);
        t=inv[G[inv[t]][0]];
      }
   }
 }
 bool addRow(Bits &b){
    for(;;){
      int i=first(b);if(i<0)return true;if(i==dim)return false;
      auto &r=mat[i];
      if(r.empty()){r=std::move(b);rank++;return true;}
      for(int j=i/64;j<L;j++)b[j]^=r[j];
    }
 }

 bool init(){
   Bits b(L);flip(b,dim);
   for(string pre:{"","a"})for(int z:{2,4}){
     string u=pre.empty()?"b":"ab",y=power(u,z);
     prod(b,{walk(0,pre),walk(0,pre+"b")},{walk(0,y+pre),walk(0,y+pre+"b")});
   }
   return addRow(b);
 }
 bool law(string w){
    Row r=path(0,w),a=r;
    while(!a.empty()){
      auto &s=span[a.back()];if(s.empty()){s=a;break;}
      a=add(a,s);
    }
    if(a.empty())return true;
    Bits b(L);prod(b,r,r);if(!addRow(b))return false;
    for(auto &t:inputs){
       Bits c(L);prod(c,r,t);prod(c,t,r);if(!addRow(c))return false;
    }
    inputs.push_back(r);return true;
 }
 void solution(string out){
   ofstream f(out);
   Bits b(L);flip(b,dim);
   f<<t1<<" "<<t2<<" "<<left<<" "<<right<<endl;int count=0;
   for(int i=dim-1;i>=0;i--)if(!mat[i].empty()){
      int parity=0;for(int j=i/64;j<L;j++)parity^=__builtin_parityll(mat[i][j]&b[j]);
      if(parity){flip(b,i);count++;f<<(rep[i]?name[rep[i]]:"-")<<"\n";}
   }
   cout<<" basis "<<inputs.size()<<" rank "<<rank<<"/"<<dim<<" support "<<count<<endl;
 }
};
vector<string> extra={
"Ab","AAB","AAb","ABB","Abb","AABB","AAbb","ABAb","ABaB","AABaB","AAbab","ABAbb","ABBAb","AABAAb","ABBaBB","AABBAAb","AABBAAbb","AABBaaBB","AABBAAbab","AABBAAbbAbb","AABBaBBAAbb",
"AB","AABBaBB","AABBabaBB","AAbabAAbb","AAbbABAbb","AABBAAbbABAbb"};
int main(){
 build(8);const int L=5,m=7;
 Family F(1,2);
 assert(F.init());
 vector<string> v;
 if(m&1)v=extra;
 if(m&2){
   for(int i=1;i<=4;i++)v.push_back("a"+power("b",i));
   for(int i=1;i<=4;i++)for(int j=1;j<=4;j++)for(int d:{1,2})v.push_back(power("a",i)+power("B",d)+power("a",j)+power("b",d));
 }
 if(m&4){
   string x="AA",u="AABB";v.push_back(u);
   for(int i=-2;i<=2;i++){
      string z=power(i<0?inverse(u):u,abs(i))+x,p=z+z;
      for(auto r:{z,p+u,p+u+u,p+power(z+u,2),u+p+inverse(u)+inverse(p)})v.push_back(r);
   }
 }
 enumerate("",L);
 for(auto &w:v)roots.push_back(power(w,5));
 for(string s:roots)if(!F.law(s)){cout<<"FAIL "<<s.substr(0,s.size()/5)<<" at "<<F.inputs.size()<<" rank "<<F.rank<<endl;return 1;}
 F.solution("generated.txt");
}
