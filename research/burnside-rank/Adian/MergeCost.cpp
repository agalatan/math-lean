// Star merger test, C++17. Include research/burnside-star/score to use its P18.hpp.
// Keep assertions enabled. All arithmetic and all enumerations are exact.
#include "P18.hpp"
#include <unordered_set>
#include <functional>
using namespace std;
using V=E;
using S=unordered_set<V>;
V m(V a,V b){return mul(a,b);}
V I(V a){return inverse(a);}
V comm(V a,V b){return m(I(m(b,a)),m(a,b));}
string rev(string w){reverse(w.begin(),w.end());for(auto&c:w)c^=32;return w;}
string poww(string w,int n){if(n<0)return poww(rev(w),-n);string a;while(n--)a+=w;return a;}
string x,g[5][5];
V gen[256];
using M=map<V,int>;
V tr(string w,M& A){V p=0;for(unsigned char c:w){bool a=c=='a'||c=='A';if(a)A[p]++;p=m(p,gen[c]);if(a)A[p]--;}return p;}
V eval(string w){M a;return tr(w,a);}
V piv[19];
int digit(V v,int i){return i<6 ? ((v&mask)/base[i-1])%5 : (v>>(12+4*(i-6)))&15;}
V key(V a){for(int i=1;i<=18;i++)if(piv[i])while(digit(a,i))a=m(piv[i],a);return a;}
bool ins(V a){a=key(a);for(int i=1;i<=18;i++)if(digit(a,i)){piv[i]=a;return true;}return false;}
string v(int i){return poww("Aba",-i)+poww("b",-i)+"abA"+poww("b",i-1)+poww("Aba",i+1);}
void init(){
 pc::validate(); fast_tables();gen['a']=1;gen['b']=5;gen['A']=4;gen['B']=20;
 x=v(0);for(int l=1;l<4;l++)for(int i=0;i<5;i++)g[l][i]=poww(x,i)+v(l)+poww(x,-i);
}
S ball;
void roots(string w,int n){
 if(w.size()>1){
    M a; V z=tr(poww(w,5),a); assert(!z);
    function<void(V,int)> shift=[&](V y,int d){
       for(auto [u,k]:a)if(k%5)ball.insert(m(y,u));
       if(d)for(int c:string("abAB"))shift(m(y,gen[c]),d-1);
    }; shift(0,n);
 }
 if(!n)return;
 for(char c:string("abAB")){
   if(!w.empty()&&(w.back()^32)==c)continue;
   if(w.size()>1&&w.back()==c&&w[w.size()-2]==c)continue;
   roots(w+c,n-1);
 }
}
int main(){
 init();roots("",4);
 assert(ball.size()==605);
 cout<<"cheap turn support "<<ball.size()<<endl;
 for(int d=1;d<4;d++){
 M tmp;fill_n(piv,19,0);ins(tr(x,tmp));
 for(int l=1;l<4;l++)if(l!=d)ins(tr(v(l),tmp));
 bool ch=true;
 while(ch){ch=false;for(auto u:piv)for(auto v:piv)if(u&&v&&u!=v)if(ins(comm(u,v)))ch=true;}
 S L;
 for(auto [u,k]:tmp) L.insert(key(u));
 for(V b:ball)L.insert(key(b));
 cout<<"omitted "<<d<<" support "<<L.size()<<endl;
 for(int s:{1,-1})for(int j=0;j<4;j++) {
   V fj=eval(poww(g[d][j],-s));
   S L0;
   for(V b:ball)L0.insert(m(fj,b));
   for(int i=j+1;i<5;i++){
   M a,X;
   V end=tr(poww(g[d][j],-s)+poww(g[d][i],s),a);assert(!key(end));
   for(auto [u,k]:a)if(k%5&&!L.count(key(u))&&!L0.count(u))X[u]=k;
   S J;bool first=true;
   for(auto [u,k]:X){
      V ui=I(u);
      if(first)for(auto y:L)J.insert(key(m(y,ui)));
      else {
        for(auto it=J.begin();it!=J.end();){
          V z=key(m(*it,u));
          if(!L.count(z))it=J.erase(it);else++it;
        }
      }
      first=false;if(J.empty())break;
   }
   S cand;
   auto test=[&](V t){
      if(!t)return;
      V w=0;
      for(int a=1;a<5;a++){
        w=m(w,t);
        for(auto [u,k]:X){
          V y=m(w,u);
          if(L0.count(y)||L.count(key(y)))continue;
          if(!X.count(y)||(X.at(y)-k)%5)return;
        }
      }
      cand.insert(t);
   };
   for(auto [u,k]:X){
     V ui=I(u);
     for(auto y:L0)test(m(y,ui));
     for(auto [y,h]:X)if(!((k-h)%5))test(m(y,ui));
   }
   assert(!X.empty());assert(J.size()<4);assert(cand.empty());
   cout<<"sign "<<s<<" j "<<j<<" i "<<i<<" size(X)="<<X.size()<<" size(J)="<<J.size()<<" candidates="<<cand.size()<<endl;
   }
 }
 }
 cout<<"Verified all 60 tests."<<endl;
}
