#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
constexpr int D=12, N=2<<D;
using Poly=array<int,N>;
using Dims=array<int,D+1>;
struct Term { unsigned short i,c; };
int deg(int i){return bit_width(unsigned(i))-1;}
// Index 1 is the empty word. Append the bit 0 for X and 1 for Y.
Poly expand(string w){
 Poly v{};v[1]=1;
 for(char x:w) {
   int b=(x|32)=='b';
   if(x>='a')for(int i=N/2-1;i>=1;--i)v[2*i+b]=(v[2*i+b]+v[i])%5;
   else for(int i=1;i<N/2;++i)v[2*i+b]=(v[2*i+b]+5-v[i])%5;
 }
 v[1]--;return v;
}
struct Echelon{
 vector<vector<Term>> row=vector<vector<Term>>(N);
 vector<int> created;
 int reduce(Poly &v){
   for(int i=2;i<N;i++) if(v[i]&&(v[i]%=5)){
     if(row[i].empty())return i;
     int k=5-v[i];
     for(auto [j,c]:row[i])v[j]+=k*c;
   }
   return 0;
 }
 int add(Poly v){
   int i=reduce(v);if(!i)return 0;
   static const unsigned inverse[]={0,1,3,2,4};
   int m=inverse[v[i]];
   for(int j=i;j<N;j++)if(v[j]%5)row[i].push_back({(unsigned short)j,(unsigned short)((v[j]*m)%5)});
   created.push_back(i);return i;
 }
 void close(size_t mark){
   for(size_t n=mark;n<created.size();++n){
     int i=created[n]; if(i>=N/2)continue;
     for(int bit=0;bit<2;++bit) {
       Poly left{},right{};
       for(auto [j,c]:row[i]){
         if(j>=N/2)break;
         left[j+((1+bit)<<deg(j))]=c;
         right[2*j+bit]=c;
       }
       add(left);add(right);
     }
   }
 }
 void undo(size_t mark){
   while(created.size()>mark){row[created.back()].clear();created.pop_back();}
 }
 Dims dims(){
   Dims d{};for(int i=2;i<N;i++)d[deg(i)]+=row[i].empty();
   return d;
 }
 int first(Poly v){int p=reduce(v);return p?deg(p):0;}
};
void emit(string id,int raw,int d5,int d6,Dims d){
 cout<<id<<'\t'<<raw<<'\t'<<d5<<'\t'<<d6;
 for(int k=1;k<=D;k++)cout<<'\t'<<d[k];
 cout<<endl;
}
bool selected(string w){
 if(w.front()==(w.back()^32))return false;
 string x=w;
 for(int sign:{0,1}){
   for(int i=0;i<w.size();i++){if(x<w)return false;rotate(x.begin(),x.begin()+1,x.end());}
   reverse(x.begin(),x.end());for(auto &c:x)c^=32;
 }
 return true;
}
void roots(Echelon &E,int n,string s,int&count){
 if(s.size()==n){
   if(selected(s)){E.add(expand(s+s+s+s+s));++count;}
   return;
 }
 for(char c:string("abAB"))if(!s.size()||s.back()!=(c^32))roots(E,n,s+c,count);
}
int main(int argc, char **argv){
 assert(argc==2);
 string mode=argv[1];
 assert(mode=="audit" || mode=="verify" || mode=="search");
 Echelon E;
 cout<<"id\traw\tmod5\tmod6";for(int k=1;k<=D;k++)cout<<"\td"<<k;cout<<endl;
 string id,w;vector<pair<string,Poly>> words;
 map<string,string> rawwords;
 while(cin>>id>>w){rawwords[id]=w;words.emplace_back(id,expand(w));}
 assert(words.size()==95);
 map<string,int> mod6;
 size_t mark=0,base=0;
 for(int n=1;n<=8;n++){
   int count=0;roots(E,n,"",count);E.close(mark);mark=E.created.size();
   cerr<<"roots length "<<n<<" count "<<count<<" pivots "<<mark<<endl;
   emit("I"+to_string(n),0,0,0,E.dims());
   if(n==5)base=mark;
   if(n>=7)assert(mark==5879);
   if(n==6)for(auto &[id,v]:words)mod6[id]=E.first(v);
 }

 if(mode=="verify"){
 {
   Echelon Q=E; Q.undo(base);
   for(size_t p=base;p<E.created.size();p++)for(int bit:{0,1}){
     Poly L{},R{};
     for(auto [j,c]:E.row[E.created[p]])if(j<N/2){L[j+((1+bit)<<deg(j))]=c;R[2*j+bit]=c;}
     Q.add(L);Q.add(R);
   }
   assert(Q.created.size()==5869);
   cerr<<"I5 + JI7 + I7J rank "<<Q.created.size()<<" quotient dimension "<<E.created.size()-Q.created.size()<<endl;
 }

 Echelon full=E;
 E.undo(base);mark=base;
 auto inv=[](string t){reverse(t.begin(),t.end());for(char&c:t)c^=32;return t;};
 auto check=[&](string name,vector<pair<string,string>> subs){
   assert(subs.size()==10);cerr<<name;
   for(auto [a,b]:subs) {
     string s;
     for(char c:rawwords.at(name)) {
       string t=(c|32)=='a'?a:b;
       s+=(c>='a'?t:inv(t));
     }
     auto v=expand(s);
     assert(full.first(v)==0);
     E.add(v);cerr<<" ("<<a<<","<<b<<")";
   }
   E.close(mark);
   assert(E.created.size()==full.created.size());
   cerr<<" pivots "<<E.created.size()<<endl;
   emit(name,0,0,0,E.dims());
   E.undo(mark);
 };
 check("1",{{"a","b"},{"a","B"},{"a","bb"},{"b","aa"},{"a","BB"},{"b","AA"},{"aa","bb"},{"ab","b"},{"a","ba"},{"ab","B"}});
 check("27",{{"a","b"},{"a","B"},{"a","bb"},{"b","aa"},{"a","BB"},{"b","AA"},{"ab","b"},{"a","ba"},{"a","Ba"},{"a","bba"}});
 check("J2",{{"a","b"},{"b","a"},{"aa","b"},{"bb","a"},{"a","ba"},{"a","bba"},{"b","aab"},{"aa","ba"},{"bb","ab"},{"aa","bba"}});
 check("F2",{{"a","bb"},{"b","aa"},{"aa","b"},{"bb","a"},{"ab","b"},{"ab","bb"},{"ba","aa"},{"aab","b"},{"bba","a"},{"aab","bb"}});
 return 0;
 }
 E.undo(base);mark=base;
 for(auto &[id,v]:words){
   int raw=0;for(int i=2;i<N;i++)if(v[i]){raw=deg(i);break;}
   int p=E.add(v);E.close(mark);
   emit(id,raw,p?deg(p):0,mod6[id],E.dims());
   E.undo(mark);
 }
 for(int i=0;i<89;i++)E.add(words[i].second);
 E.close(mark);emit("joint89",0,0,0,E.dims());E.undo(mark);
 auto inv=[](string t){reverse(t.begin(),t.end());for(char&c:t)c^=32;return t;};
 auto gen=[](char x,int p){return string(abs(p),p<0?x^32:x);};
 auto adjoin=[&](const string& name,string a,string b){
   string s;for(char c:rawwords.at(name)) {
     string t=(c|32)=='a'?a:b;
     s+=(c>='a'?t:inv(t));
   }
   E.add(expand(s));
 };

 if(mode=="search"){
 for(auto id:{"1","27","J2","F2"}){
   vector<pair<string,string>> accepted;
   auto tryimage=[&](string a,string b){
     size_t n=E.created.size();
     if(n>=5879)return;
     adjoin(id,a,b);
     if(E.created.size()!=n){E.close(n);accepted.emplace_back(a,b);}
   };
   for(int k:{0,1,-1,2,-2})for(int p:{1,-1,2,-2})for(int q:{1,-1,2,-2}){
     tryimage(gen('a',p)+gen('b',k),gen('b',q));tryimage(gen('a',p),gen('b',q)+gen('a',k));
     tryimage(gen('b',p)+gen('a',k),gen('a',q));tryimage(gen('b',p),gen('a',q)+gen('b',k));
   }
   assert(E.created.size()==5879);
   for(int i=accepted.size()-1;i>=0;i--){
      E.undo(mark);
      for(int j=0;j<accepted.size();j++)if(i!=j)adjoin(id,accepted[j].first,accepted[j].second);
      E.close(mark);
      if(E.created.size()==5879)accepted.erase(accepted.begin()+i);
   }
   E.undo(mark);
   cerr<<id;
   for(auto [a,b]:accepted) {cerr<<" ("<<a<<","<<b<<")";adjoin(id,a,b);}
   E.close(mark);cerr<<" pivots "<<E.created.size()<<endl;assert(E.created.size()==5879);
   emit(id,0,0,0,E.dims());E.undo(mark);
 }
 return 0;
 }
 for(auto names:vector<vector<string>>{{"1"},{"27"},{"1","27"},{"J2"},{"F2"}}) {
   string label;for(auto id:names)label+=id+"+";
   for(int mode=0;mode<4;mode++){
     for(auto id:names){
       for(bool sw:{false,true}){
         char x=sw?'b':'a',y=sw?'a':'b';
         if(mode!=1) for(int p:{1,-1,2,-2}) for(int q:{1,-1,2,-2}){
           string a=gen(x,p),b=gen(y,q);adjoin(id,a,b);
           if(mode==3)for(int k:{1,-1,2,-2}){adjoin(id,a+gen(y,k),b);adjoin(id,a,b+gen(x,k));}
         }
         if(mode==1||mode==2)for(int k:{0,1,-1,2,-2}){
           adjoin(id,gen(x,1)+gen(y,k),gen(y,1));adjoin(id,gen(x,1),gen(y,1)+gen(x,k));
         }
       }
     }
     E.close(mark);emit(label+vector<string>{"powers","shears","union","mixed"}[mode],0,0,0,E.dims());E.undo(mark);
   }
 }
}
