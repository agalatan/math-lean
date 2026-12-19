// codex-8e3d, #145. Enumerate cyclic rewrites in the five-letter row.
#ifdef NDEBUG
#error Assertions required
#endif
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <unordered_map>
#include <vector>
#include <algorithm>
using namespace std;
using K=uint64_t;
const string alphabet="aAbBcCdDeE";
string read_word() {
 string s; cin>>s; assert(cin);
 for(char& c:s) {auto i=alphabet.find(c);assert(i!=string::npos);c=char(i);}
 return s;
}
string inv(string s){
 reverse(s.begin(),s.end());
 for(char& c:s)c^=1;
 return s;
}
// A nonempty cyclically reduced word, up to cyclic shift, inversion
// and translating every letter by the same amount, encoded with
// a sentinel digit. Each move follows from conjugacy or inversion.
K canonical(const string& s){
 assert(s.size()<=15);
 if(s.empty())return 1;
 int n=s.size();K best=~K(0);
 for(int i=0;i<n;i++){
   bool backwards=s[i]&1;
   K k=1;
   for(int j=0;j<n;j++){
     int l=s[(i+(backwards?n-j:j))%n]^int(backwards);
     k=16*k+(l+10-(s[i]&~1))%10;
   }
   best=min(k,best);
 }
 return best;
}
string expand(K k){
 string s;
 for(;k>1;k>>=4)s.push_back(k&15);
 assert(k==1);
 reverse(s.begin(),s.end());
 return s;
}
unordered_map<K,vector<string>> table;
void rule(string s){
 for(int i=0;i<(int)s.size();i++){
   K key=1;
   for(int j=1;j<=int(s.size());j++){
     key=key*16+s[j-1];table[key].push_back(inv(s.substr(j)));
   }
   rotate(s.begin(),s.begin()+1,s.end());
 }
}
int main(){
 int cap,n,minimum,cases=0;size_t expected;string test;
 while(cin>>test>>cap>>expected>>minimum>>n){
   cases++;
   table.clear();
   assert(cap==15&&n==282);
   for(int i=0;i<n;i++){
     auto w=read_word(); assert(w.size()<=15);
     rule(w);rule(inv(w));
   }
   for(auto &p:table){
     auto& v=p.second;
     sort(v.begin(),v.end(),[](auto&x,auto&y){return x.size()<y.size()||(x.size()==y.size()&&x<y);});
     v.erase(unique(v.begin(),v.end()),v.end());
   }
   const K start=canonical(read_word());
   unordered_set<K> seen{start};vector<K> q{start};
   int lo=cap;
   for(size_t i=0;i<q.size();i++){
     auto s=expand(q[i]); int l=int(s.size());lo=min(lo,l);
     if(l==0){cout<<"solution "<<test<<endl;return 1;}
     for(int rot=0;rot<l;rot++){
       K key=1;
       for(int j=1;j<=l;j++){
         key=key*16+s[j-1];
         auto t=table.find(key);if(t==table.end())break;
         for(auto& right:t->second){
           if(l-j+int(right.size())>cap)break;
           // A boundary cancellation of a nonempty right-hand side
           // is the same substitution with a longer left-hand side.
           if(j<l&&!right.empty()&&((right.back()^1)==s[j]||(right.front()^1)==s.back()))continue;
           string w=right+s.substr(j);
           while(w.size()>1&&(w.front()^1)==w.back())w=w.substr(1,w.size()-2);
           K h=canonical(w);if(seen.insert(h).second)q.push_back(h);
         }
       }
       rotate(s.begin(),s.begin()+1,s.end());
     }
   }
   cout<<test<<" "<<cap<<" reached "<<seen.size()<<" min "<<lo<<endl;
   assert(seen.size()==expected&&lo==minimum);
 }
 assert(cases==5);
}
