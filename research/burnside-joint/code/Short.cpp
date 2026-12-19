// research/burnside-joint/code/Short.cpp
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
using namespace std;
string alphabet="abcABC";
string inv(string w){
 string z; for(auto i=w.rbegin();i!=w.rend();i++)z+=char(*i^32); return z;
}
string bracket(string a,string b){return inv(a)+inv(b)+a+b;}
string target=bracket(bracket("a","b"),"ABBc")+bracket(bracket("a","c"),"Abbc")+bracket(bracket("b","c"),"BCC");
using Tensor=array<int,40>;
Tensor append(Tensor x,int l){
 int i=l%3+1;
 if(l<3)for(int j=12;j>=0;j--)x[3*j+i]=(x[3*j+i]+x[j])%5;
 else for(int j=0;j<=12;j++)x[3*j+i]=(x[3*j+i]+5-x[j])%5;
 return x;
}
Tensor eval(string s){
 Tensor x{1};for(char c:s)x=append(x,alphabet.find(c));return x;
}
uint64_t key(const Tensor &x){
 uint64_t k=0;
 for(int i:{1,2,3,5,6,9,14,15,17,18,20,21,27,30})k=k*5+x[i];return k;
}
unordered_map<uint64_t,uint32_t> seen;
string decode(uint32_t n){string w;while(n>1){w=alphabet[n%6]+w;n/=6;}return w;}
string best(100,' ');
const Tensor t=eval(target);
void walk(Tensor a,int m,uint32_t w,int prev,int prev2,bool first){
 if(!m){
  if(first)seen.emplace(key(a),w);
  else{
   auto it=seen.find(key(a));if(it!=seen.end()){
     string z=decode(it->second)+inv(decode(w));
     assert(eval(z)==t);
     if(z.size()<best.size()||(z.size()==best.size()&&z<best))best=z;
   }
  }
  return;
 }
 for(int j=0;j<6;j++){
  if(prev>=0&&(j+3)%6==prev)continue;
  if(j==prev&&prev==prev2)continue;
  walk(append(a,j),m-1,6*w+j,j,prev,first);
 }
}
int main(){
 cout<<target<<" "<<key(t)<<endl;
 for(int i=0;i<=10;i++){
  walk(Tensor{1},i,1,-1,-1,true);
  walk(t,i,1,-1,-1,false);
  cout<<i<<" "<<seen.size()<<" "<<best.size()<<" "<<best<<endl;
  if(best.size()<100)break;
 }
 assert(best=="AABAACCaBcAAbcbcBCb");
}
