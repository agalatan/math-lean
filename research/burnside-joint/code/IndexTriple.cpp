// research/burnside-joint/code/IndexTriple.cpp
// Enumerate right cosets of the triple subgroup in X, where a,b,c,d,e denote x_0,...,x_4.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Word=vector<int>;
vector<Word> rel;
void norms(Word& w){
 if(!w.empty()){
  Word t(w.rbegin(),w.rend());
  for(int&v:t)v^=1;
  for(int k=0;k<=2;k++)if(k||w<t){
   Word z;
   for(int j=0;j<5;j++)for(int v:w)z.push_back((v+2*k*j)%10);
   rel.push_back(z);
  }
 }
 if(w.size()==3)return;
 for(int g=0;g<10;g++){
  if(w.size()&&w.back()==(g^1))continue;
  if(w.size()>=2&&w.back()==g&&w[w.size()-2]==g)continue;
  w.push_back(g);norms(w);w.pop_back();
 }
}
vector<array<int,10>> edges;
vector<int> parent;
int fresh(){
 int n=parent.size();assert(n<300000);
 edges.push_back({});parent.push_back(n);return n;
}
int root(int i){
 while(i!=parent[i])i=parent[i]=parent[parent[i]];
 return i;
}
int step(int i,int g){return root(edges[root(i)][g]);}
// If a and b are the same coset, all outgoing edges must agree.
void identify(int a,int b){
 vector<pair<int,int>> pending{{a,b}};
 while(!pending.empty()){
  auto [s,t]=pending.back();pending.pop_back();
  s=root(s);t=root(t);
  if(s==t)continue;
  if(s<t)swap(s,t);
  parent[s]=t;
  for(int k=0;k<10;k++){
   int u=edges[s][k],v=edges[t][k];if(!u)continue;
   if(v)pending.push_back({v,u});else edges[t][k]=u;
  }
 }
}
void link(int u,int i,int v){
 u=root(u);v=root(v);
 int z=step(u,i);if(z){identify(z,v);return;}
 z=step(v,i^1);if(z){identify(u,z);return;}
 edges[u][i]=v;edges[v][i^1]=u;
}
// A fresh name is permitted to denote an old coset.
void force(int base,const Word&w){
 int i=0,j=w.size(),s=base,t=base,h;
 while(i<j&&(h=step(s,w[i]))){s=h;i++;}
 if(i==j){identify(s,base);return;}
 while(i+1<j&&(h=step(t,w[j-1]^1))){t=h;j--;}
 while(i+1<j){int b=fresh();link(s,w[i],b);s=b;i++;}
 link(s,w[i],t);
}
int follow(int s,const Word&w){
 for(int i:w){s=step(s,i);assert(s);}
 return s;
}
int main(){
 Word w;norms(w);assert(rel.size()==2250);
 fresh();fresh();
 const vector<Word> loops={{0},{2},{4}};
 for(auto&s:loops)force(1,s);
 for(int i=1;i<int(parent.size());i++)if(root(i)==i)
  for(const Word&r:rel)force(root(i),r);
 int live=0;
 for(int i=1;i<int(parent.size());i++)if(root(i)==i){
  live++;
  for(int x=0;x<10;x++){
   assert(step(i,x));assert(step(step(i,x),x^1)==i);
  }
  for(const auto&r:rel)assert(follow(i,r)==i);
 }
 for(auto&s:loops)assert(follow(1,s)==1);
 assert(live==25);
 cout<<"relators "<<rel.size()<<", names "<<parent.size()-1<<", live "<<live<<endl;
}
