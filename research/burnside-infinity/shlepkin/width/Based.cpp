// codex-8e3d, #560. Pointed test for both spellings in Shlepkin-89.csv.
// Adapted from the permutation fold in burnside-5/code/mixed/Pointed.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions for this verifier.
#endif
using namespace std;
using Action=vector<array<int,2>>;

// Every reduced syllable of C5*C5 has exponent 1,2,-2 or -1.
// Encode it as one to four forward steps, charging min(k,5-k).
template<class F>
void words(int left,int last,string &s,F &visit){
 visit(s,left);
 for(int t:{0,1})if(t!=last)for(int k=1;k<=4;k++){
   int c=min(k,5-k);
   if(left<c)continue;
   s.append(k,'a'+t);
   words(left-c,t,s,visit);
   s.resize(s.size()-k);
 }
}
template<class F>
void placements(int radius,F visit){
 string g,q;
 auto outer=[&](const string &u,int left){
    auto inner=[&](const string &v,int){visit(u,v);};
    words(left,-1,q,inner);
 };
 words(radius,-1,g,outer);
}
struct Fold{
 struct Node{int parent=-1;array<int,2> edge={-1,-1};};
 vector<Node> nodes{Node{}};
 int root(int i){
    int &j=nodes[i].parent;
    return j<0?i:j=root(j);
 }
 int follow(int i,const string &w){
    i=root(i);
    for(char c:w){
       int t=c-'a';
       if(nodes[i].edge[t]<0){
          int p=i;
          for(int k=0;k<4;k++){
             assert(nodes.size()<1000000000);
             nodes[p].edge[t]=int(nodes.size());
             p=int(nodes.size());
             nodes.emplace_back();
          }
          nodes[p].edge[t]=i;
       }
       i=root(nodes[i].edge[t]);
    }
    return i;
 }
 void join(int p,int q){
    vector<pair<int,int>> pairs;
    if(p!=q)pairs.emplace_back(p,q);
    while(!pairs.empty()){
       auto [a,b]=pairs.back();pairs.pop_back();
       a=root(a);b=root(b);if(a==b)continue;
       if(nodes[a].parent>nodes[b].parent)swap(a,b);
       nodes[a].parent+=nodes[b].parent;
       nodes[b].parent=a;
       for(int t:{0,1}){
          int &x=nodes[a].edge[t],y=nodes[b].edge[t];
          if(x<0)x=y;
          else if(y>=0)pairs.emplace_back(x,y);
       }
    }
 }
 Action build(int radius){
    placements(radius,[&](const string &g,const string &q){
      int p=follow(0,g),u=p;
      for(int k=0;k<5;k++)u=follow(u,q);
      join(p,u);
    });
    vector<int> id(nodes.size(),-1);
    id[root(0)]=0;
    int count=1;
    for(int i=0;i<int(nodes.size());i++)
       if(root(i)==i&&id[i]<0)id[i]=count++;
    Action a(count);
    for(int i=0;i<int(nodes.size());i++)if(id[i]>=0)for(int t:{0,1}){
       int j=nodes[i].edge[t];
       a[id[i]][t]=j<0?id[i]:id[root(j)];
    }
    return a;
 }
};
void audit(const Action &a,int radius,const char *csv){
 for(int i=0;i<int(a.size());i++)for(int t:{0,1}){
    int p=i;
    for(int k=0;k<5;k++)p=a.at(p)[t];
    assert(p==i);
 }
 auto read=[&](int p,const string &s){
    for(char c:s){
       assert(c=='a'||c=='b'||c=='A'||c=='B');
       for(int k=0;k<((c=='a'||c=='b')?1:4);k++)p=a.at(p)[c=='b'||c=='B'];
    }
    return p;
 };
 long long tests=0;
 placements(radius,[&](const string &g,const string &q){
    int p=read(0,g),u=p;
    for(int k=0;k<5;k++)u=read(u,q);
    assert(u==p);
    tests++;
 });
 ifstream in(csv);
 string line,field;
 getline(in,line);
 int rows=0;
 while(getline(in,line)){
    istringstream row(line);
    for(int i=0;i<10;i++){
       getline(row,field,',');assert(row);
       if(i==8||i==9)assert(read(0,field)!=0);
    }
    rows++;
 }
 assert(rows==89);
 cout<<"Cost "<<radius<<", "<<a.size()<<" states, "<<tests
     <<" placements, "<<2*rows<<" moved targets."<<endl;
}
int main(int argc,char **argv){
 assert(argc==3);
 int radius=stoi(argv[1]);assert(radius>=8&&radius<=13);
 audit(Fold().build(radius),radius,argv[2]);
}
