// Joint.cpp
#include <bits/stdc++.h>
using namespace std;
using Row=array<int8_t,20>;
Row decode(string a){
 Row r;assert(a.size()==r.size());
 for(int i=0;i<20;i++)r[i]=a[i]=='a'?10:a[i]-48;
 return r;
}
Row sub(Row a,const Row&b){
 for(int i=0;i<20;i++){int t=a[i]-b[i];if(t<0)t+=11;a[i]=t;}
 return a;
}
struct Key{uint64_t operator()(const Row&a)const{uint64_t x,y,z=0;memcpy(&x,a.data(),8);memcpy(&y,a.data()+8,8);memcpy(&z,a.data()+16,4);return ((x*93478373+y)*153457+z)*5840932933112133629ull;}};
struct Entry{uint32_t masks[32]={};uint32_t present=0;};
struct Mask{bitset<3125> ok;};
struct Context{
 int q=0;int d[32][125]{};
 Row target;
 vector<Row> labs[32];
 Mask good[32][32];
 void read(istream&f,const vector<int>&roots){
   string t;f>>q>>t;target=decode(t);
   for(int g:roots){
     for(int&x:d[g]){f>>x;assert(f&&x>=0&&x<5);}
     for(int j=0;j<125;j++){f>>t;labs[g].push_back(decode(t));}
   }
   unordered_map<Row,Entry,Key> dict;dict.reserve(120000);
   for(int r:roots){
    auto &v=labs[r];
    for(int a=0;a<125;a++)for(int b=0;b<125;b++){
       auto& e=dict[sub(v[a],v[b])];e.masks[r]|=1u<<((a/25)*5+(b/25));e.present|=1u<<r;
    }
   }
   if(labs[15].empty())labs[15].push_back(Row{});
   for(int k=0;k<(int)labs[15].size();k++){
     auto need=sub(target,labs[15][k]);
     for(auto& [x,e]:dict){
       auto pos=dict.find(sub(need,x));if(pos==dict.end())continue;
       auto& l=pos->second;
       for(unsigned r=e.present;r;r&=r-1)for(unsigned s=l.present;s;s&=s-1){
         int i=__builtin_ctz(r),j=__builtin_ctz(s);
         if(i>j)continue;
         for(unsigned a=e.masks[i];a;a&=a-1)for(unsigned b=l.masks[j];b;b&=b-1){
           int code=k/25*625+__builtin_ctz(a)*25+__builtin_ctz(b);
           good[i][j].ok[code]=true;
         }
       }
     }
   }
 }
};
Context ctx[6][9];
using Table=array<bitset<625>,625>;
vector<int> omitted[6]={{20,21,23},{15,17,18},{26,28},{29,31},{24,27},{25}};
using Triple=array<int,3>;
struct Clause{
 
 vector<Table> v;bitset<25> used;
};
int main(int argc,char**argv){
 int N=9;
 int tried=0,survived=0;
 vector<int> roots[6];
 for(int h=0;h<6;h++){
   ifstream f("case"+to_string(h*4));int n;f>>n;assert(f&&n==13-(int)omitted[h].size());roots[h].resize(n);for(int&x:roots[h])f>>x;
   for(int k=0;k<N;k++)ctx[h][k].read(f,roots[h]);
   assert(f);cerr<<"h="<<h*4<<" "<<clock()*1e-6<<endl;
 }
 vector<int> reps[32];
 for(auto& row:omitted)for(int r:row){
   set<vector<int>> seen;
   for(int x=0;x<125;x++){
     vector<int> b;
     for(int h=0;h<6;h++)for(int k=0;k<N;k++)b.push_back(ctx[h][k].d[r][x]);
     if(seen.insert(b).second)reps[r].push_back(x);
   }
   cerr<<r<<" size "<<reps[r].size()<<endl;
   assert(reps[r].size()==25);
 }
 map<Triple,Clause> cache;
 auto test=[&](int h,int i,int j,int p){
   auto& c=cache[{h,i,j}];
   if(c.v.size()<=p)c.v.resize(reps[15].size());
   auto& a=c.v[p];
   if(!c.used[p]){c.used.set(p);
     for(int k=0;k<N;k++)if(ctx[h][k].good[min(i,j)][max(i,j)].ok.none())return &a;
     int code[9][2][625];
     for(int k=0;k<N;k++){
       auto& z=ctx[h][k];
       for(int s=0;s<2;s++){
         int r=s?j:i;
         auto& w=reps[r];
         for(int u=0;u<(int)w.size();u++)for(int v=0;v<(int)w.size();v++){
           int t=5*z.d[r][w[u]]+z.d[r][w[v]];
           code[k][s][u*25+v]=(s==0?625*z.d[15][reps[15][p]]:0)+(s==(i>j)?25*t:t);
         }
       }
     }
     for(int x=0;x<625;x++)if(x/25<reps[i].size()&&x%25<reps[i].size())
       for(int y=0;y<625;y++)if(y/25<reps[j].size()&&y%25<reps[j].size()){
         int k=0;for(;k<N;k++)if(!ctx[h][k].good[min(i,j)][max(i,j)].ok[code[k][0][x]+code[k][1][y]])break;
         if(k==N)a[x].set(y);
       }
   }
   return &a;
 };
 for(int h=0;h<6;h++)for(int l=h+1;l<6;l++)for(int m=l+1;m<6;m++)
 for(int i:omitted[h])for(int j:omitted[l])for(int z:omitted[m]){
   tried++;bool alive=false;
   for(int p=0;p<reps[15].size();p++){
     auto &a=*test(m,i,j,p),&b=*test(l,i,z,p),&c=*test(h,j,z,p);
     for(int u=0;u<625&&!alive;u++)if(a[u].any()&&b[u].any())
       for(int v=a[u]._Find_first();v<625;v=a[u]._Find_next(v))if((b[u]&c[v]).any()){alive=true;break;}
     if(alive)break;
   }
   if(alive)survived++,cout<<i<<" "<<j<<" "<<z<<endl;
 }
 cout<<"tried "<<tried<<" survived "<<survived<<endl;
 assert(tried==191&&survived==0);
}
