#include "Projection.hpp"

// Compute the affine action of each turn without the large jump table.
struct F{
 int h2; vector<W> lo,hi;
};
F act[125][8];
I step(I x,int a){
 auto& f=act[x/lim][a];int j=x%lim;
 W d=f.lo[j%625],e=f.hi[j/625];
 for(int i=0;i<tail;i++)d[i]+=e[i];
 return f.h2*lim+code(d);
}
void table(){
 lim=pow5(tail); assert(tail==9&&lim==1953125);

 for(int h=0;h<125;h++) for(int g=0;g<8;g++){
    V t{};t[1+g/4]=1+g%4;
    auto image=[&](int s){return norm(mul(lift(h,s),t));};
    V base=image(0);
    int h2=head(base);
    W off=digits(base),M[MAXT];
    for(int k=0;k<tail;k++){
      auto v=image(pow5(k));assert(head(v)==h2);
      M[k]=digits(v);
      for(int l=0;l<tail;l++)M[k][l]+=5-off[l];
    }
    int k0=tail/2,nl=pow5(k0),nh=pow5(tail-k0);
    vector<W> lo(nl,off),hi(nh);
    auto fillblock=[&](vector<W>& tab,int start,int stop){
      for(int i=0;i<int(tab.size());i++) {
        int z=i;
        for(int j=start;j<stop;j++,z/=5)
          for(int l=0;l<tail;l++)tab[i][l]+=z%5*M[j][l];
      }
    };
    fillblock(lo,0,k0);fillblock(hi,k0,tail);

    act[h][g]={h2,std::move(lo),std::move(hi)};
    for(int k=0;k<5;k++){
      int j=(h*711+19415*k)%lim;
      auto v=image(j);
      assert(step(h*lim+j,g)==I(head(v)*lim+code(digits(v))));
    }
 }
}
void makeTarget(){
 map<I,int> m;
 for(int i=18;i<=20;i++){
   const auto& z=word[i];
   I e=0;
   for(int a=0;a<5;a++)for(auto t:z){m[e]+=(t<4?-1:1);e=step(e,t);}
   assert(!e);
 }
 for(auto [e,w]:m)if(w%5)active.push_back({e,(w%5+5)%5});
}
vector<uint8_t> dist;
int len[21];
void bfs(){
  for(int t=0;t<21;t++)for(int x:word[t])len[t]+=1+((x%4==1)||(x%4==2));
  assert(len[18]+len[19]+len[20]==14 && max({len[18],len[19],len[20]})==5);
  dist.assign(125*lim,14);
  vector<I> q={0};dist[0]=0;
  for(size_t i=0;i<q.size();i++){
    I u=q[i];if(dist[u]==13)break;
    for(int x:{0,3,4,7}){
      I e=step(u,x);if(dist[e]==14){q.push_back(e);dist[e]=dist[u]+1;}
    }
  }
  assert(q.size()==867970);
  for(auto [e,w]:active)assert(dist[e]<=12);
}

// Compute the chain and the minimum over adjacent pairs on this cyclic path.
// Reserve 22 letters on every loop whose boundaries stay outside the ball.
struct Loop {Line data;int budget;};
Loop row(I e0,int t,int p){
 auto& z=word[t]; int n=z.size(),j=p;
 I e=e0;int b=100;bool far=true;
 Line R;
 for(int k=0;k<5*n;k++){
   int turn=z[j];R.push_back({e,turn<4?4:1});I f=step(e,turn);
   if(dist[e]<14)far=false;
   b=min(b,len[t]+dist[e]+dist[f]-1-int((turn%4==1)||(turn%4==2)));
   e=f;
   if(++j==n)j=0;
 }
 assert(e==e0);
 sort(R.begin(),R.end());int m=0;
 for(auto [i,x]:R){
  if(m&&R[m-1].first==i){R[m-1].second=(R[m-1].second+x)%5;if(!R[m-1].second)m--;}
  else R[m++]={i,x};
 }
 R.resize(m);
 if(far)b-=22;
 return {R,max(b,len[t])};
}

// Two lists of 75 pairs, in increasing target-edge order followed by type order.
using Prices=array<int,150>;
constexpr Prices countWeights={
  7097,0,3434,6231,3290,0,4762,0,6044,0,
  7587,0,3142,0,9385,0,6196,0,4917,0,
  1111,6213,8012,1955,99,0,6234,0,0,10145,
  4887,0,7587,0,5675,0,0,0,0,0,
  7587,0,8918,0,2884,0,1519,0,0,4862,
  3440,0,7587,0,0,0,2395,0,5446,0,
  0,0,4101,0,5937,0,0,0,6455,0,
  0,0,9818,0,1931,0,2081,0,0,0,
  0,0,4947,0,0,0,4678,0,184,4648,
  2842,5089,4355,0,0,5146,2625,0,0,0,
  0,0,1245,4359,0,0,3401,0,631,0,
  1577,0,1211,0,0,0,788,0,81,8386,
  0,14473,11026,1319,0,19322,12882,0,11905,0,
  11570,0,11935,0,11307,0,11905,0,11905,0,
  10989,0,11447,733,11935,0,11935,0,12882,0,
};
constexpr Prices lengthWeights={
  0,0,58333,0,25000,0,181667,0,154167,0,
  225000,0,16667,0,87500,0,233333,0,127500,0,
  45833,0,0,0,17500,5000,151667,0,87500,0,
  145833,0,116667,0,112500,0,0,0,0,0,
  183333,0,30000,0,0,0,0,0,0,0,
  0,0,33333,0,0,0,0,0,90833,0,
  0,0,25000,0,8333,0,0,0,0,0,
  0,0,105833,0,0,0,36667,0,79167,0,
  0,0,0,0,0,0,20833,0,0,0,
  75833,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,15000,0,
  50000,0,83333,0,100000,0,100000,0,100000,0,
  100000,0,100000,0,100000,0,100000,0,100000,0,
  116667,0,116667,0,116667,0,116667,0,116667,0,
};
constexpr int costs[2][5]={{0,6,2,3,4},{0,4,3,2,1}};
const string totals="243411444314111433";
struct Col{int t;Line data;int budget;};
vector<Col> hits;
map<I,int> id;
unordered_map<I,int> degree;
void initPricing(){
 last=18;
 readTable();basis();table();roots();makeTarget();
 assert(active.size()==57&&totals.size()==18);
 bfs();
 for(auto &c:costs)for(int x=0;x<5;x++)for(int y=0;y<5;y++)
   assert(c[(x+y)%5]<=c[x]+c[y]);

 for(int k=0;k<57;k++)id[active[k].first]=k;
 // Record the distinct (type, full chain) pairs hitting the target.
 map<pair<int,Line>,int> seen;
 for(auto [i,u]:active)for(auto [t,p]:rotations){
   auto [R,b]=row(i,t,p);
   if(none_of(R.begin(),R.end(),[&](auto x){return id.count(x.first);}))continue;
   auto [it,fresh]=seen.emplace(make_pair(t,R),int(hits.size()));
   if(!fresh){
     auto& h=hits.at(it->second);
     h.budget=min(h.budget,b);
     continue;
   }
   for(auto [j,w]:R)degree[j]++;
   hits.push_back({t,R,b});
 }
 assert(hits.size()==2805);
}

void verify(const Prices& weights,bool lengthMode){
 for(int w:weights)assert(0<=w&&w<=250000);
 auto cost=[&](int i,int x){
   assert(i>=0&&i<75&&x>=0&&x<5);
   return weights[2*i]*costs[0][x]+weights[2*i+1]*costs[1][x];
 };
 int demand=0,cap=0;
 for(int k=0;k<75;k++)demand+=cost(k,1);
 auto check=[&](int score,int budget){
   int b=lengthMode?budget:1;
   assert(b>0);
   cap=max(cap,(score+b-1)/b);
 };
 unordered_map<I,int> toll;
 for(const auto& hit:hits){
   int t=hit.t,d=totals[t]-'0',best=0;
   vector<I> ext;
   for(auto [i,x]:hit.data)if(!id.count(i)&&degree.at(i)==1)ext.push_back(i);
   for(int z=1;z<=4;z++){
     int score=cost(57+t,z);
     for(auto [i,x]:hit.data)if(id.count(i)){
       int j=id.at(i),v=active.at(j).second;
       score+=cost(j,(5-(z*d*x*v*v*v)%5)%5);
     }
     best=max(best,score);
   }
   int n=int(ext.size()), b=lengthMode?hit.budget:1;
   int price=n ? (max(0,best-100000*b)+n-1)/n : 0;
   assert(price<=300000);
   if(price)for(I e:ext){assert(!toll.count(e));toll[e]=price;}
   check(best-n*price,hit.budget);
 }
 // Any term missing all charged edges pays at most the type cost.
 int basic[18]={};
 for(int t=0;t<18;t++)for(int z=1;z<=4;z++){
   basic[t]=max(basic[t],cost(57+t,z));
   check(basic[t],len[t]);
 }
 // Enumerate all remaining possibilities by a charged edge in the support.
 for(auto [e,price]:toll)for(auto [t,p]:rotations){
   auto [R,b]=row(e,t,p);
   int score=basic[t];
   bool hit=false;
   for(auto [i,x]:R){
     if(id.count(i)){hit=true;break;}
     auto f=toll.find(i);
     if(f!=toll.end())score+=f->second;
   }
   if(!hit)check(score,b);
 }
 assert(cap>0);
 cout<<(lengthMode?"length":"terms")<<" target="<<active.size()<<" touching="<<hits.size()
     <<" charged="<<toll.size()<<" demand="<<demand<<" cap="<<cap
     <<" minimum="<<(demand+cap-1)/cap<<endl;
 if(lengthMode){
   assert(demand==24065000 && cap==100001 && demand>240*cap);
 }else{
   assert(demand==2422000 && cap==100008 && demand>24*cap);
 }
}
int main(){
 initPricing();
 verify(countWeights,false);
 verify(lengthWeights,true);
}
