#define LIBRARY_ONLY
#include "Pairs.cpp"
#include <cstdint>
using Key=unsigned __int128;
Key key(const string& w){
 Key k=0;
 for(unsigned i=0;i<min(size_t(60),w.size());i++)k|=(Key((w[i]&1)|((w[i]>>4)&2))<<(118-2*i));
 return k;
}
struct Record{Key value;int id;};
vector<Record> lists[103][2];
uint64_t adj[103][2][65537]; // lower bounds for the first eight letters
long long shortPairs=0;
int main(int argc,char**argv){
 assert(argc>=4);int limit=atoi(argv[1]);cap=atoi(argv[2]);assert(cap>=42&&cap<=108&&limit<=12);
 out.open(argv[3]);assert(out);
 for(int i=1;i<=limit;i++)gen("",i);
 for(int j=0;j<int(data1.size());j++){
  data1[j].p=data1[j].t;
  auto& v=data1[j].p;
  lists[v.size()][0].push_back({key(v),j});
  lists[v.size()][1].push_back({key(inv(v)),j});
 }
 vector<int> lengths;
 for(int n=1;n<=102;n++)if(lists[n][0].size()){
   lengths.push_back(n);
   for(int a=0;a<2;a++){
    auto& t=lists[n][a];
    sort(t.begin(),t.end(),[](auto&x,auto&y){return x.value<y.value;});
    unsigned pos=0;
    for(int k=0;k<=65536;k++){
      while(pos<t.size()&&(t[pos].value>>104)<k)++pos;
      adj[n][a][k]=pos;
    }
   }
 }
 for(const auto& r:data1){
   int m=r.t.size();
   Key q[2]={key(inv(r.t)),key(r.t)};
   for(int n:lengths){
     int K=min({n,m,max(0,(n+m-cap+1)/2)}),d=(K+1)/2;
     Key mask=d?((Key(1)<<(2*d))-1)<<(120-2*d):0;
     for(int a=0;a<2;a++){
       if(!d&&a)continue;
       auto& t=lists[n][a];
       Key v=q[a]&mask;
       unsigned lo=v>>104,hi=(v|((Key(1)<<(120-2*d))-1))>>104;
       int i=adj[n][a][lo],end=adj[n][a][hi+1];
       if(d>8){
         int j=end;
         while(i<j){
           int h=(i+j)/2;
           if(t[h].value<v)i=h+1;else j=h;
         }
       }
       for(;i<end&&(t[i].value&mask)==v;i++){
         const auto& s=data1[t[i].id];
         if(a&&(key(s.p)&mask)==(q[0]&mask))continue;
         ++shortPairs;
         auto w=cyc(s.p+r.t);
         if(w.size()>cap)continue;
         ++num;++bins[w.size()];best=min(best,int(w.size()));
         if(w.size()==84 && (w+w).find(J+J)==string::npos)cout<<"other 84 "<<s.r<<" "<<r.r<<" "<<w<<endl;
         if(w.size()<84)cout<<"HIT "<<s.r<<" "<<r.r<<" "<<w<<endl;
         out<<s.r<<" "<<r.r<<" "<<w<<"\n";
       }
     }
   }
 }
 cout<<"roots "<<data1.size()<<" all pairs "<<data1.size()*data1.size()<<" inspected "<<shortPairs<<" accepted "<<num<<" minimum "<<best<<endl;
 for(int i=0;i<=cap;i++)if(bins[i])cout<<i<<" "<<bins[i]<<endl;
}
