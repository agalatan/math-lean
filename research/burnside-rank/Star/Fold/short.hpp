using Edge=uint64_t;
using Row=map<Edge,int>;
struct Basis{
 unordered_map<Edge,vector<pair<Edge,int>>> table;
 bool insert(Row r,bool save=true){
   while(!r.empty()){
     auto [q,c]=*r.rbegin();
     auto a=table.find(q);
     if(a==table.end()){
        if(!save)return true;
        auto& v=table[q];for(auto [i,u]:r)v.emplace_back(i,u*recip(c)%5);
        return true;
     }
     for(auto [i,u]:a->second){
        int z=(r[i]+(5-c)*u)%5;
        if(z)r[i]=z;else r.erase(i);
     }
   }
   return false;
 }
};
W encode(const string&s){
 int c=-1;W a;
 for(char z:s){
    int i=(z=='x'||z=='X')?0:1,d=z=='x'||z=='y'?1:4;
    if(i==c){int e=(d+a.back())%5;assert(e);a.back()=e;}
    else{c=i;a.push_back(d);}
 }
 assert(c==1 && a.size()%2==0);return a;
}
map<W,vector<int>> selected(){
 string s;map<W,set<int>> patterns;int laws=0;
 while(getline(cin,s))if(s.substr(0,6)=="basis "){
   string u,v;int z;istringstream(s)>>u>>z>>v;
   if(z<=564)continue;
   W w=encode(v);laws++;
   int len=w.size();
   for(int k=0;k<len;k++)for(int dir:{1,-1}){
     W t(len);
     for(int i=0;i<len;i++)t[i]=((5+dir)*w[(len+k+dir*i)%len])%5;
     int h=by(t[0],t[1],k&1);
     for(int i=0;i<len;i++)t[i]=t[i]*recip(coeff(h,i&1))%5;
     patterns[t].insert(h);
   }
 }
 assert(laws==31);map<W,vector<int>> out;
 for(auto& [key,v]:patterns)out[key]={v.begin(),v.end()};
 return out;
}
struct Step{Ref u;int p,q;};
struct Trail{
 Step path[30];int len;
 bool walk(Ref u,int p,int a,int b,const W& w,Ref cutoff){
   Ref start=u;int ini=p;len=0;
   for(int j=0;j<5;j++)for(int i=0;i<int(w.size());i++){
     int q=(p+(i%2?b:a)*w[i])%5;
     path[len++]={u,p,q};
     p=side(u);u=cross(u,q);
     if(u<0||(u<cutoff&&vv[u>>5].deg>=3))return false;
   }
   return ini==p&&canonical(start)==canonical(u);
 }
 Row row(int g){
   Row r;
   for(int j=(g>>4);j<len;j+=2){
     auto [u,p,q]=path[j];
     Ref v=canonical(aut(g,u));assert(color(v)==0);
     Edge a=Edge(v)*5+act(g,j%2,p),b=Edge(v)*5+act(g,j%2,q);
     if(!(r[a]=(r[a]+1)%5))r.erase(a);
     if(!(r[b]=(r[b]+4)%5))r.erase(b);
   }
   assert(!r.empty());
   return r;
 }
};
void check(const map<W,vector<int>>& laws){
 Trail path;Basis basis;set<vector<pair<Edge,int>>> collected;
 for(int h=0;h<int(vv.size());h++)if(vv[h].up<0){
   auto& v=vv[h];
   if(v.deg<3)continue;
   Ref u=Ref(h)*32;
   for(int p=0;p<5;p++)if(v.port(p)>=0)
    for(int q=0;q<5;q++)if(v.port(q)>=0&&q!=p){
      int a=(5+q-p)%5;Ref z=cross(u,q);
      for(int b=1;b<5;b++){
        if(cross(z,(v.side+b)%5)<0)continue;
        int s=by(recip(a),recip(b),0);
        for(auto& [w,trans]:laws){
          if(!path.walk(u,p,a,b,w,u))continue;
          for(int t:trans){
            Row r=path.row(prod(t,s));
            int iv=recip(r.begin()->second);for(auto& x:r)x.second=x.second*iv%5;
            if(collected.emplace(r.begin(),r.end()).second)basis.insert(r);
          }
        }
      }
    }
 }
 int rk=basis.table.size();
 cout<<"placed "<<collected.size()<<" rank "<<rk;
 vector<Row> independent;
 vector<string> names;
 for(int len:{2,4})for(int i=0;i<(1<<(2*len));i++){
   W w;string name;for(int j=0;j<len;j++){
      int v=1+((i>>(2*(len-1-j)))&3);
      w.push_back(v);name+=char('0'+v);
   }
   if(len==4&&name.substr(0,2)==name.substr(2))continue;
   assert(path.walk(root(0),0,1,1,w,0));
   Row r=path.row(0);
   if(basis.insert(r,false)){names.push_back(name);independent.push_back(r);}
 }
 for(auto&v:independent)basis.insert(v);
 cout<<" individual "<<independent.size()<<" extra "<<(basis.table.size()-rk)<<endl;
 static vector<string> old;
 if(old.empty()){assert(names.size()==156);old=names;}
 cout<<"losses";for(const auto&w:old)if(!binary_search(names.begin(),names.end(),w))cout<<" "<<w;
 cout<<endl;
}
