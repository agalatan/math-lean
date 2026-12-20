#include <algorithm>
#include <array>
#include <unordered_map>
#include <cassert>
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
#include <iostream>
#include <numeric>
#include <map>
#include <vector>
#include <string>
using namespace std;
using Row=vector<int>;
using Chart=vector<array<int,4>>;
Chart G;
int N=0;
string alph="aAbB";
int invc(char c){return (int)alph.find(c)^1;}
string inverse(string w){reverse(w.begin(),w.end());for(char& c:w)c=alph[invc(c)];return w;}
void cleanup(Row& w){
 sort(w.begin(),w.end());int n=0;
 for(int k:w){if(n && w[n-1]==k)n--;else w[n++]=k;}
 w.resize(n);
}
Row add(const Row&x,const Row&y){
 Row w;w.reserve(x.size()+y.size());
 set_symmetric_difference(x.begin(),x.end(),y.begin(),y.end(),back_inserter(w));
 return w;
}
Row path(int g, const string&w){
 Row row;
 int h=g;
 for(char c:w){
   int i=alph.find(c),z=G[h][i];
   if(i<2){row.push_back(h);row.push_back(z);}
   h=z;
 }
 assert(h==g);cleanup(row);return row;
}
Row dual(int g,const string&w){
 Row row;int h=g;
 for(char c:w){
   int i=alph.find(c),z=G[h][i];
   row.push_back(i==0||i==3?z:h);
   h=z;
 }
 assert(h==g);cleanup(row);return row;
}
Row preimages(const Row& curve,const string&w){
 Row out;
 for(int x:curve){
   for(int i=0;i<(int)w.size();i++)if(w[i]=='a'||w[i]=='A'){
     int g=x;
     for(int j=i-1;j>=0;j--)g=G[g][invc(w[j])];
     out.push_back(g);
     g=x;
     for(int j=i;j>=0;j--)g=G[g][invc(w[j])];
     out.push_back(g);
   }
 }
 cleanup(out);
 return out;
}
vector<string> roots;
void enumerate(string w,int n){
 if(!w.empty()&&w<inverse(w)&&w.find_first_of("aA")!=string::npos&&w.find_first_of("bB")!=string::npos)
    roots.push_back(w+w+w+w+w);
 if((int)w.size()==n)return;
 for(char c:alph){
    if(w.size() && w.back()==alph[invc(c)])continue;
    if(w.size()>1&&w.back()==c&&w[w.size()-2]==c)continue;
    enumerate(w+c,n);
 }
}

// Arithmetic in F_5⟨a,b⟩ truncated after degree four with two additional
// coordinates aaabb-aabab and bbbaa-bbaba in degree five.
using State=array<unsigned char,33>;
struct Hash {
    size_t operator()(const State& s) const {
        size_t h=1;
        for(auto x:s) h=31*h+x;
        return h;
    }
};
void prepend(State &x,int b){
    if(!b)x[31]=(x[31]+5+x[18]-x[20])%5;
    else x[32]=(x[32]+5+x[27]-x[25])%5;
    for(int width=8;width>=1;width/=2)for(int j=0;j<width;j++){
        int k=(2+b)*width-1+j;
        x[k]=(x[k]+x[width-1+j])%5;
    }
}
void group(int degree){
    assert(degree==9);
    N=1;
    for(int i=0;i<degree;i++)N*=5;
    G.resize(N);
    State one{};one[0]=1;
    vector<State> elem;
    unordered_map<State,int,Hash> idx;idx.reserve(N);
    elem.reserve(N);elem.push_back(one);idx.emplace(one,0);
    for(int i=0;i<(int)elem.size();++i){
        for(int b=0;b<=1;b++){
            State x=elem[i];
            // Array indices encode a word by prefixing 1 in binary, then subtracting 1.
            // aaab and aaba have indices 16 and 17.
            if(!b)x[32]=(x[32]+5+x[29]-x[28])%5;
            if(b)x[31]=(x[31]+5+x[16]-x[17])%5;
            for(int j=14;j>=0;--j){
                int k=2*j+b+1;
                x[k]=(x[k]+x[j])%5;
            }
            if(!b)for(int j=0;j<3;j++)for(char c:string("babbaa"))prepend(x,c=='b');
            assert(x[1]==0);
            auto newelt=idx.emplace(x,elem.size());
            if(newelt.second)elem.push_back(x);
            int k=newelt.first->second;
            assert(k<N);
            G[i][2*b]=k;
            G[k][2*b+1]=i;
        }
    }
    assert((int)elem.size()==N);
    for(int i=0;i<N;++i)for(int j=0;j<4;++j)assert(G[G[i][j]][j^1]==i);
}
struct DSU{
 Row a;
 DSU(int n):a(n){iota(a.begin(),a.end(),0);}
 int root(int i){while(i!=a[i]){a[i]=a[a[i]];i=a[i];}return i;}
 void merge(int i,int j){i=root(i);j=root(j);if(i!=j)a[j]=i;}
};
// Right multiplication in D8, three low bits x, y, z. Central element is 4.
static int mult(int u,int v){ return u^v^(((u&1)&&((v&2)!=0))?4:0); }
static int inversion(int u){return u^mult(u,u);}
static void certify(const vector<char>& lambda,const Row& mu){
 Row label(N);
 for(int j=0;j<N;++j) label[j]=lambda[j]+2*mu[j];
 auto walk=[&](int start,const string&word){
    int g=start,v=0;
    for(char c:word){
        int i=alph.find(c),h=G[g][i];
        if(i<2)v=mult(v,mult(inversion(label[g]),label[h]));
        g=h;
    }
    assert(g==start);
    return v;
 };
 // Move the discrepancies on ab-faces by altering central coordinates.
 Row parent(N,-1),parEdge(N,-1),odd(N),seen(N),orderV{0};
 parent[0]=0;
 int nbad=0,nfaces=0;
 for(int g=0;g<N;g++)if(!seen[g]){
    int h=g;
    for(int j=0;j<5;++j){
        assert(!seen[h]);seen[h]=1;
        h=G[G[h][0]][2];
    }
    assert(h==g);nfaces++;
    int bit=walk(g,"ababababab");
    assert(bit==0 || bit==4);
    if(bit==0){odd[g]=1;nbad++;}
 }
 assert(nbad%2==0);
 for(int t=0;t<(int)orderV.size();t++){
    int x=orderV[t];
    auto visit=[&](int y,int edge){
        if(parent[y]!=-1)return;
        parent[y]=x;parEdge[y]=edge;orderV.push_back(y);
    };
    visit(G[G[x][0]][2],-1);
    visit(G[G[x][3]][1],-1);
    visit(G[x][1],x);
    visit(G[x][0],G[x][0]);
 }
 assert((int)orderV.size()==N);
 reverse(orderV.begin(),orderV.end());
 for(int x:orderV)if(odd[x]){
    assert(parent[x]!=x);
    odd[parent[x]]^=1;
    if(parEdge[x]>=0)label[parEdge[x]]^=4;
 }
 // Independent final verification of the signed permutations.
 // Include every unreduced word through length five, not only the search roots.
 vector<string> every{""};
 for(int i=0;i<(int)every.size();i++)if(every[i].size()<5){
    for(char c:alph)every.push_back(every[i]+c);
 }
 assert(every.size()==1365);
 // Collect all possible starts of a path with a nonzero first bit.
 // Reverse every partial path from each nonzero lambda site.
 Row candidates(N);
 for(int p=0;p<N;p++)if(lambda[p]){
    for(const string &u:every){
        int g=p;candidates[g]=1;
        for(int j=0;j<5;j++)for(char c:u){
            g=G[g][alph.find(c)];candidates[g]=1;
        }
        assert(g==p);
    }
 }
 const string u="aabbab",v="aB";
 int longbit=walk(0,u+u+u+u+u),shortbit=walk(0,v+v+v+v+v);
 assert(mult(longbit,shortbit)!=mult(shortbit,longbit));
 cout<<"The fifth powers of "<<u<<" and "<<v<<" fail to commute at the origin."<<endl;
 int tested=0,active=0;
 for(int g=0;g<N;g++){
    assert(walk(g,"aaaaa")==0 && walk(g,"bbbbb")==0);
    assert(walk(g,"ababababab")==4);
    if(!candidates[g])continue;
    tested++;
    int mask=0;
    for(const string&u:every){
        int bit=walk(g,u+u+u+u+u);
        mask|=(bit&3);
    }
    assert(mask!=3);
    if(mask==1)active++;
 }
 cout<<"Checked "<<nfaces<<" faces, corrected "<<nbad<<" signs; "
     <<tested<<" candidate starts, "<<active<<" active, "<<8*N<<" points.\n";
}

void test(string w,int k){
 string loop=w+w+w+w+w;
 Row curve=dual(0,loop),target=path(0,loop);
 Row D;
 for(const auto&r:roots){
   auto base=preimages(curve,r);
   D.insert(D.end(),base.begin(),base.end());
 }
 sort(D.begin(),D.end());D.erase(unique(D.begin(),D.end()),D.end());
 vector<Row> rels;
 Row cnt(N,0);
 for(int e:target)cnt[e]++;
 for(int g:D)for(auto&r:roots){
   Row z=path(g,r);
   if(z.empty())continue;
   for(int e:z)cnt[e]++;
   rels.push_back(std::move(z));
 }
 int used=0; DSU d(N);
 for(int j=0;j<N;j++){
    d.merge(j,G[G[j][0]][2]);
    if(!cnt[j])d.merge(j,G[j][1]);else used++;
 }
 map<int,Row> bd;
 for(int j=0;j<N;j++)if(cnt[j]){
    int a=d.root(j),b=d.root(G[j][1]);
    if(a!=b){bd[a].push_back(j);bd[b].push_back(j);cnt[j]+=2;}
 }
 for(auto&kv:bd)rels.push_back(std::move(kv.second));
 vector<Row> piv(N);
 Row idx(N);
 iota(idx.begin(),idx.end(),0);
 sort(idx.begin(),idx.end(),[&](int a,int b){return cnt[a]>cnt[b] || (cnt[a]==cnt[b] && a<b);});
 Row code(N);
 for(int i=0;i<N;i++)code[idx[i]]=i;
 auto order=[&](Row&z){for(int&e:z)e=code[e];sort(z.begin(),z.end());};
 auto reduce=[&](Row&z){while(!z.empty()&&!piv[z.back()].empty())z=add(z,piv[z.back()]);};
 cerr<<"Prepared "<<rels.size()<<" rows in "<<used<<" variables."<<endl;int rank=0;
 for(Row&z:rels){order(z);reduce(z);if(!z.empty()){piv[z.back()]=std::move(z);rank++;}}
 order(target);reduce(target);
 cout<<w<<" n="<<k<<" D="<<D.size()<<" coords="<<used<<" rels="<<rels.size()<<" components="<<bd.size()<<" rank="<<rank<<" possible="<<(!target.empty())<<endl;
 // Recover a partial dual chain hitting the reduced target once.
 assert(!target.empty());
 Row values(N),bits(N);
 values[target.back()]=1;
 for(int i=0;i<N;i++) if(!piv[i].empty()){
    assert(piv[i].back()==i);
    for(int h:piv[i])if(h!=i)values[i]^=values[h];
 }
 for(int i=0;i<N;i++)if(cnt[i])bits[i]=values[code[i]];

 // Complete its ends in the unconstrained graph, using a spanning forest.
 // Vertices i and iab represent the same face; all such edges are free.
 // Each additional free edge j joins j to jA and toggles bit j.
 Row parent(N,-1),parEdge(N,-1),orderV,odd(N);
 for(int j=0;j<N;j++)if(bits[j]){
    odd[j]^=1;odd[G[j][1]]^=1;
 }
 for(int j=0;j<N;j++)if(parent[j]==-1){
    parent[j]=j;
    int start=orderV.size();
    orderV.push_back(j);
    for(int t=start;t<(int)orderV.size();t++){
        int x=orderV[t];
        auto visit=[&](int y,int edge){
            if(parent[y]!=-1)return;
            parent[y]=x;parEdge[y]=edge;orderV.push_back(y);
        };
        visit(G[G[x][0]][2],-1);
        visit(G[G[x][3]][1],-1);
        if(!cnt[x])visit(G[x][1],x);
        if(!cnt[G[x][0]])visit(G[x][0],G[x][0]);
    }
 }
 reverse(orderV.begin(),orderV.end());
 for(int x:orderV)if(odd[x]){
    assert(parent[x]!=x);
    odd[parent[x]]^=1;
    if(parEdge[x]>=0)bits[parEdge[x]]^=1;
 }
 // Direct verification below does not use any elimination or rank results.
 vector<char> lambda(N,0);
 for(int e:curve)lambda[e]=1;
 certify(lambda,bits);
}
int main(){
 group(9);
 enumerate("",5);
 test("aabbab",5);
}
