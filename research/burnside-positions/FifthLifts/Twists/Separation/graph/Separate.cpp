// codex-2f29. Folding and sphere enumeration adapted from LocalAction.cpp.
#include <array>
#include <map>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Run with assertions enabled
#endif
using namespace std;
using Id=uint32_t;
using Word=vector<int>;
using Clock=chrono::steady_clock;
const string letters="xXyY";
Word inverse(Word a){reverse(a.begin(),a.end());for(int& x:a)x^=1;return a;}
Word operator+(Word a,const Word& b){a.insert(a.end(),b.begin(),b.end());return a;}
Word power(const Word& a,int n){Word r;while(n-->0)r=r+a;return r;}
Word cj(const Word& a,const Word& b){return inverse(b)+a+b;}
Word cm(const Word& a,const Word& b){return inverse(a)+cj(a,b);}
struct Node{Id parent,to[2];};
struct Graph{
 static constexpr size_t bits=19,mask=(1<<bits)-1;
 vector<Node*> pool;
 Id count=0,live=0,cap;
 uint64_t closures=0;
 vector<pair<Id,Id>> pending;
 Graph(Id c):cap(c){make(); make();live=1;}
 Node& operator[](Id i){return pool[i>>bits][i&mask];}
 Id make(){
    if(count==cap){cerr<<"vertex cap reached, no result at this radius"<<endl;exit(2);}
    if(!(count&mask))pool.push_back(new Node[1<<bits]);
    Id n=count++; (*this)[n]={n,{0,0}};live++;return n;
 }
 Id root(Id a){
    while((*this)[a].parent!=a){Id p=(*this)[a].parent;a=(*this)[a].parent=(*this)[p].parent;}
    return a;
 }
 Id go(Id a,int j){Id b=(*this)[a].to[j];return b?root(b):0;}
 Id step(Id a,int sym,bool extend){
    int j=sym>>1;Id b=go(a,j);
    if(!b && extend){
       Id p=a;
       for(int i=1;i<5;i++){Id q=make();(*this)[p].to[j]=q;p=q;}
       (*this)[p].to[j]=a;b=go(a,j);
    }
    if(b && (sym&1))for(int i=0;i<3;i++){b=go(b,j);assert(b);}
    return b;
 }
 void merge(Id a,Id b){
    pending.emplace_back(a,b);
    while(!pending.empty()){
       auto [u,v]=pending.back();pending.pop_back();u=root(u);v=root(v);
       if(u==v)continue;
       if(u>v)swap(u,v);
       (*this)[v].parent=u;live--;
       for(int j=0;j<2;j++){
          Id p=go(u,j),q=go(v,j);
          if(q&&!p)(*this)[u].to[j]=q;
          if(p&&q&&p!=q)pending.emplace_back(p,q);
       }
    }
 }
 void trace(const Word& w){Id p=1;for(int x:w)p=step(p,x,true);}
 void impose(const Word& w,int copies,Id at=1){
    int n=w.size(),i=0,k=n*copies;Id a=root(at),b=a;
    while(i<k){Id c=step(a,w[i%n],false);if(!c)break;a=c;i++;}
    if(i==k){if(a!=b){closures++;merge(a,b);}return;}
    while(k>i){Id c=step(b,w[(k-1)%n]^1,false);if(!c)break;b=c;--k;}
    while(i<k){a=step(a,w[i%n],true);i++;}
    merge(a,b);
 }
 void finish(){
   Id total=0;
   for(Id i=1;i<count;i++)if(root(i)==i){
     total++;
     for(int j=0;j<2;j++){Id v=go(i,j); (*this)[i].to[j]=v?v:i;}
   }
   assert(total==live);
   for(Id i=1;i<count;i++)if(root(i)==i)for(int j=0;j<2;j++){
      Id v=i;for(int k=0;k<5;k++)v=(*this)[v].to[j];assert(v==i);
   }
 }
 Id read(Id p,const Word& w)const{
   for(int i:w){int n=(i&1)?4:1;while(n-->0)p=pool[p>>bits][p&mask].to[i>>1];}
   return p;
 }
};
template<class F> void enumerate(Word& w,int len,int gen,const F& f){
  if(len==0){f(w);return;}
  for(int m=0;m<2;m++){
    w.push_back(2*gen+m);enumerate(w,len-1,gen^1,f);
    if(len>=2){w.push_back(2*gen+m);enumerate(w,len-2,gen^1,f);w.pop_back();}
    w.pop_back();
  }
}
template<class F> void sphere(int n,const F& f){
  Word w;for(int g:{0,1})enumerate(w,n,g,f);
}
Word parse(const string& s){
    Word w;
    for(char c:s){auto k=letters.find(c);assert(k<4);w.push_back(int(k));}
    return w;
}
vector<string> names[2]={
 {"yxyyxxyxy","XYX","yxyyXXyXXyxy","","yxyyx","yxyy","XYXXYxYXX","XYXYXYYXX","yxyyxyxy","YXYX","yxyyXXyXXyxyX","yxyyxxyXX"},
 {"yxyyxxyxy","XYXYXYxy","yxyyx","XYXYXXyx","yxyyxxyXyx","yxyyxYX","XYXYXYYXyyxy","yxyyXYxx","XYXYXYYX","XYXYXXyyx","yxYx","yxyyxxyxyx","yxyyXyx","yxyyXYxYx"}
};
Word W=parse("YXyXYxxyXXYxxyXYXyxYxyXYXyxxYXXyxxYXyXYxyx");
Word X={0},Y={2},E=cm(Y,cj(Y,X));
Word twist(int s){
    return cm(Y,cj(Y,X)+parse(s?"YY":"yy")+inverse(cj(Y,X+X)));
}
vector<Word> tests(int s){
    vector<Word> ts;
    for(auto g:names[s])ts.push_back(cm(W,cj(E,inverse(parse(g)))));
    return ts;
}
Id walk(Graph& G,Id p,const Word& w,bool extend=true){
    for(auto x:w){
        p=G.step(p,x,extend);
        if(!p)break;
    }
    return p;
}
void roots(int n,const auto& f){
    for(int k=1;k<=n;k++)sphere(k,[&](const Word&w){
        if(w<inverse(w))f(w);
    });
}
template<class F> void ball(int d, const F& f){
    if(d>=0) f(Word{});
    for(int j=1;j<=d;j++)sphere(j,f);
}
// Directed graph completed to a right action. A point between an X-run
// and a Y-run contributes a signed crossing, preserving both generator laws.
template<class F> Id read(Graph& G,Id p,const Word& w,const F& f){
    for(int c:w){
        if(c<2) f(p,1);
        for(int i=(c&1)?4:1;i;i--)p=G[p].to[c>>1];
        if(c<2) f(p,-1);
    }
    return p;
}
// Neighbourhoods of the distinguished commutator paths and the common root.
int main(int argc,char** argv){
    assert(argc==8);
    int s=atoi(argv[1]),n=atoi(argv[2]),d=atoi(argv[3]),l=atoi(argv[4]),m=atoi(argv[5]),e=atoi(argv[6]),a=atoi(argv[7]);
    assert(n>=0 && n<=20 && d>=0 && d<=18 && a>=0 && a<=12 && l>=1 && l<=8 && e<=15);
    assert((s==0||s==1)&&m>0&&m<=4200&&e>=0);
    Graph G(Id(m)*1000000u);
    auto ts=tests(s); Word t=twist(s);
    vector<Word> base={t};
    roots(l,[&](const Word& w){base.push_back(power(w,5));});
    auto report=[&](string label){
        cout<<s<<" "<<label<<" count="<<G.count<<" live="<<G.live<<" forced="<<G.closures;
        cout<<" E="<<walk(G,1,E,false)<<" W="<<walk(G,1,W,false)<<endl;
    };
    ball(e,[&](const Word& h){
        Id p=walk(G,1,h);
        for(auto& r:ts)G.impose(r,1,p);
    });
    report("tests");
    auto paths=[&](const auto& f){
        ball(d,[&](const Word& h){f(1,h);});
        if(a<0)return;
        for(auto& r:ts){
            Id p=1;
            for(int c:r){
                p=G.step(G.root(p),c,false);
                assert(p);
                ball(a,[&](const Word& h){f(G.root(p),h);});
            }
            assert(G.root(p)==1);
        }
    };
    paths([&](Id q,const Word& h){
        Id p=walk(G,q,h);
        for(auto& r:base)G.impose(r,1,p);
    });
    report("laws");
    roots(n,[&](const Word& w){G.impose(w,5);});
    report("roots");
    G.finish();
    // New labels are available only at vertices never previously used.
    vector<bool> seen(G.count);
    map<Id,Word> value;
    // First protect every loop except the distinguished ones and the path neighbourhoods.
    vector<int8_t> owner(G.count,-1);
    auto lock=[&](Id p,const Word& w,int j){
        vector<pair<Id,int>> v;
        assert(read(G,p,w,[&](Id i,int k){
            if(!v.empty() && v.back()==make_pair(i,-k))v.pop_back();
            else v.emplace_back(i,k);
        })==p);
        for(auto [q,c]:v)owner[q]=owner[q]==-1?j:-2;
    };
    for(int j=0;j<int(ts.size());j++)lock(1,ts[j],j);
    ball(e,[&](const Word& h){
        Id p=G.read(1,h);
        if(p!=1)for(auto& r:ts)lock(p,r,-2);
    });
    ball(d,[&](const Word& h){
        Id p=G.read(1,h);
        for(auto& r:base)lock(p,r,-2);
    });
    roots(n,[&](const Word& w){lock(1,power(w,5),-2);});
    for(Id i=1;i<G.count;i++)seen[i]=owner[i]==-2;
    owner.clear();owner.shrink_to_fit();
    // Solve by substitution in a free group with assigned outputs.
    using Lit=int64_t;
    using Expr=vector<Lit>;
    map<Id,Expr> deps;
    auto push=[](Expr& z,Lit a){if(!z.empty()&&z.back()==-a)z.pop_back();else z.push_back(a);};
    int badRows=0;
    auto row=[&](Id p,const Word& w,int j){
        Expr u;
        assert(read(G,p,w,[&](Id q,int k){
            if(!seen[q])push(u,k*Lit(q));
        })==p);
        if(j>=0)u.push_back(-Lit(G.count)-j);
        while(true){
            while(u.size()>=2&&u.front()==-u.back()){u.erase(u.begin());u.pop_back();}
            if(!u.size())return;
            int pivot=-1;Lit maxId=0;
            for(int i=0;i<int(u.size());i++)if(abs(u[i])<G.count&&abs(u[i])>maxId){
                maxId=abs(u[i]);pivot=i;
            }
            if(pivot<0){badRows++;return;}
            auto it=deps.find(maxId);
            if(it!=deps.end()){
                Expr z;
                for(Lit a:u){
                    if(a==maxId)for(Lit b:it->second)push(z,b);
                    else if(a==-maxId)for(auto i=it->second.rbegin();i!=it->second.rend();i++)push(z,-*i);
                    else push(z,a);
                }
                u.swap(z);continue;
            }
            int times=0;
            for(Lit a:u)times+=abs(a)==maxId;
            if(times>1){badRows++;return;}
            Expr z;
            if(u[pivot]>0){
                for(int i=1;i<int(u.size());i++)push(z,-u[(pivot+u.size()-i)%u.size()]);
            }else{
                for(int i=1;i<int(u.size());i++)push(z,u[(pivot+i)%u.size()]);
            }
            deps[maxId]=std::move(z);return;
        }
    };
    for(int j=0;j<int(ts.size());j++)row(1,ts[j],j);
    paths([&](Id q,const Word& h){Id p=G.read(q,h);for(auto& r:base)row(p,r,-1);});
    cout<<"deps="<<deps.size()<<" unhandled="<<badRows<<endl;
    for(auto& [p,z]:deps){
        Word w;
        auto put=[&](int i){if(!w.empty()&&w.back()==(i^1))w.pop_back();else w.push_back(i);};
        for(Lit l:z){
            if(abs(l)>=G.count)put(2*(abs(l)-G.count)+(l<0));
            else if(value.count(abs(l)))for(int i:l>0?value[abs(l)]:inverse(value[abs(l)]))put(i);
        }
        if(!w.empty())value[p]=std::move(w);
    }
    cout<<"nonzero="<<value.size()<<endl;
    // Check directly from the completed table and the final function value.
    // The following does not use any of the row operations or the parent pointers.
    deps.clear();
    seen.assign(G.count,false);
    for(const auto& [p,w]:value)seen[p]=true;
    auto verify=[&](Id p,const Word& w,int copies,int j){
        Word z;
        auto put=[&](int i){
            if(!z.empty()&&z.back()==(i^1))z.pop_back();else z.push_back(i);
        };
        Id q=p;
        for(int i=0;i<copies;i++)for(int c:w){
            if(c<2 && seen[q])for(int x:value.at(q))put(x);
            for(int k=0;k<((c&1)?4:1);k++)q=G[q].to[c>>1];
            if(c<2 && seen[q])for(int x:inverse(value.at(q)))put(x);
        }
        assert(q==p);
        assert(j>=0 ? z==Word{2*j}:z.empty());
    };
    // Independent enumeration appending single letters.
    auto scan=[&](int depth,const auto& f){
        Word w;
        auto dfs=[&](auto&& self,int last,int run,int left)->void {
            f(w);
            if(left)for(int c=0;c<4;c++){
                if((c^1)==last||(last==c&&run==2))continue;
                w.push_back(c);self(self,c,last==c?run+1:1,left-1);w.pop_back();
            }
        };
        dfs(dfs,-1,0,depth);
    };
    uint64_t testsChecked=0,local=0,fifths=0;
    scan(e,[&](const Word& h){
        Id p=G.read(1,h);
        for(int j=0;j<int(ts.size());j++){
            verify(p,ts[j],1,p==1?j:-1);testsChecked++;
        }
    });
    cout<<"test loops="<<testsChecked<<endl;
    uint64_t near=0;
    vector<bool> done(G.count);
    auto inspect=[&](Id p){
        if(done[p])return;
        done[p]=true;
        verify(p,t,1,-1);near++;
        scan(l,[&](const Word& w){if(!w.empty()){verify(p,w,5,-1);local++;}});
    };
    scan(d,[&](const Word& h){inspect(G.read(1,h));});
    for(auto& r:ts){
        Id p=1;
        for(int c:r){
            p=G.read(p,Word{c});
            scan(a,[&](const Word& h){inspect(G.read(p,h));});
        }
        assert(p==1);
    }
    cout<<"law vertices="<<near<<" local fifths="<<local<<endl;
    scan(n,[&](const Word& w){if(!w.empty()){verify(1,w,5,-1);fifths++;}});
    cout<<"root fifths="<<fifths<<" success sign="<<(s?-2:2)<<endl;
}
