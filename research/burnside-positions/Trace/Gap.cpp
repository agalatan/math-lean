// codex-2f29. Two missing pairs of mixed norms. Run with assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions to replay the bounds
#endif
using namespace std;
struct Basis {
    vector<string> names;
    map<string,int> id;
    static int runs(const string &x) {
        int n=0, last=-1;
        for(char a:x){ if(last!=a) ++n; last=a; }
        return n;
    }
    static bool dead(const string &x){
        return x.find("aaaa")!=string::npos || x.find("bbbb")!=string::npos;
    }
    void visit(const string &x){
        if(dead(x)||runs(x)>8)return;
        names.push_back(x);
        visit(x+"a");visit(x+"b");
    }
    vector<int> degree;
    array<vector<int>,4> step;
    Basis(){
        visit("");
        sort(names.begin(),names.end(),[](auto &x,auto &y){
            if(runs(x)!=runs(y))return runs(x)<runs(y);
            if(x.size()!=y.size())return x.size()<y.size();
            return x<y;
        });
        assert(names.size()==19681 && names[0]=="");
        for(int i=0;i<int(names.size());++i){
            id[names[i]]=i;degree.push_back(runs(names[i]));
        }
        for(int t=0;t<4;t++)for(auto &w:names){
            char z="abab"[t];
            string s=t<2?z+w:w+z;
            step[t].push_back(dead(s)?-1:runs(s)>8?-2:id.at(s));
        }
    }
};
// A pivot stores just the lower terms. Its implicit top coefficient is one.
struct Solver {
    using Pair=pair<int,int>;
    const Basis &B;
    const int n;
    vector<vector<Pair>> rows;
    vector<bool> pivot;
    vector<int> queue,buf;
    Solver(const Basis &b):B(b),n(int(b.names.size())),rows(n),pivot(n),buf(n){}
    void insert(int top){
        for(int i=top;i>=0;--i){
            int a=buf[i]%5;buf[i]=0;
            if(!a)continue;
            if(pivot[i]){
                for(auto [j,t]:rows[i])buf[j]+=(5-a)*t;
                continue;
            }
            pivot[i]=true;
            for(int j=0;j<i;++j){
                int f=(buf[j]%5)*a*a*a%5;
                buf[j]=0;
                if(f)rows[i].emplace_back(j,f);
            }
            queue.push_back(i);return;
        }
    }
    // Expand each group letter as 1 plus its augmentation difference.
    void term(const string &word,int coeff){
        map<int,int> p{{0,coeff}};
        for(char a:word){
            auto u=p;
            for(auto [i,t]:p){
                int j=B.step[a-'a'+2][i];
                assert(j!=-2);
                if(j>=0)u[j]=(u[j]+t)%5;
            }
            p.swap(u);
        }
        for(auto [i,t]:p)buf[i]+=t;
    }
    void seed(int alt,bool usePowers){
        for(int i=1;i<=4;++i)for(int j=1;j<=4;++j){
            string h=string(i,'a')+string(j,'b');
            string inv=string(5-j,'b')+string(5-i,'a');
            if((i==1&&j==1)||(i==4&&j==4)||(i==2&&j==alt)||(i==3&&j==5-alt)){
                if(usePowers){term(h+h+h,1);term(inv+inv,4);}
            }else{
                term("",1);term(h,1);term(h+h,1);term(inv,1);term(inv+inv,1);
            }
            insert(n-1);
        }
    }
    void close(int cap){
        vector<int> later;
        for(size_t p=0;p<queue.size();++p){
            int i=queue[p];bool retry=false;
            for(auto &op:B.step){
                int hi=op[i];
                auto outside=[&](int j){return j==-2||(j>=0&&B.degree[j]>cap);};
                if(outside(hi)||any_of(rows[i].begin(),rows[i].end(),
                    [&](Pair e){return outside(op[e.first]);})){
                    retry=true;continue;
                }
                if(hi>=0)buf[hi]=1;
                for(auto [k,t]:rows[i]){
                    int j=op[k];
                    if(j>=0){buf[j]+=t;hi=max(hi,j);}
                }
                insert(hi);
            }
            if(retry)later.push_back(i);
        }
        later.swap(queue);
    }
    void check(int alt,bool usePowers){
        assert(alt==2||alt==3);
        seed(alt,usePowers);
        for(int r=usePowers?6:4;r<=8;++r)close(r);
        assert(all_of(buf.begin(),buf.end(),[](int a){return !a;}));
        array<int,9> gaps{};
        for(int i=0;i<n;++i)if(!pivot[i])++gaps[B.degree[i]];
        cout<<"11,2"<<alt<<" powers="<<usePowers<<" gaps";
        for(int x:gaps)cout<<" "<<x;
        cout<<endl;
        if(usePowers){
            array<int,9> expected{1,6,18,54,alt==2?129:121,alt==2?71:65,6,0,0};
            assert(expected==gaps);
        }else{
            array<int,9> expected{1,6,18,54,alt==2?143:144,alt==2?89:97,alt==2?7:8,0,0};
            assert(expected==gaps);
        }
    }
};
int main(int argc,char** argv){
    Basis B;
    for(int t:{2,3})if(argc==1||stoi(argv[1])==t)
        Solver(B).check(t,argc<3||stoi(argv[2]));
}
