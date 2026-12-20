// codex-2f29. Resolve three critical circuits by gluing opposite sides.
#include "Common.hpp"
#include <numeric>
struct Corner {int start,stop;};
struct Gluing {
    std::map<int,std::vector<Corner>> sides;
    int corners=0,faces=0; std::vector<int> faceOf;
    void attach(Path p,int coeff){
        if(coeff==4) {
            std::reverse(p.begin(),p.end());
            for(int& i:p) i=-i;
        } else check(coeff==1);
        for(int i=0;i<int(p.size());i++)
            sides[p[i]].push_back({corners+i,corners+(i+1)%int(p.size())});
        faceOf.insert(faceOf.end(),p.size(),faces);corners+=p.size(); faces++;
    }
    void best(){
        std::vector<std::vector<std::pair<Corner,Corner>>> options(1);
        for(auto& [x,p]:sides)if(x>0) {
            auto& m=sides.at(-x);check(p.size()==m.size());
            std::vector<int> perm(p.size()); std::iota(perm.begin(),perm.end(),0);
            auto first=options.size();
            int rep=0;
            do {
                for(size_t j=0;j<first;j++){
                    if(rep) {
                        auto v=options[j];v.resize(v.size()-p.size());options.push_back(std::move(v));
                    }
                    auto& q=rep?options.back():options[j];
                    for(size_t k=0;k<p.size();k++)q.emplace_back(p[k],m[perm[k]]);
                }
                rep++;
            } while(std::next_permutation(perm.begin(),perm.end()));
        }
        int best=-100000,idx=-1;
        for(int j=0;j<int(options.size());j++){
            std::vector<int> parent(corners); std::iota(parent.begin(),parent.end(),0);
            auto find=[&](int i){while(i!=parent[i])i=parent[i];return i;};
            int vertices=corners;
            auto unite=[&](int i,int k){i=find(i);k=find(k);if(i!=k){parent[i]=k;--vertices;}};
            for(auto& [a,b]:options.at(j)){
                unite(a.start,b.stop);unite(a.stop,b.start);
            }
            int chi=vertices-corners/2+faces;
            if(chi>best){best=chi;idx=j;}
            if(chi==2) break;
        }
        check(best==2 && idx>=0);
        check(2*options.at(idx).size()==size_t(corners));
        std::vector<int> component(faces); std::iota(component.begin(),component.end(),0);
        auto root=[&](int i){while(i!=component[i])i=component[i];return i;};
        for(auto& [a,b]:options.at(idx)){
            int u=root(faceOf[a.start]),v=root(faceOf[b.start]);
            if(u!=v)component[u]=v;
        }
        for(int i=1;i<faces;i++) check(root(i)==root(0));
        std::cout<<"connected pairs="<<corners/2<<" faces="<<faces<<" maxChi="<<best<<" choice="<<idx<<" ";
    }
};
int main(int argc,char** argv){
    check(argc==2);
    int n=std::stoi(argv[1]);
    Words roots=ball(n);
    std::vector<std::vector<std::pair<int,Word>>> tests={
{{4,"AB"},{1,"aBAA"},{4,"abABBA"},{4,"AbABBa"},{1,"ABBABBa"},{1,"AABBaBBaa"},{1,"bbaBBAbABB"},{4,"AbbaBAABBa"},{4,"AbbaBBAbABBa"},{1,"ABaBaBAAbAba"},{4,"ABBAbABBabba"},{1,"AABBABBaBBabbaa"},{4,"AABBa"},{4,"abABB"},{4,"ABabababaBa"},{1,"AAbbABABABAB"},{1,"aabababababbABB"}},
{{1,"AB"},{4,"aBAA"},{1,"abABBA"},{1,"AbABBa"},{4,"ABBABBa"},{4,"AABBaBBaa"},{4,"bbaBBAbABB"},{1,"AbbaBAABBa"},{1,"AbbaBBAbABBa"},{4,"ABaBaBAAbAba"},{1,"ABBAbABBabba"},{4,"AABBABBaBBabbaa"},{1,"AABBa"},{4,"abABB"},{1,"ABabababaBa"},{4,"AAbbABABABAB"},{1,"aBABABABABAbABB"}},
{{4,"aB"},{1,"AAba"},{1,"bbaBAbbABB"},{1,"ABBaBAbbAbba"},{1,"AbbaBBABBABBa"},{4,"BABB"},{1,"aBaBA"},{4,"ABBABa"},{1,"AbbaBaBABBa"},{1,"AAbABaBaBaa"},{1,"abABB"},{1,"BAbbAbbAbaBaBaB"}},

    };
    for(auto& test:tests)for(auto& t:test)roots.push_back(t.second);
    Fold f;
    for(auto& u:v)f.loop(u);
    for(auto& u:roots)f.loop(power(u,5));
    auto g=f.finish();f=Fold{};
    Solve ab;
    for(int j=0;j<4;j++) {
        Vec e{};e[j]=1;
        check(ab.reduce(count(walk(g.first,g.second,v[j])),e)==Vec{});
    }
    for(auto& u:roots)check(ab.reduce(count(walk(g.first,g.second,power(u,5))),Vec{})==Vec{});
    auto first=ab.solution();
    std::cout<<"n="<<n<<std::endl;
    for(auto& test:tests) {
        Gluing gl; Row seq,inc;
        std::map<int,int> signedInc,occ;
        std::vector<Test> eq(4);
        for(auto& [c,w]:test){
            auto p=walk(g.first,g.second,power(w,5));
            auto z=evaluate(p,first,{});
            seq[int(eq.size())]=c;
            eq.push_back({p,{},z});
            Path path;
            for(int j:p){
                plus(inc,std::abs(j),j>0?c:-c);
                if(!path.empty()&&path.back()==-j)path.pop_back();else path.push_back(j);
            }
            size_t k=0;
            while(k*2<path.size()&&path[k]==-path[path.size()-1-k]) k++;
            gl.attach(Path(path.begin()+k,path.end()-k),c);
            for(size_t j=k;j<path.size()-k;j++) {
                signedInc[std::abs(path[j])]+=(c==1?1:-1)*(path[j]>0?1:-1);
                occ[std::abs(path[j])]++;
            }
        }
        check(inc.empty());
        for(const auto& item:signedInc)check(item.second==0);
        gl.best(); Stats st=stats(seq,g.first,eq,first,{});
        std::cout<<"b="<<st.b<<" t="<<st.t<<" s="<<st.s<<" special="<<st.special<<" edges="<<occ.size();
        std::map<std::pair<int,int>,int> out;
        for(auto [i,c]:occ)out[{c,std::abs(signedInc[i])}]++;
        for(auto [i,c]:out)std::cout<<" m("<<i.first<<","<<i.second<<")="<<c;
        std::cout<<std::endl;
    }
}
