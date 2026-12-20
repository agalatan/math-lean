// codex-2f29. An upper bound for core representatives, not for their conjugators.
// Every discarded class is accounted for using only strictly shorter roots.
#include "Common.hpp"
#include <unordered_map>

struct Partition {
    std::vector<int> parent;
    explicit Partition(int n) : parent(n+1,-1) {}
    int find(int i) {
        if(parent[i]<0) return i;
        return parent[i]=find(parent[i]);
    }
    void link(int i,int j) {
        i=find(i); j=find(j);
        if(i==j) return;
        if(parent[i]>parent[j])std::swap(i,j);
        parent[i]+=parent[j]; parent[j]=i;
    }
};
char factor(char c){return c|32;}
// Normalize to the smallest signed rotation (or inverse rotation) starting
// with an a syllable and ending with a b syllable. Single factors cost zero.
Word key(Word w){
    w=normal(w);
    while(w.size()>1 && factor(w.back())==factor(w.front())){
        size_t k=1;
        while(k<w.size() && factor(w[k])==factor(w[0]))k++;
        if(k==w.size())return {};
        w=normal(w.substr(k)+w.substr(0,k));
    }
    if(w.size()<2)return {};
    Word best;
    for(const Word& s : {w,inv(w)}){
        size_t last=s.size()-1;
        for(size_t j=0;j<s.size();last=j++)
            if(factor(s[j])=='a' && factor(s[last])=='b'){
                auto r=s.substr(j)+s.substr(0,j);
                if(best.empty() || r<best)best=r;
            }
    }
    check(!best.empty());
    return best;
}
void run(int n, bool list){
    std::vector<Word> words(1);
    std::unordered_map<Word,int> idx;
    auto visit=[&](auto&& self,const Word& w,bool b)->void{
        if(int(w.size())==n){
            if(!b && w==key(w)){
                idx[w]=int(words.size()); words.push_back(w);
            }
            return;
        }
        for(char c: b?Word("bB"):Word("aA"))
            for(int i=1;i<=2 && int(w.size())+i<=n;i++)self(self,w+Word(i,c),!b);
    };
    visit(visit,{},false);
    Partition part(int(words.size())); // zero denotes a redundant root
    for(int k=1;k<int(words.size());k++){
        const Word& w=words[k];
        if((w+w).find(w,1)<w.size()){part.link(k,0);continue;}
        Word ww=w+w;
        for(int i=0;i<n;i++)for(int d=2;5*d<=2*n;d++){
            int t=(5*d+1)/2;
            if(ww.compare(i,t-d,ww,i+d,t-d))continue;
            if(2*t>5*d){part.link(k,0);continue;}
            Word rel=power(ww.substr(i,d),5);
            check(rel.compare(0,t,ww,i,t)==0);
            auto u=key(inv(rel.substr(t))+ww.substr(i+t,n-t));
            check(int(u.size())<=n);
            if(int(u.size())<n)part.link(k,0);
            else part.link(k,idx.at(u));
        }
    }
    std::map<int,int> reps;
    int kept=0;
    for(int i=1;i<int(words.size());i++)if(part.find(i)!=part.find(0)){
        kept++;reps.emplace(part.find(i),i);
    }
    std::cout<<"length="<<n<<" classes="<<words.size()-1
             <<" shorter="<<words.size()-1-kept<<" selected="<<reps.size()<<std::endl;
    if(list)for(auto [k,j]:reps)std::cout<<words[j]<<'\n';
}
int main(int argc,char** argv){
    check(argc==2 || argc==3);
    int end=std::stoi(argv[1]);
    check(end>=2 && end<=18);
    for(int n=2;n<=end;n++)run(n,argc==3);
}
