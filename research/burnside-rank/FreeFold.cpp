// codex-2f29. Three disjoint supports for arbitrary point labels.
#include "FreeReading.hpp"
namespace {
// Attach each word at the base vertex of an inverse graph. Identifying
// endpoints can force additional identifications for each common label.
class Fold {
    vector<int> parent{0};
    vector<map<int,int>> row{1};

    int find(int v){
        while(v!=parent[v]){
            parent[v]=parent[parent[v]];
            v=parent[v];
        }
        return v;
    }
    void merge(int u,int v){
        vector<pair<int,int>> pending{{u,v}};
        while(!pending.empty()){
            int a=find(pending.back().first),b=find(pending.back().second);
            pending.pop_back();
            if(a==b)continue;
            if(row[a].size()<row[b].size())swap(a,b);
            parent[b]=a;
            for(const auto& [x,z]:row[b]){
                auto [it,ok]=row[a].emplace(x,z);
                if(!ok)pending.emplace_back(it->second,z);
            }
            row[b].clear();
        }
    }
public:
    void add(const Word& w){
        int v=find(0);
        for(int x:w){
            auto it=row[v].find(x);
            if(it!=row[v].end()){
                v=find(it->second);
                continue;
            }
            int u=int(row.size());
            parent.push_back(u);
            row.emplace_back();
            row[v].emplace(x,u);
            row[u].emplace(-x,v);
            v=u;
        }
        merge(0,v);
    }
    bool contains(const Word& w){
        int v=find(0);
        for(int x:w){
            auto it=row[v].find(x);
            if(it==row[v].end())return false;
            v=find(it->second);
        }
        return v==find(0);
    }
};

void enlarge(const set<V>& outside){
    for(const V& p:outside){
        auto inserted=labels.emplace(p,int(labels.size()+1));
        assert(inserted.second);
    }
}
}

int main(int argc,char** argv){
    assert(argc==4);
    readTable();
    const auto first=lines(argv[1],107);
    const auto second=lines(argv[2],70);
    const auto third=lines(argv[3],314);
    for(size_t i=6;i<first.size();++i)mark(spell(first[i]));
    assert(labels.size()==3216&&H.size()==52);
    set<V> outside;
    Word p=productOfFifths(first,6);
    Word lhs=readLoop(H,outside);
    Word rhs=readLoop(p,outside);
    assert(p.size()==479&&lhs.size()==1&&lhs==rhs&&outside.size()==442);
    cout<<"first "<<outside.size()<<endl;
    enlarge(outside);
    outside.clear();

    Word q=productOfFifths(second,second.size());
    lhs=readLoop(H,outside);
    rhs=readLoop(q,outside);
    assert(labels.size()==3658&&q.size()==5310&&lhs.size()==52);
    assert(lhs==rhs&&outside.size()==2680);
    cout<<"second "<<outside.size()<<", product "<<q.size()<<", common "<<lhs.size()<<endl;
    enlarge(outside);
    outside.clear();

    assert(labels.size()==6338);
    lhs=readLoop(H,outside);
    assert(outside.empty());
    Fold folded;
    set<Word> seen;
    for(const auto& code:third){
        Word w=parse(code);
        assert(seen.insert(min(w,inverse(w))).second);
        folded.add(readLoop(power(w,5),outside));
    }
    assert(folded.contains(lhs)&&outside.size()==15103);
    cout<<"third "<<outside.size()<<", roots "<<seen.size()<<", accepted"<<endl;
    return 0;
}
