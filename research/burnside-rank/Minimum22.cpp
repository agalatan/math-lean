// codex-2f29. A support lower bound for multipliers on the projected subgroup.
#include "FreeReading.hpp"
#include <sstream>
namespace {
Word indices(const string& s){
    istringstream input(s);
    Word ids;
    string normalized;
    int x;
    while(input>>x){
        assert(-96<=x&&x<=96&&x!=0);
        if(!ids.empty())normalized+=" ";
        normalized+=to_string(x);
        ids.push_back(x);
    }
    assert(!ids.empty()&&s==normalized);
    return ids;
}
void emit(Word& out,int x){
    if(!out.empty()&&out.back()==-x)out.pop_back();
    else out.push_back(x);
}
}
int main(int argc,char** argv){
    assert(argc==3);
    readTable();
    const auto first=lines(argv[1],107);
    for(size_t i=0;i<6;++i)assert(parse(first[i]).size()<=23);
    for(size_t i=6;i<first.size();++i)mark(spell(first[i]));
    assert(labels.size()==3216);
    set<V> ignored;
    vector<Word> row={{},readLoop(H,ignored)};
    const auto file=lines(argv[2],159);
    for(size_t i=0;i<95;++i){
        Word w=parse(file[i]);
        assert(w.size()<=22);
        row.push_back(readLoop(power(w,5),ignored));
    }
    assert(file[95]=="proofs");
    // All the following reductions take place in the free group of point labels.
    map<int,int> value;
    int required=0;
    for(size_t i=96;i<157;++i){
        Word out;
        int degree=0;
        for(int x:indices(file[i])){
            const auto& v=row.at(abs(x));
            if(x>0)for(int a:v)emit(out,a);
            else for(auto it=v.rbegin();it!=v.rend();++it)emit(out,-*it);
            degree+=(x==1)-(x==-1);
        }
        assert(out.size()==1&&out.front()>0);
        assert(value.emplace(out.front(),degree).second);
        required+=degree%5!=0;
    }
    assert(required==49&&value.size()==61);
    assert(file[157].rfind("pins ",0)==0);
    const Word pins=indices(file[157].substr(5));
    assert(pins.size()==7);
    int center=0;
    set<int> neighbors;
    for(int id:pins){
        assert(id>=2);
        const auto& v=row.at(id);
        assert(v.size()==2&&v[0]>0&&v[1]<0);
        if(!center)center=v[0];
        assert(v[0]==center&&-v[1]!=center);
        assert(!value.count(-v[1])&&neighbors.insert(-v[1]).second);
    }
    // Either all eight points are used, or the center has multiplier zero.
    assert(value.emplace(center,0).second);
    assert(file[158].rfind("pairs ",0)==0);
    const Word pairs=indices(file[158].substr(6));
    assert(pairs.size()==8);
    set<int> other;
    for(int id:pairs){
        assert(id>=2);
        int sum=0,count=0;
        for(int x:row.at(id)){
            auto it=value.find(abs(x));
            if(it==value.end()){
                assert(other.insert(abs(x)).second);
                ++count;
            }else sum+=(x>0?1:-1)*it->second;
        }
        assert(count==2&&sum%5!=0);
    }
    cout<<"forced "<<required<<", pins "<<pins.size()<<", disjoint pairs "
        <<pairs.size()<<", minimum support "<<required+pairs.size()<<endl;
    return 0;
}
