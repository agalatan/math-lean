// research/burnside-factors/PartnerPrune.hpp
// codex-2127, #668. Rebuild the exact subgroup without homology pivots.
#pragma once
#include <fstream>
#include <set>
namespace partnerprune {
using partnerdep::Code;
using partnerdep::encode;
using partnerdep::decode;
Word parse(const string& s){
    assert(s.size()%2==0);
    Word w;
    for(size_t i=0;i<s.size();i+=2){
        assert((s[i]=='x'||s[i]=='y')&&s[i+1]>='1'&&s[i+1]<='4');
        w.emplace_back(s[i]=='y',s[i+1]-'0');
    }
    assert(name(w)==s);return w;
}
void save(const vector<Code>& roots,const string& path){
    ofstream out(path,ios::binary);
    out.write(reinterpret_cast<const char*>(roots.data()),roots.size()*sizeof(Code));
    assert(out.good());
}
void run(const string& list,const string& pivots,int core=0){
    ifstream in(list,ios::binary),p(pivots);
    assert(in.good()&&p.good());
    assert(core==0||core==2||core==4||core==6||core==8);
    set<Code> skip;string s;
    while(p>>s)assert(skip.insert(encode(parse(s))).second);
    assert(skip.size()==422);
    Graph g(false);g.move(0,0,1,true);
    Code r;int last=0;
    uint64_t count=0,kept=0,added=0;
    vector<Code> removed;
    const Code example=encode(parse("x4y1x1y1x3y4x1y4x4y4x1"));
    while(in.read(reinterpret_cast<char*>(&r),sizeof(r))){
        ++count;assert(r!=example);
        Word w=decode(r);
        int n=int(w.size());assert(n>=last && n<=11);
        if(n!=last){
            if(last){cout<<"prune stage "<<last<<" kept="<<kept<<" added="<<added<<" points="<<g.g.size()<<endl;g.compact();}
            last=n;
        }
        if(skip.count(r)){removed.push_back(r);continue;}
        if(core && cyclicLength(w)>core)continue;
        ++kept;
        Word z=fifth(w);
        if(g.read(z,false)!=g.rep(0)){++added;g.fold(g.read(z),0);}
    }
    assert(in.eof()&&in.gcount()==0);
    assert(count==2783318 && removed.size()==422);
    if(!core)assert(kept==2782896);
    assert(added==kept);
    cout<<"prune stage "<<last<<" kept="<<kept<<" added="<<added<<" points="<<g.g.size()<<endl;
    int good=0,bad=0;
    if(core){
        string label,raw;
        while(cin>>label>>raw){
            if(g.read(parse(raw),false)==g.rep(0))++good;
            else {++bad;cout<<"primitive missing "<<label<<" "<<raw<<endl;}
        }
        cout<<"primitive core="<<core<<" good="<<good<<" bad="<<bad<<endl;
        const int expectedGood[]={0,0,555,0,720,0,857,0,1197};
        const int expectedKept[]={0,0,7006,0,37174,0,167126,0,688354};
        assert(good+bad==1592);
        assert(good==expectedGood[core] && kept==uint64_t(expectedKept[core]));
        if(core==8)assert(g.read(fifth(decode(example)),false)!=g.rep(0));
        return;
    }
    for(Code q:removed){
        if(g.read(fifth(decode(q)),false)==g.rep(0))++good;
        else {++bad;cout<<"prune missing "<<name(decode(q))<<endl;}
    }
    cout<<"prune omitted good="<<good<<" bad="<<bad<<endl;
    assert(good==422 && bad==0);
    g.audit();cout<<endl;
}
}
