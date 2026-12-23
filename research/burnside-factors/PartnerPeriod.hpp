// research/burnside-factors/PartnerPeriod.hpp
// codex-2127, #668. Greedy enumeration ordered by cyclically reduced syllable length.
#pragma once
namespace partnerperiod {
void run(int n){
    assert(n>=2 && n<=11);
    vector<vector<partnerdep::Code>> byCore(n+1);Word w;
    uint64_t trivial=0;
    for(int len=1;len<=n;++len){
        auto visit=[&](auto&& self,int left)->void{
            if(!left){
                int c=cyclicLength(w);
                if(c<=1){++trivial;return;}
                assert(c%2==0);byCore[c].push_back(partnerdep::encode(w));return;
            }
            int c=int(w.size())%2;
            for(int e=1;e<5;++e){w.emplace_back(c,e);self(self,left-1);w.pop_back();}
        };
        visit(visit,len);
    }
    Graph g(false);g.move(0,0,1,true);
    // Counts for the same ball, not a filtration across different radii.
    const uint64_t finalRanks[]={0,0,8,32,152,608,2648,10592,43192,172616,696304,2782896};
    const uint64_t stageAdds[]={0,7808,30168,129920,520872,2094128};
    const uint64_t stageTests[]={0,16384,65536,262144,1048576,4194304};
    const uint64_t stageOverlap[]={0,0,0,48,640,636};
    uint64_t accepted=0, tested=trivial, ball=0;
    for(int len=1;len<=n;++len)ball+=uint64_t(1)<<(2*len);
    cout<<"period trivial roots="<<trivial<<endl;
    for(int c=2;c<=n;c+=2){
        Stage st;
        g.stageCutoff=int(g.g.size());
        for(auto r:byCore[c])st.insert(g,partnerdep::decode(r));
        for(auto r:byCore[c])assert(g.read(fifth(partnerdep::decode(r)),false)==g.rep(0));
        accepted+=st.accepted;tested+=st.tested;
        assert(st.torsion==0);
        if(n==11){
            assert(st.accepted==stageAdds[c/2]);
            assert(st.tested==stageTests[c/2]);
            assert(st.overlap==stageOverlap[c/2]);
        }
        cout<<"period core="<<c<<" tested="<<st.tested<<" added="<<st.accepted<<" total="<<accepted
            <<" overlap="<<st.overlap<<" torsion="<<st.torsion;
        assert(g.audit()==int64_t(accepted));
        cout<<endl;
        if(c+2<=n)g.compact();
    }
    assert(tested==ball && accepted==finalRanks[n]);
    if(n==11)assert(trivial==5460);
}
}
