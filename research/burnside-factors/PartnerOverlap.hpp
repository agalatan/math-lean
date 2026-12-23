// research/burnside-factors/PartnerOverlap.hpp
// codex-2127, #671: exact queue-deficit trace of both greedy orders.
#pragma once
namespace partneroverlap {
void run(int n,bool cyclic,bool shortQuery=false){
    assert(n>=2 && n<=11);
    vector<vector<partnerdep::Code>> buckets(n+1); Word w;
    uint64_t trivial=0;
    for(int len=1;len<=n;++len){
        auto visit=[&](auto&& self,int left)->void{
            if(!left){
                int c=cyclicLength(w);
                if(c<=1){++trivial;return;}
                buckets[cyclic?c:len].push_back(partnerdep::encode(w));return;
            }
            int c=int(w.size())%2;
            for(int e=1;e<5;++e){w.emplace_back(c,e);self(self,left-1);w.pop_back();}
        };
        visit(visit,len);
    }
    Graph g(false);g.measure=true;g.move(0,0,1,true);
    int64_t cumulative=0,loss=0;
    for(int bucket=2;bucket<=n;++bucket){
        if(buckets[bucket].empty())continue;
        Stage st;
        int64_t bad=0,defect=0,phaseChanges=0;
        map<int64_t,int64_t> histogram;
        g.stageCutoff=int(g.g.size());
        for(auto r:buckets[bucket]){
            auto root=partnerdep::decode(r);uint64_t before=st.accepted,overlap=st.overlap;
            st.insert(g,root);if(st.accepted==before)continue;
            bool crossed=st.overlap!=overlap;
            if(crossed)++histogram[g.lastRemoved];
            if(g.lastTorsionDelta||g.fixedCount[0]||g.fixedCount[1]!=1)++phaseChanges;
            if(g.lastDefect){
                ++bad;defect+=g.lastDefect;
                cout<<"loss root="<<name(root)<<" cyclic="<<cyclicLength(root)
                    <<" overlap="<<crossed<<" merged="<<g.lastMerge
                    <<" removed="<<g.lastRemoved<<" redundant="<<g.lastRedundant
                    <<" defect="<<g.lastDefect<<" torsionDelta="<<g.lastTorsionDelta<<endl;
            }
        }
        assert(phaseChanges==0);
        if(n==11 && !cyclic && bucket==11)assert(bad==183 && defect==422);
        cumulative+=st.accepted;loss+=defect;
        cout<<"overlap stage="<<bucket<<" accepted="<<st.accepted<<" overlap="<<st.overlap
            <<" bad="<<bad<<" loss="<<defect<<" phaseChanges="<<phaseChanges;
        assert(g.audit()==cumulative-loss);
        cout<<endl;
        for(auto [m,c]:histogram)cout<<"orbit-loss "<<bucket<<" "<<m<<" "<<c<<endl;
        if(shortQuery){
            assert(cyclic && bucket==2);
            string label,raw;int good=0,bad=0;
            while(cin>>label>>raw){
                if(g.read(partnerprune::parse(raw),false)==g.rep(0)){++good;cout<<"query yes "<<label<<endl;}
                else{++bad;cout<<"query no "<<label<<endl;}
            }
            cout<<"queries good="<<good<<" bad="<<bad<<endl;
            assert(n==11 && good==133 && bad==0);
            return;
        }
        if(bucket+(cyclic?2:1)<=n)g.compact();
    }
    cout<<"overlap final accepted="<<cumulative<<" loss="<<loss<<" trivial="<<trivial<<endl;
    if(n==11)assert(loss==(cyclic?0:422) && cumulative==(cyclic?2782896:2783318) && trivial==5460);
}
}
