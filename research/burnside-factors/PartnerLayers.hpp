// research/burnside-factors/PartnerLayers.hpp
// codex-2127, #671. Enumerate fixed cyclic lengths without visiting the whole ball.
#pragma once
namespace partnerlayers {
template<typename F>
void layer(int n,int m,F visit){
    assert(n>=m && m>=2 && m%2==0);
    for(int len=m;len<=n;++len){
        if(len%2==0 && len!=m)continue;
        // An odd length has k inverse end pairs and a noninverse junction.
        int k=len==m?0:(len-m-1)/2;
        Word w(len);
        auto rec=[&](auto&& self,int i)->void{
            if(i==len-k){
                for(int j=0;j<k;++j)w[len-j-1]={j%2,5-w[j].second};
                assert(cyclicLength(w)==m);
                visit(w);return;
            }
            for(int e=1;e<5;++e){
                if(len!=m && i==len-k-1 && e+w[k].second==5)continue;
                w[i]={i%2,e};self(self,i+1);
            }
        };
        rec(rec,0);
    }
}
void run(int n,int last){
    assert(last==4 && n>=4 && n<=17);
    Graph g(false);g.measure=true;g.move(0,0,1,true);
    int64_t accepted=0,loss=0;
    for(int m=2;m<=last;m+=2){
        Stage st;
        g.stageCutoff=int(g.g.size());
        int64_t bad=0,defect=0;
        layer(n,m,[&](const Word& root){
            uint64_t before=st.accepted;
            st.insert(g,root);if(st.accepted==before)return;
            assert(g.fixedCount[0]==0 && g.fixedCount[1]==1);
            if(g.lastDefect){
                cout<<"loss root="<<name(root)<<" cyclic="<<m<<" defect="<<g.lastDefect<<endl;
                ++bad;defect+=g.lastDefect;
            }
        });
        assert(st.tested==(uint64_t(1)<<(2*(m+(n-m+1)/2))));
        assert(bad==defect && bad==((m==4 && n==17)?24:0));
        if(n==17){
            assert(st.accepted==(m==2?452624u:1744720u));
            assert(st.overlap==(m==2?0u:816u));
        }
        accepted+=st.accepted;loss+=defect;
        cout<<"radius="<<n<<" layer="<<m<<" tested="<<st.tested<<" added="<<st.accepted
            <<" overlap="<<st.overlap<<" bad="<<bad<<" loss="<<defect;
        assert(g.audit()==accepted-loss);
        cout<<endl;
        if(m<last)g.compact();
    }
}
}
