// codex-2f29. Include the declarations of AffineTurns.cpp via Replay.sh.
// Run with assertions. Full regeneration of Turns23.check is optional.
Str change(Str w,int k){
    int i=1+(k%8)/4,j=1+k%4;
    for(int& c:w)c=2*(((c/2+1)*(c%2?j:i))%5-1)+((c%2)^(k/8));
    return w;
}
Str conjugate(Str w,const Str& t){return normal(cat(cat(inv(t),w),t));}
Str bpow(int j){return j?Str{2*j-1}:Str{};}

int main(int argc,char**argv){
    assert(argc==2||argc==3);
    string mode=argc==3?argv[2]:"quick";
    assert(mode=="quick"||mode=="--points"||mode=="--exhaust");
    ifstream input(argv[1]);
    assert(input.is_open());
    vector<pair<Str,int>> support;
    vector<pair<Str,set<Str>>> queries;
    set<Str> roots;
    readTable();collector.init();
    auto add=[&](Str w){roots.insert(min(inv(w),w));};
    int count,rows=0;
    string code;
    while(input>>code>>count){
        int sign=code[0]=='-'?-1:1;
        if(sign<0)code.erase(code.begin());
        Str p=spell(code);
        support.emplace_back(p,sign);
        if(full({},reflect(p))!=full({},p))support.emplace_back(reflect(p),sign);
        set<Str> hits;
        assert(count>0);
        rows+=count;
        while(count--){
            string s;
            assert(input>>s);
            auto w=parse(s);
            assert(w.size()<=23 && normal(w)==w && w<inv(w));
            assert(hits.insert(w).second);
            add(w);add(reflect(w));
        }
        queries.emplace_back(p,hits);
    }
    assert(input.eof()&&support.size()==57&&queries.size()==29&&rows==1728);
    cout<<"queries "<<queries.size()<<" archived turns "<<rows<<endl;
    if(mode!="quick"){
        setup();powers.setup();
        static Right a({0}),b({1}); moves[0]=&a; moves[1]=&b;
    }
    if(mode=="--exhaust"){
        Table tbl(23,12);
        atomic<size_t> cursor{0};
        mutex logs;
        int n=max(1,min(4,getenv("WORKERS")?atoi(getenv("WORKERS")):1));
        vector<thread> threads;
        for(int i=0;i<n;i++)threads.emplace_back([&]{
            while(true){
                size_t id=cursor.fetch_add(1);
                if(id>=queries.size())break;
                const auto& [p,hits]=queries[id];
                Scan st(tbl,p);st.run();
                for(auto& w:st.shorts)assert(w.size()>=22);
                assert(st.hits==hits);
                lock_guard<mutex> lock(logs);
                cout<<"verified archive entry "<<1+id<<endl;
            }
        });
        for(auto& t:threads)t.join();
    }
    vector<Str> t{{}};
    for(int i=0;i<2;++i){
        size_t k=t.size();
        for(size_t j=0;j<k;j++)if(t[j].size()==size_t(i))
         for(int c=0;c<8;c++)if(!i||c%2!=t[j].back()%2)t.push_back(cat(t[j],{c}));
    }
    assert(t.size()==41);
    set<Str> ws;
    for(int k=0;k<16;k++)for(auto [p,s]:support){
        auto path=change(p,k);
        for(int i=0;i<41;i++){
            auto z=full({},cat(inv(t[i]),path));
            int v=s*(k<8?1:-1)*(k+1+i*16);
            assert(z!=V{} && labels.emplace(z,v).second);
        }
    }
    for(int k=0;k<16;k++)for(auto& w:roots)for(auto& x:t){
        auto u=conjugate(change(w,k),x);
        if(u.size()<=20)ws.insert(min(u,inv(u)));
    }
    assert(labels.size()==37392 && ws.size()==27584);
    int bad=0;
    for(auto& w:ws)if(!image(w,5).empty())++bad;
    assert(bad==192);
    cout<<"candidate roots "<<ws.size()<<" uncorrected failures "<<bad<<endl;
    const vector<tuple<string,int,int,Str>> fixes={
      {"a1b2a3b2a1b1a1b2a3b4a3b2a1b1a1b3a2b3a4",46,1,{0,1}},
      {"a2b1a1b2a3b2a4b4a4b2a3b2a4b4a4b3a2b1a2b3",50,-1,{0,1}},
      {"a3b4a3b2a1b1a1b3a2b3a1b1a1b3a2b3a4b4a3b2",50,1,{0,5}},
      {"a1b4a3b2a4b4a4b3a2b3a4b4a4b3a2b3a1b1a2b1",50,1,{3,2}},
      {"b2a4b4a4b2a3b2a4b4a3b4a4b2a3b2a1b1a1b3",46,1,{3,4}},
      {"a4b4a3b4a4b2a3b2a1b1a1b2a3b2a1b1a1b3a2b1",50,-1,{3,4}}
    };
    auto check=[&](int n,int expected){
        int tested=0;
        assert(labels.size()==size_t(expected));
        for(int k=0;k<16;k++)for(int i=0;i<41;i++){
            int y=k+1+i*16;
            if(n && !t[i].empty() && t[i].back()%2==0 && t[i].size()>1)y=0;
            if(n && k>=8)y=0;
            if(n==1 && y) {
                Str p=t[i];
                if(!p.empty()&&p.back()%2)p.pop_back();
                y=k+1+int(find(t.begin(),t.end(),p)-t.begin())*16;
            }
            assert(image(conjugate(change(H,k),t[i]),1)==(y?Str{y}:Str{}));
            tested++;
        }
        for(const auto& w:ws){
            Str v=image(w,5);
            if(!v.empty()){cerr<<"bad "<<show(w)<<" ";for(int x:v)cerr<<x<<" ";cerr<<endl;}
            assert(v.empty());
        }
        cout<<"checked "<<tested<<" generators on "<<labels.size()
            <<" points, all "<<ws.size()<<" candidate fifths read trivially"<<endl;
    };
    for(const auto& [s,cut,sign,t0]:fixes){
        Str p=spell(s+":"+to_string(cut));
        for(int k=0;k<16;k++)for(int flip:{0,1}){
            auto transform=[&](Str x){return change(flip?reflect(x):x,k);};
            auto ti=find(t.begin(),t.end(),transform(t0));
            assert(ti!=t.end());
            auto z=full({},transform(p));
            int v=sign*(k<8?1:-1)*(k+1+int(ti-t.begin())*16);
            assert(z!=V{} && labels.emplace(z,v).second);
            Str root=transform(parse(s));
            assert(ws.count(min(root,inv(root))));
        }
    }
    check(0,37584);
    const auto obstacle=parse("a2b1a2b3a1b1a1b2a3b2a1b1a1b2a3b2a4b4a3b4a2");
    const auto shorter=parse("b1a2b3a1b1a1b2a3b2a1b1a1b2a3b2a4b4a3b4a4");
    assert(obstacle.size()==21 && shorter.size()==20 && conjugate(shorter,{4})==obstacle);
    assert(full({},obstacle)[1]==3 && full({},obstacle)[2]==2);
    auto testBoundary=[&](int limit){
        int n=0;
        for(int k=0;k<limit;k++)for(int s:{0,1}){
            auto transform=[&](const Str& u){return change(s?reflect(u):u,k);};
            Str p=transform(bpow(3));
            int idx=1+k+16*int(find(t.begin(),t.end(),p)-t.begin());
            auto reading=image(transform(obstacle),5);
            if(reading!=Str{-idx}){
                cerr<<"boundary "<<k<<" "<<s<<" expected "<<-idx<<" got ";
                for(int v:reading)cerr<<v<<" ";
                cerr<<endl;
            }else ++n;
        }
        assert(n==limit*2);
        cout<<"checked boundary "<<n<<"/"<<limit*2<<endl;
    };
    testBoundary(16);
    // Keep exactly directions 1, a^i, b^j, a^i b^j. Complete each
    // label orbit under left multiplication by b.
    map<V,int> horizontal;
    for(auto& [p,x]:labels){
        int i=(abs(x)-1)/16;
        if((abs(x)-1)%16>=8)continue;
        if(t[i].size()==2){
            int k=(abs(x)-1)%16;
            const auto& f3=fixes[2];
            Str p3=spell(get<0>(f3)+":"+to_string(get<1>(f3)));
            if(p==full({},change(p3,k))||p==full({},change(reflect(p3),k)))continue;
        }
        Str u=t[i];
        if(u.size()==2 && !(u.back()%2))continue;
        if(!u.empty() && u.back()%2)u.pop_back();
        int y=(abs(x)-1)%16+1+int(find(t.begin(),t.end(),u)-t.begin())*16;
        if(x<0)y=-y;
        for(int j=0;j<5;j++){
            V z=full({},bpow(j));
            for(int g1=1;g1<=34;g1++)
                for(int l=0;l<p[g1];l++)append(z,g1);
            auto it=horizontal.emplace(z,y);
            assert(z!=V{} && it.first->second==y);
        }
    }
    labels.swap(horizontal);
    cout<<"horizontal size "<<labels.size()<<endl;
    check(1,11560);
    // horizontal now contains the 37,584 original labels.
    // Redo the construction before identifying letters in the b-orbit.
    // The operator on these letters is induced by left translation by b.
    map<V,int> cyclic;
    auto shiftBy=[&](int j,V p) {
        V z=full({},bpow(j));
        for(int g1=1;g1<=34;g1++)
            for(int l=0;l<p[g1];l++)append(z,g1);
        return z;
    };
    for(auto& [p,x]:horizontal) {
        int i=(abs(x)-1)/16,k=(abs(x)-1)%16;
        if(k>=8)continue;
        if(t[i].size()==2){
            const auto& f3=fixes[2];
            Str p3=spell(get<0>(f3)+":"+to_string(get<1>(f3)));
            if(p==full({},change(p3,k))||p==full({},change(reflect(p3),k)))continue;
        }
        Str u=t[i];
        if(u.size()==2 && !(u.back()%2))continue;
        for(int j=0;j<5;j++){
            auto v=normal(cat(u,inv(bpow(j))));
            auto it=find(t.begin(),t.end(),v);
            assert(it!=t.end());
            int y=k+1+int(it-t.begin())*16;
            if(x<0)y=-y;
            auto z=shiftBy(j,p);
            auto add=cyclic.emplace(z,y);
            assert(z!=V{} && add.first->second==y);
        }
    }
    assert(cyclic.size()==labels.size());
    labels.swap(cyclic);
    check(2,11560);
    testBoundary(8);
    // The old obstruction can be removed by one new orbit. Check the
    // enlarged reading on all generators, candidates and added powers.
    constexpr int cutHere = 52;
    const auto patch=spell(show(obstacle)+":"+to_string(cutHere));
    const int signHere=patch.back()%2?1:-1;
    assert(patch.back()%2!=obstacle[cutHere%obstacle.size()]%2);
    for(int k=0;k<8;k++)for(int s:{0,1}){
        auto transform=[&](const Str& u){return change(s?reflect(u):u,k);};
        V p=full({},transform(patch));
        for(int j=0;j<5;j++){
            auto v=normal(cat(transform(bpow(3)),inv(bpow(j))));
            auto it=find(t.begin(),t.end(),v);
            assert(it!=t.end());
            int y=signHere*(k+1+int(it-t.begin())*16);
            auto z=shiftBy(j,p);
            assert(z!=V{} && labels.emplace(z,y).second);
        }
    }
    for(int k=0;k<8;k++)for(int s:{0,1}){
        Str w=change(s?reflect(obstacle):obstacle,k);
        assert(image(w,5).empty());
    }
    check(2,11640);
    cout<<"added orbit at cut "<<cutHere<<" cancels all 16 extra fifths"<<endl;
    if(mode=="quick")return 0;
    Table tbl(20,10);
    for(int j=0;j<5;j++){
        Scan st(tbl,normal(cat(bpow(j),patch)));st.run();
        assert(st.hits.empty());
        cout<<"no short turn at cut "<<cutHere<<" shifted by b^"<<j<<endl;
    }
    for(const auto& [s,cut,sign,t0]:fixes){
        Str p=spell(s+":"+to_string(cut));
        for(int j=0;j<(t0.front()==0?5:1);j++){
            Scan st(tbl,normal(cat(bpow(j),p)));st.run();
            set<Str> required;
            if(!j)required.insert(parse(s));
            if(s==get<0>(fixes[1])&&j==3)required.insert(parse(get<0>(fixes[2])));
            if(s==get<0>(fixes[2])&&j==2)required.insert(parse(get<0>(fixes[1])));
            assert(st.hits==required);
            cout<<"verified "<<s<<":"<<cut<<" shifted by b^"<<j<<endl;
        }
    }
}
