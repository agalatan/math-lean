    vector<Str> t{{}};
    for(int c=0;c<8;c++)t.push_back({c});
    set<Str> ws;
    for(int k=0;k<16;k++)for(auto [p,s]:support){
        auto path=change(p,k);
        for(int i=0;i<9;i++){
            auto z=full({},cat(inv(t[i]),path));
            int v=s*(k<8?1:-1)*(k+1+i*16);
            assert(z!=V{} && labels.emplace(z,v).second);
        }
    }
    for(int k=0;k<16;k++)for(auto& w:roots)for(auto& x:t){
        auto u=conjugate(change(w,k),x);
        if(u.size()<=21)ws.insert(min(u,inv(u)));
    }
    assert(labels.size()==8208 && ws.size()==25888);
    set<Str> bad;
    for(auto& w:ws)if(!image(w,5).empty())bad.insert(w);
    assert(bad.size()==128);
    cout<<"candidate roots "<<ws.size()<<" uncorrected failures "<<bad.size()<<endl;
    // A coordinate with no residual letter on any candidate is a character
    // killing Q21 even before applying any corrections.
    set<int> failed;
    for(const auto& w:bad)for(int x:image(w,5))failed.insert(abs(x));
    for(int k=0;k<16;k++){
        set<Str> good;
        for(int i=0;i<9;i++){
            int y=k+1+i*16;
            assert(image(conjugate(change(H,k),t[i]),1)==Str{y});
            if(!failed.count(y))good.insert(t[i]);
        }
        set<Str> expected;
        for(auto v:vector<Str>{{},{2},{4},{1},{7}})expected.insert(change(v,k));
        assert(good==expected);
    }
    cout<<"each marking has the predicted five uncorrected coordinates"<<endl;
    const vector<tuple<string,int,int,Str>> fixes={
        {"a2b1a2b3a1b1a1b2a3b2a1b1a1b2a3b2a4b4a3b4a2",52,1,{5}},
        {"a2b3a1b1a1b2a3b2a4b4a3b4a4b2a3b2a4b4a4b2a3",54,1,{5}},
        {"b1a4b4a4b4a4b2a2b3a1b1a1b3a2b3a4b4a4b2a3b1",48,1,{5}},
        {"b2a1b1a1b3a2b3a1b1a1b3a2b3a4b4a4b2a3b2a4b2",52,1,{5}},
        {"b2a1b1a2b1a1b3a2b3a1b1a1b3a2b3a1b1a1b3a2b1",54,-1,{5}},
        {"b4a3b2a1b1a1b3a2b3a1b1a1b3a2b3a1b1a1b3a2b1",52,-1,{5}},
        {"b2a1b1a1b3a2b3a1b1a1b2a3b4a3b2a4b4a4b3a2b1",48,-1,{5}},
        {"b2a1b1a1b3a2b3a4b4a4b3a2b1a2b3a1b1a2b1a1b3",48,-1,{5}},
        {"b1a1b2a3b2a1b1a1b2a3b4a3b2a1b1a1b3a2b3a4b4",51,1,{0}},
        {"a1b3a2b3a2b3a3b1a1b2a3b2a1b1a1b3a2b3a4b4a3",48,1,{0}},
        {"a2b2a1b1a1b2a3b2a4b4a4b3a2b3a4b4a4b3a2b3a1",52,-1,{0}},
        {"a3b4a4b2a3b2a1b1a1b2a3b2a1b1a1b2a3b2a1b1a2",52,-1,{0}},
        {"a3b4a4b2a3b2a1b1a2b1a1b3a2b3a4b4a4b3a2b3a1",57,-1,{0}},
        {"a4b2a3b2a1b1a1b3a2b3a1b1a2b1a1b2a3b4a3b2a1",48,-1,{0}},
        {"a3b4a4b3a2b3a4b4a4b3a2b3a4b4a4b3a2b1a2b3a1",51,-1,{0}},
        {"b1a2b1a1b2a3b2a4b4a4b2a3b2a4b4a4b3a2b1a2b2",52,1,{0}},
    };
    for(const auto& [code,cut,sign,t0]:fixes){
        Str p=spell(code+":"+to_string(cut));
        for(int k=0;k<16;k++)for(int flip:{0,1}){
            auto transform=[&](Str x){return change(flip?reflect(x):x,k);};
            auto ti=find(t.begin(),t.end(),transform(t0));
            assert(ti!=t.end());
            auto z=full({},transform(p));
            int v=sign*(k<8?1:-1)*(k+1+int(ti-t.begin())*16);
            assert(z!=V{} && labels.emplace(z,v).second);
            Str root=transform(parse(code));
            bad.erase(min(root,inv(root))); ws.insert(min(root,inv(root)));
        }
    }
    assert(bad.empty());
    auto check=[&](){
        int tested=0;
        for(int k=0;k<16;k++)for(int i=0;i<9;i++){
            int y=k+1+i*16;
            assert(image(conjugate(change(H,k),t[i]),1)==Str{y});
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
    // Each correction has five queries, in the colour of the indicated shift.
    // The four nonidentity translates are used only for the cyclic test below.
    ifstream extra("Corrections.check");
    assert(extra.is_open());
    set<Str> shifted;
    int hits=0;
    auto readCorrections=[&](const Table* tbl){
        for(const auto& [s,cut,sign,t0]:fixes){
            string spec=s+":"+to_string(cut);
            for(int j=0;j<5;j++){
                string point,axis;
                assert(extra>>point>>axis>>count);
                Str step=j?Str{2*(j-1)+t0.front()%2}:Str{};
                assert(point==spec && axis==(j?show(step):"e") && count>=0);
                set<Str> found;
                hits+=count;
                while(count--){
                    string text;
                    assert(extra>>text);
                    Str w=parse(text);
                    assert(w.size()<=21 && normal(w)==w && w<inv(w));
                    assert(found.insert(w).second);
                    for(int k=0;k<16;k++)for(int flip:{0,1}){
                        if(j && change(t0,k).front()%2==0)continue;
                        auto q=change(flip?reflect(w):w,k);
                        (j?shifted:ws).insert(min(q,inv(q)));
                    }
                }
                if(tbl){
                    Scan st(*tbl,normal(cat(step,spell(spec))));
                    st.run();
                    assert(st.hits==found);
                    cout<<"verified "<<point<<" "<<axis<<endl;
                }
            }
        }
        string spare;
        assert(!(extra>>spare) && extra.eof() && hits==176);
    };
    if(mode=="quick")readCorrections(nullptr);
    else{
        Table tbl(21,12);
        readCorrections(&tbl);
    }
    assert(labels.size()==8720);
    check();
    deck(21,ws,{});

    // Complete exactly the horizontal labels under left multiplication by b.
    map<V,int> cyclic;
    for(const auto& [p,x]:labels){
        int i=(abs(x)-1)/16,k=(abs(x)-1)%16;
        if(i && !(t[i][0]%2))continue;
        for(int j=0;j<5;j++){
            auto v=normal(cat(t[i],inv(bpow(j))));
            auto it=find(t.begin(),t.end(),v);
            assert(it!=t.end());
            int y=k+1+int(it-t.begin())*16;
            if(x<0)y=-y;
            V z=full({},bpow(j));
            for(int g1=1;g1<=34;g1++)for(int l=0;l<p[g1];l++)append(z,g1);
            auto add=cyclic.emplace(z,y);
            assert(z!=V{} && add.first->second==y);
        }
    }
    labels.swap(cyclic);
    ws.insert(shifted.begin(),shifted.end());
    assert(labels.size()==5840 && ws.size()==27712);
    auto witness=parse("a1b1a1b1a1b3a3b2a4b4a4b2a3b2a1b1a1b3a2b2a4");
    assert(ws.count(witness) && image(witness,5)==Str{33});
    int failures=0;
    set<int> singletons;
    for(const Str& w:ws){
        Str v=image(w,5);
        if(v.empty())continue;
        if(v.size()==1)singletons.insert((abs(v.front())-1)%16);
        if(!failures){
            cout<<"cyclic example "<<show(w);
            for(int x:v)cout<<" "<<x;
            cout<<endl;
        }
        ++failures;
    }
    cout<<"markings forced to vanish by one-letter failures "<<singletons.size()<<endl;
    assert(failures==288 && singletons.size()==16);
    cout<<"cyclic test "<<labels.size()<<" points "<<ws.size()
        <<" candidates "<<failures<<" failures"<<endl;
}
