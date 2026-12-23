using Ed=pair<V,int>;
int rankEdges(const set<Ed>& s,bool split=false){
    map<Ed,int> id;
    vector<int> par;
    auto get=[&](Ed e){auto [it,f]=id.emplace(e,int(id.size()));if(f)par.push_back(it->second);return it->second;};
    auto root=[&](int i){while(i!=par[i])i=par[i];return i;};
    int cycles=0;
    for(auto& [p,col]:s){
        V centre=p;
        for(int l=1;l<5;l++)centre=min(centre,full(p,{2*(l-1)+col}));
        int colour=(split&&col==0)?3*lookup(labels,p):col;
        int a=root(get({p,2})),b=root(get({centre,colour}));
        if(a==b)++cycles;else par[a]=b;
    }
    return cycles;
}
void deck(int radius,const set<Str>& roots,const set<int>& evenLetters){
    map<Ed,set<int>> sheets;
    set<Ed> base;
    int peakPoint=0,peakCentre=0,excursions=0;
    for(const Str& root:roots){
        V p{};
        Str c;
        auto emit=[&](int n){
            if(!n)return;
            if(!c.empty()&&c.back()==-n)c.pop_back();else c.push_back(n);
        };
        bool moved=false;
        auto note=[&](int color){
            peakPoint=max(peakPoint,int(c.size()));
            assert(c.size()<=1);
            if(!c.empty()){
                sheets[{p,color}].insert(c.front());
                moved=true;
            }else if(radius==22)base.insert({p,color});
        };
        for(int v:repeat(root)){
            int color=v%2;
            note(color);
            if(color==0)emit(lookup(labels,p));
            peakCentre=max(peakCentre,int(c.size()));
            p=full(p,{v});
            if(color==0)emit(-lookup(labels,p));
            note(color);
        }
        assert(c.empty()&&p==V{});
        excursions+=moved;
    }
    set<Ed> forest;
    int total=0,multiple=0;
    for(const auto& [e,s]:sheets){
        total+=int(s.size());
        if(s.size()>1){
            ++multiple;
            forest.insert(e);
        }
        for(int x:s)if(evenLetters.count(abs(x)))forest.insert(e);
    }
    int rank=rankEdges(forest);
    assert(rank==0 && peakPoint==1 && peakCentre==1);
    cout<<"radius "<<radius<<" roots "<<roots.size()<<" excursions "<<excursions
        <<" peak point "<<peakPoint<<" peak centre "<<peakCentre
        <<" nonbase "<<total<<" distinct "<<sheets.size()
        <<" multiple "<<multiple<<" forest "<<forest.size()<<" rank "<<rank<<endl;
    if(radius==22){
        map<int,set<Ed>> overlap;
        for(auto& [e,s]:sheets)if(base.count(e))
            for(int x:s)overlap[x].insert(e);
        assert(overlap.size()==32);
        for(auto& [x,c]:overlap){
            int expected=x<0?(x<-8?264:298):(x>8?294:260);
            assert(int(c.size())==expected && rankEdges(c)==6);
            assert(rankEdges(c,true)==6);
        }
        cout<<"rank-six overlap on each of 32 signed sheets"<<endl;
        assert(roots.size()==6144&&excursions==6144&&total==29088);
        assert(sheets.size()==28416&&multiple==672&&forest.size()==672);
    }else if(radius==21){
        assert(roots.size()==26336 && excursions==26208 && evenLetters.empty());
        assert(total==147424 && multiple==0 && forest.empty());
    }else{
        assert(radius==20&&roots.size()==27584&&evenLetters.size()==256);
        assert(total==166112&&multiple==0&&forest.size()==13376);
    }
}
