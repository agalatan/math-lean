// codex-2f29. Read with assertions enabled. Use Replay.sh.
Str change(Str w,int k){
    for(auto& c:w){
        int u=((c%2?k%4:k/4%4)+1)*(c/2+1)%5;
        c=2*(u-1)+(c%2^(k/16));
    }
    return w;
}
Str powr(Str p,int n){
    Str w;
    while(n<0){w=cat(w,inv(p));n++;}
    while(n>0){w=cat(w,p);n--;}
    return normal(w);
}
int main(int argc,char**argv){
    readTable();collector.init();
    auto c=parse("a1b3"),t=parse("b2"),d=normal(cat(t,cat(c,inv(t))));
    assert(normal(cat(c,d))==parse("a2b1"));
    vector<Str> stem;
    for(int i:{-2,2})
        stem.push_back(normal(cat(powr(c,i+1),cat(d,powr(c,-i)))));
    assert(stem[0]==parse("b2a4b2a1b1a1b3a1b3"));
    assert(stem[1]==parse("a1b3a1b3a2b3a4b2a4"));
    assert(H.size()==52 && A.size()==26 && full({},H)==V{});
    assert(Str(H.begin(),H.begin()+26)==A);
    auto e=normal(cat(inv(t),cat(c,t)));
    stem.push_back(normal(cat(powr(e,2),cat(powr(t,2),powr(c,2)))));
    assert(stem[2]==parse("b3a1b3a1b4a1b3a1b3"));
    auto h=parse("a2b1");
    for(int i=0;i<3;i++)for(auto j:{h,inv(h)})
        stem.push_back(normal(cat(j,stem[i])));
    vector<Str> block{
        parse("b2a4b2a4b4a4b3a4b4a3b2a4b4a4b3a2b3a4b4a4b3a2b3a1b1a2b1a1"),
        parse("a1b3a1b2a3b2a4b3a2b1a1b2a3b2a4b4a4b2a3b2a4b4a4b3a2b1a2b3"),
        parse("b2a4b2a4b1a4b2a1b1a2b3a1b1a1b2a3b2a1b1a1b2a3b2a4b4a3b4a4")
    };
    vector<Str> pts;
    vector<Str> loops;
    vector<Str> origin;
    vector<Str> ball(1);
    for(auto& s:stem)pts.push_back(normal(cat(inv(s),A)));

    for(int n:{25,24,23,22,21,20}){
        if(argc==2 && (string(argv[1])=="X" || string(argv[1])=="Y"))break;
        int l=(26-n)/2;
        if(l && n%2==0){
            vector<Str> add;
            for(auto& p:ball)if(int(p.size())==l-1)
                for(int u=0;u<8;u++)if(p.empty() || (p.back()%2 != u%2))
                    add.push_back(cat(p,Str{u}));
            ball.insert(ball.end(),add.begin(),add.end());
        }
        labels.clear();loops.clear();origin.clear();
        for(auto& p:ball)for(int k=0;k<32;++k){
            auto conj=[&](Str w){return normal(cat(inv(p),cat(change(w,k),p)));};
            origin.push_back(conj(H));
            int count=n<=23 && int(p.size())<=(24-n)/2?9:3;
            for(int i=0;i<count;i++){
                V z=full({},normal(cat(inv(p),change(pts[i],k))));
                assert(z!=V{});
                assert(labels.emplace(z,int(loops.size()+1)).second);
                loops.push_back(conj(cat(inv(stem[i]),cat(H,stem[i]))));
            }
        }
        const int expected[]={24096,5664,5664,1056,864,96};
        assert(labels.size()==loops.size() && int(loops.size())==expected[n-20]);
        for(int i=0;i<int(loops.size());i++){
            V p{};
            Str seen;
            for(int v:loops[i]){
                if(labels.count(p))seen.push_back(labels.at(p));
                p=full(p,{v});
            }
            assert(p==V{} && seen==Str{1+i});
        }
        for(const auto& w:origin){
            V p{};
            for(int v:w){
                assert(!labels.count(p));
                p=full(p,{v});
            }
            assert(p==V{});
        }
        if(n==25){
            for(int k=0;k<32;++k){
                V p{};
                for(int v:change(normal(cat(inv(h),cat(H,h))),k)){
                    assert(!labels.count(p));p=full(p,{v});
                }
                assert(p==V{});
                for(int i=0;i<3;i++){
                    Str root=change(block[i],k);
                    assert(root.size()==28 && normal(root)==root);
                    Str seen;
                    for(int v:repeat(root)){
                        if(labels.count(p))seen.push_back(labels.at(p));
                        p=full(p,{v});
                    }
                    assert(p==V{} && seen==Str{1+3*k+i});
                }
            }
            cout<<"96 independent fifths, length 28 roots. All original partners clear"<<endl;
        }
        cout<<"radius "<<n<<", "<<labels.size()
            <<" private points, "<<origin.size()<<" original paths clear"<<endl;
    }

    auto y=normal(cat(inv(h),cat(H,h)));
    array<Str,4> gen{H,inv(H),y,inv(y)};
    const int loss[4][4]={{0,104,1,1},{104,0,0,0},{0,1,3,110},{0,1,110,3}};
    assert(y.size()==55);
    for(int i=0;i<4;i++){
        int first=gen[i].front();
        assert(first==0 || first==3 || first==7);
        for(int j=0;j<4;j++){
            auto reduced=normal(cat(gen[i],gen[j]));
            assert(int(gen[i].size()+gen[j].size()-reduced.size())==loss[i][j]);
            if((i^1)!=j)assert(first==reduced.front());
        }
    }
    array<Str,2> bases{Str{},h};
    array<set<Str>,2> archives;
    for(int i=0;i<2;++i){
        auto r=bases[i];
        V aim=full({},normal(cat(inv(r),A)));
        assert(aim!=V{});
        for(int j=0;j<2;++j){
            auto loop=normal(cat(inv(bases[j]),cat(H,bases[j])));
            Str seen;
            V p{};
            for(int k=0;k<int(loop.size());++k){
                if(p==aim)seen.push_back(k);
                p=full(p,{loop[k]});
            }
            assert(p==V{});
            if(i==j)assert(seen==Str{26+i});
            else assert(seen.empty());
        }
        string file=i?"Y23.check":"../Mixed/Turns23.check";
        ifstream input(file);
        assert(input.is_open());
        string line;
        if(!i){
            int count;
            assert(input>>line>>count && line=="base" && count==1004);
        }
        for(int j=0;j<(i?177:1004);++j){
            assert(input>>line);
            Str w=parse(line);
            assert(w.size()<=23 && normal(w)==w && w<inv(w));
            assert(archives[i].insert(w).second);
        }
        if(i)assert(!(input>>line) && input.eof());
        assert(archives[i].size()==(i?177:1004));
        if(argc==2 && string(argv[1])==(i?"Y":"X")){
            for(const auto& w:archives[i]){
                auto path=repeat(w);
                V p{};
                for(int j=0;j<int(path.size());++j){
                    if(p==aim){
                        Str u(path.begin(),path.begin()+j),v=inv(Str(path.begin()+j,path.end()));
                        cout<<show(normal(cat(r,u)))<<" "<<show(normal(cat(r,v)))<<endl;
                    }
                    p=full(p,{path[j]});
                }
                assert(p==V{});
            }
            return 0;
        }
    }
    if(argc==1)return 0;
    assert(argc==2);
    string mode=argv[1];
    assert(mode=="23"||mode=="25");
    setup();powers.setup();
    static Right a({0}),b({1});moves[0]=&a;moves[1]=&b;
    Table tbl(stoi(mode),13);
    if(mode=="23"){
        for(int i=0;i<2;i++){
            Scan q(tbl,normal(cat(inv(bases[i]),A)));
            q.run();
            assert(q.hits==archives[i]);
            cout<<mode<<" original "<<i<<" "<<q.hits.size()<<" roots"<<endl;
        }
        for(int i=3;i<9;i++){
            Scan q(tbl,pts[i]);q.run();
            assert(q.shorts.empty() && q.hits.empty());
            cout<<mode<<" clear "<<show(stem[i])<<endl;
        }
    }else{
        pts.resize(3);
        for(auto& p:pts){
            Scan q(tbl,p);q.run();
            assert(q.shorts.empty() && q.hits.empty());
            cout<<mode<<" clear "<<show(p)<<endl;
        }
    }
}
