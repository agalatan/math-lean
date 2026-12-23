Str change(Str w,int k){
    int i=1+(k%8)/4,j=1+k%4;
    for(int& c:w)c=2*(((c/2+1)*(c%2?j:i))%5-1)+((c%2)^(k/8));
    return w;
}
int main(int argc,char**argv){
    assert(argc==2);
    ifstream input(argv[1]);
    assert(input.is_open());
    readTable();collector.init();
    set<Str> ws;
    int first,count;
    string code;
    while(input>>first>>code>>count){
        int sign=code[0]=='-'?-1:1;
        if(sign<0)code.erase(code.begin());
        Str p=spell(code);
        for(int k=0;k<16;k++)for(int s=0;s<2;s++){
            auto z=full({},change(s?reflect(p):p,k));
            int x=(1+k)*sign*(k<8?1:-1);
            auto it=labels.emplace(z,x);
            assert(z!=V{} && it.first->second==x);
        }
        while(count--){
            string s;
            assert(input>>s);
            auto w=parse(s);
            for(int k=0;k<16;k++)for(int s=0;s<2;s++){
                auto q=change(s?reflect(w):w,k);
                ws.insert(min(q,inv(q)));
            }
        }
    }
    assert(labels.size()==912);
    cout<<"roots "<<ws.size()<<endl;
    for(int k=0;k<16;k++)assert(image(change(H,k),1)==Str{1+k});
    deck(22,ws,{});
    // Track parity of the total letter count in the radius-22 reading.
    // Retain every traversed incidence as a key even at net count zero.
    // The (1,1) paths are the extra loops. They miss all old labels.
    using Chain=map<Ed,int>;
    auto chain=[&](const Str& w,int start,int finish){
        Chain odd;
        V p{};
        int sheet=start;
        for(int v:normal(w)){
            int col=v%2;
            if(start==1 && finish==1 && col==0)assert(!labels.count(p));
            if(sheet)++odd[{p,col}];
            if(col==0)sheet^=labels.count(p);
            p=full(p,{v});
            if(col==0)sheet^=labels.count(p);
            if(start==1 && finish==1 && col==0)assert(!labels.count(p));
            if(sheet)--odd[{p,col}];
        }
        assert(p==V{} && sheet==finish);
        return odd;
    };
    set<Ed> used;
    auto reserve=[&](const Chain& c){for(const auto& [e,x]:c)used.insert(e);};
    for(const Str& root:ws)reserve(chain(repeat(root),0,0));
    for(int k=0;k<16;k++)for(int i=0;i<2;i++)reserve(chain(change(H,k),i,1-i));
    vector<Str> stems;
    for(int u=0;u<8;u++){
        stems.push_back({u});
        for(int v=0;v<8;v++)if(u%2!=v%2)stems.push_back({u,v});
    }
    vector<Chain> extra;
    map<Ed,int> countEdge;
    for(int k=0;k<16;k++)for(const auto& t:stems){
        auto y=normal(cat(cat(inv(t),change(H,k)),t));
        assert(image(y,1).empty());
        auto c=chain(y,1,1);
        for(auto& [e,x]:c)++countEdge[e];
        extra.push_back(c);
    }
    assert(stems.size()==40 && extra.size()==640);
    map<int,int> histogram;
    for(auto& c:extra){
        int clean=0;
        for(auto& [e,x]:c)if(!used.count(e)&&countEdge[e]==1&&abs(x)==1)++clean;
        assert(clean>=74);
        histogram[clean]++;
    }
    assert(histogram.begin()->first==74);
    for(auto& [n,m]:histogram)cout<<"private "<<n<<" on "<<m<<" loops"<<endl;
}
