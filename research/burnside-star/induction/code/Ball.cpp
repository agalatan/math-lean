// codex-2f29. Sparse elimination with a certificate for every dependent row.
#include "Common.hpp"

struct TracedSolver {
    std::map<int,std::pair<Row,Row>> piv;
    Row reduce(Row r, int index){
        Row trace{{index,1}};
        while(!r.empty()){
            auto [k,c]=*r.rbegin();
            auto it=piv.find(k);
            if(it==piv.end()){
                int a=1;while(mod(c*a)!=1)a++;
                for(auto& d:r)d.second=mod(d.second*a);
                for(auto& d:trace)d.second=mod(d.second*a);
                piv.emplace(k,std::make_pair(std::move(r),std::move(trace)));
                return {};
            }
            for(auto [j,y]:it->second.first) plus(r,j,-c*y);
            for(auto [j,y]:it->second.second) plus(trace,j,-c*y);
        }
        return trace;
    }
};
int main(int argc,char** argv){
    check(argc==2 || (argc==3 && Word(argv[2])=="control"));
    int n=std::stoi(argv[1]);
    check(n>=5 && n<=15);
    Words roots=ball(n);
    if(argc==3) {
        std::ifstream in("data/short.txt");
        Word q,t;
        int idx,len,newlen,added=0;
        while(in>>idx>>len>>newlen>>q>>t){
            check(int(q.size())==newlen && normal(q)==q && newlen<=26);
            if(newlen>n) roots.push_back(q);
            added++;
        }
        check(added==20 && n>=6);
    }
    auto core=[](const Word& u){
        Word w=u;
        while(w.size()>2 && ((w.front()|32)==(w.back()|32)))
            w=normal(w.substr(1)+w[0]);
        if(w.size()<=2 && ((w.front()|32)==(w.back()|32)))return 0;
        return int(w.size());
    };
    std::vector<std::pair<std::pair<int,int>,Word>> order;
    for(const auto& u:roots) order.push_back({{core(u),int(u.size())},u});
    std::stable_sort(order.begin(),order.end(),[](auto& x, auto& y){return x.first<y.first;});
    for(size_t i=0;i<roots.size();i++)roots[i]=std::move(order[i].second);
    order.clear();
    Fold f;
    if(n==15) f.nodes.reserve(1150000000);
    for(auto& u:v) f.loop(u);
    for(auto& u:roots) f.loop(power(u,5));
    std::cout<<"allocated="<<f.nodes.size()<<std::endl;
    auto g=f.finish();
    std::cout<<"points="<<g.first.size()-1<<std::endl;
    check(g.first.size()<700000000);
    f=Fold{};
    std::vector<Row> extra;
    TracedSolver s;
    for(int j=0;j<4;j++)check(s.reduce(count(walk(g.first,g.second,v[j])),-4+j).empty());
    for(int j=0;j<int(roots.size());j++){
        auto r=s.reduce(count(walk(g.first,g.second,power(roots[j],5))),j);
        if(!r.empty()){
            check(r.begin()->first>=0);
            extra.push_back(std::move(r));
        }
    }
    // A nontrivial generator cycle gives four parameters. Subtract the
    // vertex gauges away from the basepoint. Unused fixed ports contribute zero.
    uint64_t moving=0;
    for(size_t j=1;j<g.first.size();j++)
        for(int t=0;t<2;t++) moving+=g.first[j][t]!=Id(j);
    check(moving%5==0 && 4*(moving/5)+1==g.first.size()-1+s.piv.size());
    check(s.piv.size()+extra.size()==roots.size()+4);
    std::map<int,Vec> first;
    for(auto& [k,line]:s.piv){
        Vec z{};
        for(auto [j,c]:line.second)if(j<0) z[4+j]=c;
        for(auto [j,c]:line.first)if(j!=k && first.count(j)) add(z,first.at(j),-c);
        if(z!=Vec{})first.emplace(k,z);
    }
    std::cout<<"n="<<n<<" roots="<<roots.size()<<" points="<<g.first.size()-1<<" rank="<<s.piv.size()-4<<" circuits="<<extra.size()<<std::endl;
    s.piv.clear();
    // Independently read the marking and every imposed loop after back substitution.
    for(int i=0;i<5;i++){
        Vec want{};
        if(i<4) want[i]=1;
        else want={4,4,4,4,0,0};
        evaluate(walk(g.first,g.second,v[i]),first,want);
    }
    for(const auto& q:roots) evaluate(walk(g.first,g.second,power(q,5)),first,{});
    int bad=0,nonzero=0,unexplained=0;std::map<Word,int> counts;
    for(auto& dep:extra){
        std::vector<Test> eq(4);
        Row seq; Vec area{};
        for(auto [i,c]:dep){
            auto p=walk(g.first,g.second,power(roots[i],5));
            Vec w=evaluate(p,first,{});
            seq[int(eq.size())]=c;
            add(area,w,c);
            eq.push_back({std::move(p),{},w});
        }
        auto st=stats(seq,g.first,eq,first,area);
        if(st.repeated) counts["repeat"]++;
        else if(st.duplicate) counts["duplicate"]++;
        else {
            counts["s"+std::to_string(st.s)+"xy"+std::to_string(st.proj)]++;
            if(st.proj>1) {
                if(unexplained++<16){
                    std::cout<<"hard b="<<st.b<<" t="<<st.t<<" s="<<st.s<<" area=";
                    for(auto v:area)std::cout<<v;
                    for(auto [i,c]:dep)std::cout<<" "<<c<<"*"<<roots[i];
                    std::cout<<std::endl;
                }
            }
        }
        if(area!=Vec{}) nonzero++;
        if(area[0]!=area[2])bad++;
    }
    std::cout<<"n="<<n;
    for(auto& [name,c]:counts)std::cout<<" "<<name<<"="<<c;
    std::cout<<" hard="<<unexplained<<" nonzero="<<nonzero<<" bad="<<bad<<std::endl;
}
