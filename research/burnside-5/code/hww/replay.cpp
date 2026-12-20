// codex-8e3d, #173. Read the actual product stream. No reduction or pivot search.
#include "series.hpp"
#include <fstream>
#include <sstream>

Z number(const string& s) {
    bool sign=s.at(0)=='-';
    Z n=0;
    for (size_t j=sign; j<s.size(); ++j) {
        need('0'<=s[j] && s[j]<='9');
        n=add(mul(n,10),s[j]-'0');
    }
    return sign ? neg(n) : n;
}
const Basis& prior(const string& s) {
    Z i=number(s);
    need(i>=0 && i<Z(pivots.size()));
    return pivots.at(size_t(i));
}
const Basis& factor(const string& name) {
    if (name.at(0)=='P') return prior(name.substr(1));
    need(name.size()<=D);
    int i=index_of(name);
    need(name==lyndon.at(i));
    return fifths.at(slot.at(i));
}
Unit read_product(istringstream& s) {
    Unit r,high;
    bool linear=false;
    string token;
    while (s>>token) {
        auto sep=token.find(':');
        need(sep!=string::npos);
        Z n=number(token.substr(sep+1));
        need(n!=0);
        const string name=token.substr(0,sep);
        const auto& b=factor(name);
        need(!b.sparse.empty());
        if (degree(b.sparse.front().first)>D/2) {
            // Products within this suffix have no cross terms through D.
            linear=true;
            for (auto [i,c]:b.sparse) high.a[i]=add(high.a[i],mul(n,c));
        } else {
            need(!linear);
            r=product(r,power(b.value,n));
        }
    }
    return linear ? product(r,high) : r;
}

int main(int argc,char** argv) {
    need(argc==2);
    ifstream table(argv[1]);
    hall();
    vector<Unit> g(35);
    g[1]=letter(2); g[2]=letter(3);
    const string abc="auAU";
    const array<Unit,4> gen{g[1],g[2],inverse(g[1]),inverse(g[2])};
    string line,label,seed;
    while (getline(cin,line)) {
        istringstream s(line);
        need(bool(s>>label));
        if (label.front()!='P') break;
        need(label=="P"+to_string(pivots.size()) && bool(s>>seed));
        Unit start;
        if (seed[0]=='F') {
            for (char c:seed.substr(1)) start=product(start,gen.at(abc.find(c)));
            start=power(start,5);
        } else {
            need(seed[0]=='B' && (seed.back()=='a' || seed.back()=='u'));
            start=bracket(prior(seed.substr(1,seed.size()-2)).value,gen.at(abc.find(seed.back())));
        }
        pivots.emplace_back(product(inverse(read_product(s)),start));
    }
    int rows=0, prefixes=0;
    auto match=[&](const Unit& expected,const string& name) {
        istringstream s(line);
        need(bool(s>>label) && label==name);
        if (read_product(s).a!=expected.a) throw runtime_error("mismatch at "+name);
        line.clear();
        getline(cin,line);
    };
    // Some printed tails use generators defined by later rows.
    vector<array<int,3>> definitions;
    vector<vector<int>> targets;
    for (int j=2;j<=34;++j) for (int i=1;i<j;++i) {
        int a,b,n;
        need(bool(table>>a>>b>>n) && a==j && b==i && n>=0);
        vector<int> t{j,i};
        for (int k=0;k<n;++k) {
            int v;
            need(bool(table>>v) && v>j && v<=34);
            t.push_back(v);
        }
        if (n==1) definitions.push_back({t[2],j,i});
        else targets.push_back(std::move(t));
    }
    sort(definitions.begin(),definitions.end());
    int next=3;
    for (auto [v,j,i]:definitions) {
        need(next++==v);
        g[v]=bracket(g[j],g[i]);
    }
    need(next==35);
    for (const auto& t:targets) {
        int j=t[0],i=t[1];
        Unit rhs;
        for (size_t k=2;k<t.size();++k) rhs=product(rhs,g[t[k]]);
        match(product(bracket(g[j],g[i]),inverse(rhs)),"T"+to_string(j)+","+to_string(i));
        ++rows;
    }
    string w;
    while (table>>w) {
        need(w.size()==D);
        Unit x=gen.at(abc.find(w.at(0)));
        for (char c:w.substr(1)) x=bracket(x,gen.at(abc.find(c)));
        match(x,"L"+w);
        ++prefixes;
    }
    need(cin.eof() && line.empty() && rows==529 && prefixes>0 && table.eof());
    cout<<"verified D="<<D<<" products="<<rows<<" prefixes="<<prefixes
        <<" pivots="<<pivots.size()<<endl;
}
