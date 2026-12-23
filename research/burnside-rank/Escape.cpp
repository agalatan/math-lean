// codex-2f29. Check a support obstruction using just the original HWW collector.
#include "HWW.hpp"
#include <fstream>
#include <set>
#include <algorithm>
namespace {
using Word=vector<int>;
Word parse(const string& s){
    assert(!s.empty()&&s.size()%2==0);
    Word w;
    for(size_t i=0;i<s.size();i+=2){
        assert((s[i]=='a'||s[i]=='b')&&'1'<=s[i+1]&&s[i+1]<='4');
        int x=(s[i]=='a'?1:-1)*(s[i+1]-'0');
        assert(w.empty()||x*w.back()<0);
        w.push_back(x);
    }
    return w;
}
Word multiply(Word w,const Word& y){
    for(int x:y){
        if(!w.empty()&&x*w.back()>0){
            x=(x+w.back())%5;
            w.pop_back();
        }
        if(x)w.push_back(x);
    }
    return w;
}
Word power(const Word& w,int e){
    Word out;
    while(e--)out=multiply(out,w);
    return out;
}
Word inverse(Word w){
    reverse(w.begin(),w.end());
    for(int& x:w)x=x>0?5-x:-5-x;
    return w;
}
Word midpoint(const Word& w){
    Word v(w.rbegin(),w.rend());
    return multiply(power(multiply(w,v),2),w);
}
const Word X={1,-1,1},Y={-3,2,-3};
const Word A=midpoint(multiply(X,inverse(Y)));
const Word H=multiply(A,inverse(midpoint(multiply(inverse(Y),inverse(X)))));
Word spell(const string& s){
    if(s=="base")return A;
    if(s[0]=='+')return multiply(A,parse(s.substr(1)));
    size_t i=s.find(':');
    assert(i!=string::npos);
    Word w=parse(s.substr(0,i)),p;
    int k=stoi(s.substr(i+1));
    assert(k>0&&k<int(w.size()*5));
    while(k-->0)p.push_back(w[p.size()%w.size()]);
    return p;
}
void moveBy(V& p,int x){
    for(int j=0;j<abs(x);++j)append(p,x>0?1:2);
}
map<V,int> labels;
void mark(const Word& p){
    for(int i=1;i<=4;i++)for(int j=1;j<=4;j++)for(int t:{1,-1}){
        V v={};
        for(int x:p)moveBy(v,t*(x*(x>0?i:j)%5));
        assert(v!=V{});
        labels.emplace(v,int(labels.size()+1));
    }
}
Word readLoop(const Word& w,set<V>& outside){
    Word out;
    V v={};
    auto emit=[&](int sign){
        auto it=labels.find(v);
        if(it==labels.end()){outside.insert(v);return;}
        int x=sign*it->second;
        if(!out.empty()&&out.back()==-x)out.pop_back();
        else out.push_back(x);
    };
    for(int x:w){
        if(x>0)emit(1);
        moveBy(v,x);
        if(x>0)emit(-1);
    }
    assert(v==V{});
    return out;
}
}
int main(int argc,char** argv){
    assert(argc==3);
    readTable();
    ifstream in(argv[1]),turns(argv[2]);
    assert(in&&turns);
    Word product;
    string s;
    for(int i=0;i<6;i++){
        assert(in>>s);
        Word w=parse(s);
        assert(w.size()<=23);
        product=multiply(product,power(w,5));
    }
    for(int i=0;i<101;i++){
        assert(in>>s);
        mark(spell(s));
    }
    assert(!(in>>s)&&labels.size()==3216);
    int radius,n;
    size_t actual=labels.size();
    int representatives=0;
    while(turns>>radius>>s>>n){
        ++representatives;
        mark(spell(s[0]=='-'?s.substr(1):s));
        for(int i=0;i<n;++i)assert(turns>>s);
    }
    assert(turns.eof()&&labels.size()==actual&&representatives==29);
    set<V> outside;
    Word lhs=readLoop(H,outside),rhs=readLoop(product,outside);
    V g={};
    for(int x:A)moveBy(g,x);
    assert(lhs==Word{labels.at(g)}&&lhs==rhs);
    assert(product.size()==479&&H.size()==52&&outside.size()==442);
    cout<<"support "<<labels.size()<<", common free length "<<lhs.size()
        <<", product length "<<product.size()<<", outside "<<outside.size()<<endl;
}
