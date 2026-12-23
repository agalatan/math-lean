#pragma once
// codex-2f29. Three disjoint supports for arbitrary point labels.
// Parsing and reading conventions from research/burnside-rank/Escape.cpp.
// HWW.hpp rejects NDEBUG. No precomputed multiplication or subgroup table is used.
#include "HWW.hpp"
#include <fstream>
#include <set>
#include <algorithm>
namespace {
using Word=vector<int>;
Word parse(const string& s){
    assert(!s.empty()&&s.size()%2==0&&s.size()<=46);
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
    string suffix=s.substr(i+1);
    assert(!suffix.empty()&&suffix.size()<=3&&suffix.front()!='0');
    assert(all_of(suffix.begin(),suffix.end(),[](char c){return '0'<=c&&c<='9';}));
    int k=stoi(suffix);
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
namespace {
vector<string> lines(const char* path,size_t expected){
    ifstream in(path);
    assert(in);
    vector<string> result;
    string s;
    while(getline(in,s)){
        assert(!s.empty()&&s.size()<=50&&result.size()<expected);
        result.push_back(s);
    }
    assert(in.eof()&&!in.bad()&&result.size()==expected);
    return result;
}
inline Word productOfFifths(const vector<string>& roots,size_t n){
    Word out;
    for(size_t i=0;i<n;++i)out=multiply(out,power(parse(roots.at(i)),5));
    return out;
}
}
