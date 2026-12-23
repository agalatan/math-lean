// codex-2f29. Independent rank-16 free retraction check for Midpoint.cpp.
// Input is the complete stdout of Midpoint 18 --nine or 19 --seventeen.
#include "HWW.hpp"

namespace {
V eval(const string& w) {
    V state={};
    for (char c:w) {
        assert(c=='a'||c=='b'||c=='A'||c=='B');
        for (int j=0;j<(isupper(c)?4:1);++j) append(state,tolower(c)=='a'?1:2);
    }
    return state;
}
string scale(const string& w,int swap,int i,int j) {
    string v;
    for (char c:w){
        int color=tolower(c)=='b',e=color?j:i;
        if (isupper(c)) e=5-e;
        v+=string(e,(color^swap)?'b':'a');
    }
    return v;
}
string mid(const string& p) {
    string s=p+string(p.rbegin(),p.rend());
    return s+s+p;
}
string expand(const string& code,int length) {
    string w;
    assert(!code.empty() && code.size()%2==0);
    for(int i=0;i<length;++i){
        int j=(2*i)%int(code.size());
        assert((code[j]=='a'||code[j]=='b')&&'1'<=code[j+1]&&code[j+1]<='4');
        w+=string(code[j+1]-'0',code[j]);
    }
    return w;
}
string spelling(const string& code){
    string w;
    for(char c:code){
        if(c=='x')w+="aba";
        else if(c=='X')w+="ABA";
        else if(c=='y')w+="BBaaBB";
        else {assert(c=='Y');w+="bbAAbb";}
    }
    return w;
}
string inverse(string w){
    reverse(w.begin(),w.end());
    for(char& c:w)c=islower(c)?toupper(c):tolower(c);
    return w;
}
int syllables(const string& w){
    vector<pair<int,int>> form;
    for(char c:w){
        int color=tolower(c),power=islower(c)?1:4;
        if(!form.empty()&&form.back().first==color){
            power=(power+form.back().second)%5;
            form.pop_back();
        }
        if(power)form.push_back({color,power});
    }
    return int(form.size());
}
void ceiling(){
    string A=mid("ababbAAbb"),C=mid("bbAAbbABA");
    string P=spelling("XXyxyxYY"),T=spelling("yyxYxYXX");
    assert(eval(A)==eval(C)&&eval(P)==eval(A)&&eval(T)==eval(A));
    assert(syllables(P)==22&&syllables(T)==22);
    assert(syllables(A+inverse(P))==43);
    assert(syllables(P+inverse(T))==44);
    assert(syllables(T+inverse(C))==43);
}
map<V,int> labels;
vector<int> image(const string& w){
    V state={};
    vector<int> out;
    auto visit=[&](int sign){
        auto it=labels.find(state);
        if(it==labels.end())return;
        int x=sign*it->second;
        if(!out.empty()&&out.back()==-x)out.pop_back();
        else out.push_back(x);
    };
    for(char c:w){
        if(c=='a')visit(1);
        append(state,c=='a'?1:2);
        if(c=='a')visit(-1);
    }
    assert(state==V{});
    return out;
}
} // namespace
int main(){
    readTable();
    const string M=mid("ababbAAbb");
    ceiling();
    const string H=spelling("xYYxxYYxxYxyyxxyyxxy");
    string line;
    int remain=0;
    bool complete=false;
    vector<string> points;
    set<string> hits;
    while(getline(cin,line)){
        istringstream row(line);
        string first;
        row>>first;
        assert(!complete);
        if(first=="edge"){
            assert(remain==0);
            string spec,marker,count;
            int value;
            row>>spec>>marker>>value>>count>>remain;
            assert(row&&marker=="H"&&count=="hits"&&remain>=0);
            auto pos=spec.find(':');
            if(spec=="base")points.push_back(M);
            else if(pos==string::npos)points.push_back(M+expand(spec,int(spec.size())/2));
            else points.push_back(expand(spec.substr(0,pos),stoi(spec.substr(pos+1))));
        }else if(first=="H"){
            assert(line=="H 1 unbalanced fifths 0"&&remain==0);
            complete=true;
        }else{
            int n=stoi(first);
            string w;
            int value;
            row>>w>>value;
            assert(row&&remain>0&&int(w.size())==2*n);
            hits.insert(w);
            --remain;
        }
    }
    assert(complete);
    assert((points.size()==9&&hits.size()==14)||(points.size()==17&&(hits.size()==44||hits.size()==64)));
    set<V> base,flipped;
    for(const string& w:points){
        base.insert(eval(scale(w,0,1,1)));
        flipped.insert(eval(scale(w,0,4,4)));
    }
    assert(base==flipped&&base.size()==points.size()&&!base.count(V{}));
    int gen=0;
    for(int swap:{0,1})for(int i=1;i<=2;++i)for(int j=1;j<=4;++j){
        ++gen;
        for(const string& w:points){
            V v=eval(scale(w,swap,i,j));
            assert(labels.emplace(v,swap?-gen:gen).second);
        }
    }
    // The four points of FixedFolds section 6 over the same marked image.
    for (string w:{"xY","YX","yyXX","XXYY"}){
        auto v=image(scale(mid(spelling(w))+inverse(M),0,1,1));
        assert(v==((w=="xY"||w=="XXYY") ? vector<int>{} : vector<int>{-1}));
    }
    if(hits.size()==64){
        // This particular reading fails at the very next layer.
        const string q=expand("b1a1b1a1b1a1b4a2b3a4b4a4b3a2b3a1b1a1b2a3b2",21);
        assert(syllables(q)==21);
        assert(image(q+q+q+q+q)==vector<int>{1});
        const string shortRoot="bbbb"+q+"b";
        assert(syllables(shortRoot)==20);
        assert(image(shortRoot+shortRoot+shortRoot+shortRoot+shortRoot).empty());
    }
    assert(image(scale(H,0,1,1))==vector<int>{1});
    for(const string& w:hits){
        string v=expand(w,5*int(w.size())/2);
        assert(image(v).empty());
    }
    cout<<"labels "<<labels.size()<<" generators "<<gen
        <<" roots up to inversion "<<hits.size()<<endl;
}
