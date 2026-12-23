// codex-2f29. Independent 16-mark dual basis check for Midpoint.cpp.
// Supply research/burnside-infinity/positive/Checks as an include directory.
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
int mainTest() {
    // M = mu(X Y^-1), K = mu(Y^-1 X^-1), H = W(X,Y).
    const string M=mid("ababbAAbb"),K=mid("bbAAbbABA");
    string H;
    for (char c:string("xYYxxYYxxYxyyxxyyxxy")) {
        if (c=='x') H+="aba";
        else H+=(c=='y'?"BBaaBB":"bbAAbb");
    }
    const V g=eval(M);
    assert(g==eval(K)&&eval(H)==V{});
    set<V> points;
    for (const string& u:vector<string>{"","aabbbaa","AAbbAA","bab","BAB"})
        points.insert(eval(M+u));
    assert(points.size()==5);
    set<V> fibers;
    int checked=0;
    for (int swap:{0,1}) for (int i=1;i<=4;++i) for (int j=1;j<=4;++j) {
        const V t=eval(scale(M,swap,i,j));
        assert(t==eval(scale(K,swap,i,j)));
        fibers.insert(t);
        const string v=scale(H,swap,i,j);
        V state={};
        int degree=0;
        for (char c:v){
            if (c=='a') degree+=int(points.count(state));
            append(state,c=='a'?1:2);
            if (c=='a') degree-=int(points.count(state));
        }
        assert(state==V{});
        assert(degree==int(!swap&&i==j&&(i==1||i==4)));
        ++checked;
    }
    assert(fibers.size()==16);
    cout<<"marked images "<<fibers.size()<<" readings "<<checked<<endl;
    return 0;
}
} // namespace
int main(){readTable();return mainTest();}
