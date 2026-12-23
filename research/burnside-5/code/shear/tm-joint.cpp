// codex-8e3d, #724. Tests for a pair admitting independent inversions.
// Build with c++ -std=c++17 -O3 tm-joint.cpp -o tm-joint
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
#define BURNSIDE_SCAN_ONLY
#include "../shift/twelve.cpp"
#include <set>
#include <array>

namespace {
string canonical(string s) {
    string best = s;
    const int inv[] = {0,1,3,2,4};
    for (int j=0;j<2;++j) {
        for (size_t i=0;i<s.size();++i) {
            string t = s;
            for (size_t k=0;k<s.size();++k)
                t[k]='0'+(s[k]-'0')*inv[s[k%2]-'0']%5;
            best = min(t,best);
            rotate(s.begin(),s.begin()+1,s.end());
        }
        reverse(s.begin(),s.end());
    }
    return best;
}
set<string> ten() {
    set<string> rows;
    for (int i=0;i<(1<<16);++i) {
        string w="11";
        for (int j=0;j<8;++j) w+='1'+((i>>(2*j))&3);
        rows.insert(canonical(w));
    }
    assert(rows.size()==3418 && rows.count("1111111111"));
    rows.erase("1111111111");
    return rows;
}
set<string> sixSigned() {
    set<string> rows;
    for (int signs=0;signs<32;++signs) {
        if (signs==21) continue; // + - + - + -
        for (int gaps=0;gaps<256;++gaps) {
            string w="11";
            int sum=1;
            for (int j=0;j<5;++j) {
                w+=((signs>>j)&1)?'4':'1';
                int gap=j<4 ? 1+((gaps>>(2*j))&3) : (5-sum%5)%5;
                sum+=gap;
                w+='0'+gap;
            }
            if (w.back()!='0') rows.insert(canonical(w));
        }
    }
    return rows;
}
void verify(set<string> rows) {
    cout<<rows.size()<<" patterns\n";
    Scan s;
    for (auto [cap,a,b]:vector<array<int,3>>{
            {500,1,1},{5000,1,1},{35000,1,1},{35000,2,1},{35000,1,2}}) {
        set<string> left;
        int maximum=0;
        for (const string &w: rows) {
            Relators r;
            for (int u:{a,5-a}) for (int v:{b,5-b}) r.add(decode(w,u,v));
            r.powers(cap>500);
            int n=s.run(r,cap);
            if (!n) left.insert(w);
            maximum=max(maximum,n);
        }
        cout<<"cap "<<cap<<" scales "<<a<<","<<b<<" remaining "<<left.size()
            <<" max closed index "<<maximum<<endl;
        rows=left;
        if (rows.empty()) return;
    }
    for (const auto &w:rows) cerr<<w<<'\n';
    assert(rows.empty());
}
} // namespace
int main() {
    verify(ten());
    verify(sixSigned());
}
