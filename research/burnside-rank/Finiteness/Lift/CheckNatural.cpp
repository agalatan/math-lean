// Verify the finite projections. The HWW presentation is a mathematical input.
#include "HWW.hpp"

string inverse_word(const string &word) {
    string result;
    for (auto i = word.rbegin(); i != word.rend(); ++i)
        result += char(*i ^ 32);
    return result;
}

string commutator(const string &x, const string &y) {
    string result;
    for (char c : inverse_word(x) + inverse_word(y) + x + y) {
        if (!result.empty() && result.back() == (c ^ 32))
            result.pop_back();
        else
            result += c;
    }
    return result;
}

V collect(const string &word) {
    V v{};
    for (char c : word) {
        int ix = (tolower(c) == 'a' ? 1 : 2);
        for (int i = 0; i < (isupper(c) ? 4 : 1); ++i)
            append(v, ix);
    }
    return v;
}

V basis(int i, int p = 1) {
    V v{};
    v[i] = p;
    return v;
}


int main() {
    readTable();
    string tag,w;
    int len,cyc;
    int rows=0;
    while(cin>>tag>>len>>cyc>>w){
       assert(int(w.size())==len);
       V v=collect(w), expected{};
       if(tag=="U") { expected[29]=1;expected[34]=2;}
       else if(tag=="V") expected[32]=3;
       else if(tag=="Z") expected[34]=1;
       else assert(tag=="D"||tag=="adjacent"||tag=="longtest");
       assert(v==expected);
       cout<<tag;
       for(int i=1;i<=34;i++)if(v[i])cout<<" g"<<i<<"^"<<int(v[i]);
       if(v==V{})cout<<" identity";
       cout<<" verified\n";
       rows++;
    }
    assert(rows==6);
}
