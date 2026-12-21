// codex-8e3d, #406. See FifthCharacter.md. Assertions required.
constexpr int n = 13;
#include "../burnside-star/code/Magnus.hpp"

const string control = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
const string literal = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";

E readWord(const string &s) {
    E t;
    for (char c : s) {
        assert(c=='a' || c=='A' || c=='b' || c=='B');
        E x=(c=='a' || c=='A') ? A : B;
        t=t*((c=='a' || c=='b') ? x : inv(x));
    }
    return t;
}

Row row(const E &x) {
    assert(x.wt()>=5);
    Row r=logrow(x);
    assert(r.back()==0);
    r.pop_back();
    return r;
}

// The part at weight >=5 is linear in log coordinates, with the
// bracket correction included by closing under the specified marks.
void closeOver(Basis &b, vector<E> todo, const vector<E> &gens) {
    for (size_t i=0; i<todo.size(); ++i) {
        E r=todo[i];
        if (!b.independent(row(r),true)) continue;
        for (const E &x : gens)
            if (r.wt()+x.wt()<=n) todo.push_back(ad(inv(x),r));
    }
}

vector<E> brackets(const vector<E> &f, const vector<E> &g) {
    vector<E> out;
    for (const E &x : f) for (const E &y : g)
        if (x.wt()+y.wt()<=n) {
            E c=comm(x,y);
            if (c.wt()<=n) out.push_back(c);
        }
    return out;
}

Mat span(vector<E> seeds,const vector<E> &gens) {
    Basis b;
    closeOver(b,std::move(seeds),gens);
    Mat m;
    for (int j : b.piv) m.push_back(b.b[j]);
    return m;
}

struct OrbitTest {
    vector<E> W,D,F;
    E s,t,c;
    Mat d2,h3,h2;
    OrbitTest() {
        E u=B,v=ad(inv(A),B),w=ad(inv(A),v);
        for (int i=0;i<5;++i) {
            E y=ad(pw(v,i),inv(w));
            W.push_back(y*u*pw(v,2));
            if (i) D.push_back(y*w);
        }
        for (int i : {0,2,4,1,3}) s=s*W[i];
        for (const auto &g : D) t=t*g;
        F=D; F.push_back(W[0]);
        c=comm(D[0],W[0]);
        assert(c.wt()==4);
        for (const auto &g : D) assert(g.wt()==3);
        d2=span(brackets(D,D),D);
        h3=span(brackets(brackets(F,F),F),F);
        for (const auto &x : brackets(D,D)) h2.push_back(row(x));
        for (int i=0;i<4;i++) h2.push_back(row(comm(D[i],W[0])*pw(c,-(i+1))));
    }

    vector<int> test(Basis &b) const {
        int base=b.depth();
        bool stable=true;
        for (int i=0;i<nc;i++) if (len[coords[i]]==n && b.b[i].empty()) stable=false;
        int actual=b.independent(row(s));
        assert(actual==b.independent(row(readWord(literal))));
        b.add(d2);
        int dRank=3+b.independent(row(t));
        b.pop(base);
        b.add(h3);
        int third=b.depth();
        int detects=b.independent(row(s));
        b.add(h2);
        int hRank=4+b.independent(row(s));
        assert(hRank==4+b.independent(row(t)));
        int second=1+b.depth()-third;
        b.pop(third);

        if (hRank==4) {
            E f=D[0],g=D[1]*pw(f,-2),h=D[2]*pw(g,-3)*pw(f,-3);
            E alpha=comm(f,g),beta=comm(f,h),ch=comm(W[0],h);
            assert(!b.independent(row(comm(g,h))));
            if (detects) {
                // Both kernel directions independent, and the lift with no
                // extra central factor works on all five marked elements.
                assert(second==5 && b.independent(row(beta),true));
                assert(b.independent(row(s)));
                b.pop(third);
                assert(!b.independent(row(s*pw(ch*inv(alpha)*beta,-2))));
            } else assert(second==3);
        }
        b.pop(base);
        return {8+nc-base,stable,dRank,hRank,second,detects,actual};
    }
};

int main() {
    setup();
    nc=int(coords.size());
    OrbitTest orbit;
    Mat full[7];
    for (int i=0;i<6;i++) grid(i==5?B:A*pw(B,i),0,1,0,full[i]);
    grid(gen[0].e,1,2,0,full[6]);
    for (auto &set : full) for (auto &r : set) {
        assert(r.back()==0);
        r.pop_back();
    }
    auto j1=span({readWord(control)},{A,B});
    // log order, degree 13 killed, D rank, H rank, second rank,
    // S survives in class two, S survives in the whole truncation.
    const vector<vector<int>> table = {
        {365,0,4,5,6,1,1}, {289,0,4,5,5,1,1},
        {119,0,4,5,5,1,1}, {76,1,3,4,5,1,1},
        {54,1,4,4,5,1,1}, {39,1,3,4,3,0,0},
        {35,1,3,4,3,0,0}, {35,1,3,4,3,0,0},
        {34,1,3,4,3,0,0}, {34,1,3,4,3,0,0}
    };
    int cases=0;
    for (int mask=33;mask<64;++mask) {
        Basis b;
        b.add(full[6]);
        for (int i=0;i<6;i++) if (mask>>i&1) b.add(full[i]);
        for (int j=0;j<=1;j++) {
            if (j) b.add(j1);
            auto v=orbit.test(b);
            assert(v==table[2*(__builtin_popcount(mask)-2)+j]);
            ++cases;
        }
    }
    assert(cases==62);
    cout<<cases<<" direction and control cases checked"<<endl;
}
