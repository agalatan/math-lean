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

// SwappedDirections.md. The high part of L and the subgroups generated
// by conjugation differences, before adjoining any direction rows.
struct Swapped {
    E x,delta,test;
    Mat high,all,linear,fibre;
    vector<E> z;
    vector<Mat> column;

    Swapped() {
        E u=B,v=ad(inv(A),B),w=ad(inv(A),v);
        E p=w*ad(inv(v),inv(w)),t=comm(p,w);
        assert(w.wt()==1 && p.wt()==3 && t.wt()==4);
        high=span({pw(w,5),comm(t,w),comm(t,p)},{p,w});

        E r=v*ad(inv(u),inv(v)),q=ad(inv(v),r);
        test=comm(ad(inv(A),comm(r,q)),q);

        x=readWord(literal);
        assert(x.wt()==6);
        delta=comm(x,A);
        auto edges=brackets({x},{A,B});
        all=span(edges,{A,B});
        linear=span(brackets(edges,{A,B}),{A,B});
        linear.push_back(row(comm(x,B)));

        vector<E> M={pw(A,5)};
        for(int i=0;i<5;i++) {
            z.push_back(ad(inv(pw(A,i)),x));
            M.push_back(ad(inv(pw(A,i)),B));
        }
        linear.push_back(row(z[3]));
        for(const auto &y : z) column.push_back(span(brackets({y},M),M));
        vector<E> kernel;
        for(const auto &g : gen)
            if(int(g.s.size())+x.wt()<=n) kernel.push_back(g.e);
        fibre=span(brackets({z[3]},kernel),kernel);
    }

    void check(Basis &b,int mask,bool controlAdded) const {
        int base=b.depth();
        bool vertical=mask&32;
        assert(b.independent(row(test))==(!controlAdded || !vertical));
        b.add(high);
        int level=b.depth();
        b.add(all);
        assert(b.independent(row(x))==(controlAdded || vertical));
        b.pop(level);
        if(!controlAdded && !vertical) {
            b.add(linear);
            assert(b.independent(row(delta)));
            b.pop(level);
            for(int i=0;i<5;i++) {
                b.add(column[i]);
                assert(b.independent(row(z[i]))==(mask!=30 || i!=3));
                b.pop(level);
            }
            if(mask==30) {
                b.add(fibre);
                assert(b.independent(row(z[3])));
            }
        }
        b.pop(base);
    }
};


// Transverse.md, #441. The full adjacent pair P=<v,w> and exact
// conjugacy in the remaining four-direction model.
struct FullPairTest {
    Mat high;
    vector<E> low,deep;

    explicit FullPairTest(const Swapped &sw) {
        E v=ad(inv(A),B),w=ad(inv(A),v);
        Group p;
        p.add(v);
        p.add(w);
        p.close();
        for(const auto &g:p.b) if(g.wt()>=5) high.push_back(row(g));
        assert(p.b.size()==121 && high.size()==117 && !p.bad);
        for(const auto &g:gen)
            if(int(g.s.size())+sw.x.wt()<=n)
                (g.s.size()<=3 ? low : deep).push_back(g.e);
        assert(low.size()==3 && deep.size()==38);
        assert(gen[0].s=="ab" && gen[1].s=="aab" && gen[2].s=="abb");
    }

    void prefixes(Basis &b,const E &z) const {
        int base=b.depth(), hits=0;
        for(int i=0;i<125;i++) {
            E u=z;
            int k=i;
            for(const auto &g:low) {
                u=ad(pw(g,-(k%5)),u);
                k/=5;
            }
            // Weight at least 6+4+4 is invisible through degree 13.
            for(const auto &c:brackets({u},deep)) b.add(row(c));
            bool hit=!b.independent(row(u));
            assert(hit==((i%5+i/5%5)%5==1));
            if(hit) ++hits;
            b.pop(base);
        }
        assert(hits==25);
    }

    void check(Basis &b,const Swapped &sw,int mask,bool controlAdded) const {
        int base=b.depth();
        b.add(high);
        int level=b.depth();
        b.add(sw.all);
        bool exceptional=!controlAdded && !(mask&32);
        assert(b.independent(row(sw.x))==!exceptional);
        b.pop(level);
        if(exceptional) {
            for(int i=0;i<5;i++) {
                b.add(sw.column[i]);
                assert(b.independent(row(sw.z[i]))==(mask!=30 || i!=3));
                b.pop(level);
            }
            if(mask==30) prefixes(b,sw.z[3]);
        }
        b.pop(base);
    }
};

// codex-8e3d, #449. PrefixMoments.md. In the free lifts include S
// as an extra generator, since no exponent law on b is assumed.
struct PrefixMoments {
    Mat second, affine;

    PrefixMoments() {
        E u=B,v=ad(inv(A),B),w=ad(inv(A),v);
        E p=ad(inv(u),v),r=v*inv(p),lambda=inv(w)*u*inv(v);
        E s=ad(inv(u*A*A),readWord(literal));
        assert(s.wt()==6 && r.wt()==3 && lambda.wt()==1);
        vector<E> gens{lambda,v,r};
        auto first=brackets({s},gens);
        assert(first.size()==3);
        gens.push_back(s);
        second=span(brackets(first,gens),gens);
        cout<<"Second differences including commutation with S: "<<second.size()<<endl;
        affine.push_back(row(s));
        for(const auto &c:first) affine.push_back(row(c));
    }

    void check(Basis &b) const {
        int base=b.depth();
        b.add(second);
        for(const auto &r:affine) assert(b.independent(r,true));
        b.pop(base);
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
    Swapped swapped;
    FullPairTest pairTest(swapped);
    PrefixMoments moments;
    int cases=0,comparisons=0,prefixes=0;
    for (int mask=1;mask<64;++mask) {
        int count=__builtin_popcount(mask);
        bool original=mask>=33;
        if(!original && count!=3 && count!=4) continue;
        Basis b;
        b.add(full[6]);
        for (int i=0;i<6;i++) if (mask>>i&1) b.add(full[i]);
        if(count==4) {
            moments.check(b);
            ++prefixes;
        }
        for (int j=0;j<=1;j++) {
            if (j) b.add(j1);
            if (original) {
                auto v=orbit.test(b);
                assert(v==table[2*(count-2)+j]);
                ++cases;
            }
            if(count+j==4) {
                swapped.check(b,mask,j);
                pairTest.check(b,swapped,mask,j);
                ++comparisons;
            }
        }
    }
    assert(prefixes==15);
    cout<<prefixes<<" four-direction affine quotients checked at rank four"<<endl;
    assert(cases==62 && comparisons==35);
    cout<<cases<<" direction and control cases checked"<<endl;
    cout<<comparisons<<" swapped-pair tests including the exceptional fibre checked"<<endl;
    cout<<comparisons<<" full-pair tests and 125 low conjugator prefixes checked"<<endl;
}
