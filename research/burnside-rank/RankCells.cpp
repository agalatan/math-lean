// codex-2f29. Degree-ten selection test for H. See RankCells.md.
constexpr int n=10;
#include "../burnside-star/code/Magnus.hpp"

// Reverse the spelling, preserving the signs. On the augmentation ideal
// this reverses every monomial after the sentinel bit.
E reverseUnit(const E& x) {
    E z;
    for (int i=2;i<N;i++) {
        int j=1;
        for (int k=0;k<len[i];k++) j=(j<<1)+((i>>k)&1);
        z.a[j]=x.a[i];
    }
    return z;
}

// Same downward closed grid as Magnus.hpp, with palindromic output.
void pal(const E& x,int start,int cost,Basis& z,vector<E>& roots) {
    E p=x*reverseUnit(x);
    if (z.independent(fifth(p),true)) roots.push_back(p);
    for (int i=start;i<int(gen.size());i++) {
        int step=int(gen[i].s.size())-1;
        if (cost+step>n-5) break;
        E y=x;
        for (int k=1;k<=4 && cost+k*step<=n-5;k++) {
            y=y*gen[i].e;
            pal(y,i+1,cost+k*step,z,roots);
        }
    }
}

int main() {
    setup();
    // Use all monomials in degrees 5 through 10, with no compression.
    coords.clear();
    for (int i=1<<5;i<N;i++) coords.push_back(i);
    nc=int(coords.size());
    assert(nc==2016 && gen[0].s=="ab" && gen[1].s.size()==3);
    E t;
    for (char c:string("ababbAABAAbbabaababbAABAAbbabaababbAAbbabaBBaabaaBBabaabaBBaabaaBBabaabaBBaaBB"))
        t=t*pw((c=='a'||c=='A')?A:B,(c=='a'||c=='b')?1:-1);
    assert(t.wt()>=5);
    Basis z;
    vector<E> roots;
    for (int i=0;i<6;i++) pal(i==5?B:A*pw(B,i),0,0,z,roots);
    assert(z.depth()==58);
    for (int i=0;i<int(roots.size());i++) for (const E& v:{A,B}) {
        E p=ad(v,roots[i]);
        if (z.independent(fifth(p),true)) roots.push_back(p);
    }
    assert(z.depth()==180);
    z.add(fifth(gen[0].e)); // all zero-vector fifths are multiples of this
    assert(z.depth()==181);

    // Reduce mod the free rows, then retain independent generators per cell.
    auto project=[&](Row r) {
        for (int j=0;j<nc;j++) if (r[j] && !z.b[j].empty()) {
            int k=5-r[j];
            for (int i=j;i<nc;i++) r[i]=(r[i]+k*z.b[j][i])%5;
        }
        return r;
    };
    Row target=project(logrow(t));
    Mat cells[30];
    Basis total;
    for (int i=0;i<6;i++) for (int j=0;j<5;j++) {
        E v=pw(B,3*i%5);
        E x=ad(pw(i==5?A:B,j),i==5?B:v*A*v);
        Mat samples;
        grid(x,1,1,0,samples); // skip the unique weight-two generator
        Basis span;
        for (const auto& r:samples) {
            Row u=project(r);
            if (span.independent(u,true)) cells[5*i+j].push_back(u);
        }
        assert(span.depth()==5);
        total.add(cells[5*i+j]);
    }
    assert(total.depth()==17 && !total.independent(target));
    cout<<"Free ranks 58, 180, 181. Cells 30 x rank 5, joint rank 17."<<endl;

    // Include repeated indices, so this also tests all smaller supports.
    Basis span;
    int seen=0,admitted=0;
    for (int i=0;i<30;i++) for (int j=i;j<30;j++) for (int k=j;k<30;k++) {
        ++seen;
        span.pop(0);
        for (int c:{i,j,k}) span.add(cells[c]);
        if (span.independent(target)) continue;
        ++admitted;
        bool special[5]={};
        for (int c:{i,j,k}) if (c/5==3) special[c%5]=true;
        assert(count(special,special+5,true)>=2);
    }
    assert(seen==4960 && admitted==37);
    cout<<"Triples with repetition "<<seen<<", admitting H "<<admitted
        <<", all with at least two distinct special cells."<<endl;
    // All supports j = ±(alpha*x + beta*y) on normalized vectors (x,y).
    // For nonzero forms these contain 11 cells, with just one over the kernel.
    for (int alpha=0;alpha<5;alpha++) for (int beta=0;beta<5;beta++) {
        span.pop(0);
        for (int i=0;i<6;i++) {
            int j=i==5 ? beta : (alpha+i*beta)%5;
            span.add(cells[5*i+j]);
            span.add(cells[5*i+(5-j)%5]);
        }
        int value=(2*alpha+beta)%5;
        assert(span.depth()==(alpha||beta ? 16 : 14));
        assert(span.independent(target)==(value!=1 && value!=4));
    }
    cout<<"Linear forms tested 25, support excludes H iff f(2,1) differs from ±1."<<endl;
}
