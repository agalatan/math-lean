// codex-2f29. Degree-ten selection test for H. See RankCells.md.
#include <array>
#include <set>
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

int main(int argc, char** argv) {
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

    // After 181-row elimination, index each remaining coefficient by
    // the monomial sentinel and letter bits, as in Magnus.hpp.
    auto matrix=[](const Row& r) {
        auto z=[&](int i) {return int(r.at(i-32));};
        // xx, yy, xy, zz, xz, yz in that order.
        return vector<int>{z(277),z(343),z(299),
            (4*z(277)+z(299)+z(597)+z(683)+4*z(1197)+3*z(1203)
                +3*z(1205)+4*z(1229))%5,
            (3*z(277)+2*z(299)+4*z(597))%5,
            (4*z(299)+2*z(343)+4*z(683))%5};
    };
    assert(matrix(target)==vector<int>({1,4,3,4,0,0}));
    for (int c=0;c<30;c++) {
        int i=c/5,j=c%5;
        int x=i<5,y=i<5?i:1,z=i<5?j:(5-j)%5;
        bool hit=false;
        for (const Row& r:cells[c]) {
            auto v=matrix(r);
            int k=v[i==5?1:0];
            hit|=k!=0;
            assert(v==vector<int>({k*x*x%5,k*y*y%5,k*x*y%5,
                k*z*z%5,k*x*z%5,k*y*z%5}));
        }
        assert(hit);
    }
    cout<<"Each cell projects onto its prescribed rank-one matrix line."<<endl;

    // Calibrate the scalar on a fourth-layer commutator for each slope.
    for (int i=0;i<6;i++) {
        E z=i<5?B:A, r=i<5?A:B;
        E d=comm(comm(comm(r,z),z),z);
        E v=pw(B,3*i%5);
        E q=(i==5?B:v*A*v)*d;
        auto m=matrix(project(fifth(q)));
        assert(m[i==5?1:0]==(i==5?2:3));
    }

    // The rank-one matrix condition already admits this pair at radius four.
    E p1=pw(B,2)*pw(A,2)*B*inv(A),p2=pw(B,-2)*pw(A,2)*B*A;
    auto u=project(fifth(p1)),v=project(fifth(p2));
    assert(matrix(u)==vector<int>({3,2,4,2,1,3}));
    assert(matrix(v)==vector<int>({3,2,4,2,4,2}));
    // A correction of the first root matches the whole 17-dimensional test.
    E p=p1*pw(bracket("aab"),4)*pw(bracket("abb"),2)*pw(bracket("aaab"),2)
          *bracket("aaaabb")*bracket("aaabbb");
    auto w=project(fifth(p));
    assert(u!=w);
    for (int i=0;i<nc;i++) assert((w[i]+v[i])%5==target[i]);

    if(argc>1){
        assert(argc==2 && string(argv[1])=="--symmetry");
        set<array<int,3>> slots;
        Basis seen;
        int nrows=0,i,j,k;
        string w;
        while(cin>>i>>j>>k>>w){
            E q;
            assert(0<=i && i<6 && 0<=j && j<5 && 1<=k && k<=4);
            assert(slots.insert({i,j,k}).second);
            for(char c:w){
                assert(c=='a'||c=='b');
                q=q*(c=='a'?A:B);
            }
            Row r=project(fifth(q));
            auto v=matrix(r);
            int x=i<5, y=i<5?i:1;
            assert(v==vector<int>({k*x*x%5,k*y*y%5,k*x*y%5,
                k*j*j%5,k*x*j%5,k*y*j%5}));
            seen.add(r);
            nrows++;
        }
        assert(cin.eof() && nrows==120 && seen.depth()==17 && !seen.independent(target));
        cout<<"Symmetry examples "<<nrows<<" span "<<seen.depth()
            <<" target outside "<<seen.independent(target)<<endl;
        return 0;
    }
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
    // Restriction to pivot coordinates is injective on the common span.
    const auto compress=[&](const Row& x){
        Row y;
        for (int j:total.piv) y.push_back(x[j]);
        return y;
    };
    Mat shortRows[30];
    for(int i=0;i<30;i++)for(auto& r:cells[i])shortRows[i].push_back(compress(r));
    Row shortTarget=compress(target);
    nc=17;
    Basis small;
    long long pass[31]={}, fail[31]={}, stable[31]={};
    set<unsigned> good;
    auto visit=[&](auto& self,unsigned m,int lo,unsigned flip)->void{
        int d=__builtin_popcount(m);
        pass[d]++;
        good.insert(m);
        if(m==flip) stable[d]++;
        for(int i=lo;i<30;i++){
            int old=small.depth();
            small.add(shortRows[i]);
            if(small.independent(shortTarget)){
                int j=5*(i/5)+(5-i%5)%5;
                self(self,m|(1u<<i),i+1,flip|(1u<<j));
            }else fail[d+1]++;
            small.pop(old);
        }
    };
    visit(visit,0,0,0);
    int maximal[31]={},stableMax[31]={};
    for(unsigned m:good){
        bool max=true,stable=true;
        for(int i=0;i<30;i++){
            int j=5*(i/5)+(5-i%5)%5;
            if(((m>>i)^(m>>j))&1)stable=false;
            if(!(m>>i&1)&&good.count(m|(1u<<i)))max=false;
        }
        if(max){
            int d=__builtin_popcount(m);
            maximal[d]++;
            if(stable)stableMax[d]++;
        }
    }
    assert(pass[11]==255 && stable[11]==7 && pass[12]==0);
    for(int d=0;d<=30;d++)
        if(d!=5&&d!=6&&d!=7&&d!=10&&d!=11)assert(maximal[d]==0);
    cout<<"Size, excluding, pruned at last insertion, stable, maximal, both"<<endl;
    for(int d=0;d<=30;d++)if(pass[d]||fail[d])
        cout<<d<<" "<<pass[d]<<" "<<fail[d]<<" "<<stable[d]<<" "
            <<maximal[d]<<" "<<stableMax[d]<<endl;
}
