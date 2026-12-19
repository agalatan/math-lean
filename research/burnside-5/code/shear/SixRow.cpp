// codex-8e3d, #107. Prepend the Scan.cpp definitions as described in SIXROW.md.
// A positive i denotes d_i and a negative one its inverse (1 <= i <= 4).

// d_i=t^i d t^(-i). Conjugate the product by t^(first index).
// The first generator (the seed) generates the base subgroup.
Word row(const Word &p) {
    Word w;
    for (size_t j=0; j<p.size(); ++j) {
        int i=p[j], k=p[(j+1)%p.size()];
        w.push_back(i<0);
        int gap=((abs(k)-abs(i))%5+5)%5;
        w.insert(w.end(), min(gap,5-gap), 2 + (gap>2));
    }
    return w;
}

// Every cyclically reduced root up to bound, modulo rotation and inverse.
void roots(Relators &r, int bound, Word w={}) {
    if (!w.empty() && w.front()!=(w.back()^1)) {
        bool least=true;
        for (auto v : {w,inverse(w)}) for (size_t j=0;j<w.size();++j) {
            if (v<w) least=false;
            rotate(v.begin(),v.begin()+1,v.end());
        }
        if (least) r.add(w,true);
    }
    if (int(w.size())<bound) for (int i=0;i<4;i++) {
        if (!w.empty() && w.back()==(i^1)) continue;
        Word v=w;
        v.push_back(i);
        roots(r,bound,v);
    }
}

int main() {
    Word tail{2,2,-3,-3,-4};
    int count=0;
    do {
        Word p{1};
        p.insert(p.end(),tail.begin(),tail.end());
        int id=count++;
        bool alternate=true;
        for (size_t i=0;i<6;i++) if ((p[i]<0)!=(i%2==1)) alternate=false;
        Relators r;
        if (alternate) {
            // e_i=d_i d_{i+1}^-1. Each pair d_i d_j^-1 telescopes.
            Word e;
            for (size_t i=0;i<6;i+=2) {
                assert(p[i]<-p[i+1]);
                for (int j=p[i]; j< -p[i+1]; j++) e.push_back(j);
            }
            if (e==Word{1,2,2,2,3}) e=Word{1,-2,-2,3};
            roots(r,3);
            r.add(row(e));
        } else {
            roots(r,5);
            r.add(row(p));
        }
        Scan s;
        int index=s.run(r,20000,{});
        cout<<id<<" "<<(alternate?"e":"d")<<" "<<index<<" "<<s.nodes.size()-1<<endl;
        assert(index>0);
        assert(index==((id==2 || id==8 || id==20)?15625:625));
        assert(alternate==(id==14 || id==16 || id==25));
    } while (prev_permutation(tail.begin(),tail.end()));
    assert(count==30);
}
