// codex-8e3d, #279 and #281. Collector adapted from codex-2f29.
#pragma once
// Standalone C++17 certificate for a group given by a triangular presentation.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;

using E = uint64_t;
constexpr int B = 3125;
constexpr int base[5] = {1,5,25,125,625};

namespace pc {
using X = array<int,19>;
vector<int> c[19][19];
X gen[19];

// The lists define x_j x_i = x_i x_j c[j][i] and omitted lists are empty.
// These are the nonempty initial parts through 18 of tab.h in
// research/burnside-widths/checks/barriers, treated here as definitions.
void define() {
    vector<int> T[35][35];
#include "../../burnside-widths/checks/barriers/tab.h"
    for (int j=2;j<=18;++j) for (int i=1;i<j;++i)
        for (int k:T[j][i]) if (k<=18) c[j][i].push_back(k);

    for (int i=1;i<=18;i++) {
        gen[i][i]=1;
        for (int j=i+1;j<=18;j++) for (int k:c[j][i]) {
            assert(k>j && k<=18);
            assert(i<=5 && j<=14);
        }
    }
}

void append(X& v,int i) {
    v[i]=(v[i]+1)%5;
    if (i>=6) return;
    X old=v;
    for (int j=i+1;j<=18;j++) v[j]=0;
    for (int j=i+1;j<=18;j++) for (int d=0;d<old[j];d++) {
        append(v,j);
        for (int k:c[j][i]) append(v,k);
    }
}
X product(X v,const X& w) {
    for (int i=1;i<=18;i++) for (int d=0;d<w[i];d++) append(v,i);
    return v;
}
X power5(const X& v) {
    auto u=product(v,v);
    return product(product(u,u),v);
}
// Evaluate the proposed action of x_i on a word in later generators.
// Only multiplication in the already constructed suffix group is used.
X action(int i,const X& v) {
    X res{};
    for (int j=i+1;j<=18;j++) for (int d=0;d<v[j];d++) {
        append(res,j);
        for (int k:c[j][i]) append(res,k);
    }
    return res;
}
X low(int n) {
    X v{};
    for (int i=1;i<=5;i++,n/=5) v[i]=n%5;
    return v;
}
E pack(const X& v) {
    E e=0;
    for (int j=1;j<=5;j++) e+=base[j-1]*v[j];
    for (int j=6;j<=18;j++) e|=E(v[j])<<(12+4*(j-6));
    return e;
}
void validate() {
    define();
    int triples=0;
    for (int i=18;i>=1;i--) for (int j=i+1;j<=18;j++) {
        X image=action(i,gen[j]);
        assert(power5(image)==X{});
        X v=gen[j];
        for (int r=0;r<5;r++) v=action(i,v);
        assert(v==gen[j]);
        for (int k=i+1;k<j;k++) {
            X other=action(i,gen[k]);
            X rhs=product(other,image);
            for (int l:c[j][k]) rhs=product(rhs,action(i,gen[l]));
            assert(product(image,other)==rhs);
            ++triples;
        }
    }
    assert(triples==816);
    // In each coset of the abelian normal subgroup on 6..18,
    // the fifth power is affine in the tail. Test zero and a basis.
    for (int n=0;n<B;n++) for (int j=5;j<=18;j++) {
        auto v=low(n);
        if (j>5) v[j]=1;
        assert(power5(v)==X{});
    }
    cout<<"Consistent exponent-five group, 816 triples and "<<14*B<<" fifth powers"<<endl;
}
} // namespace pc
constexpr unsigned mask = 4095;
// First 5 coordinates in base five, next 13 as four-bit digits.
// Add two reduced tails coordinatewise mod 5 with no carry between digits.
constexpr E one = 0x1111111111111ULL;
E plus5(E a,E b) {
    E t=a+b;
    return t-5*(((t+3*one)>>3)&one);
}
E lowprod[B][B], correction[B][3][125];
unsigned triple(E t) {
    return (t&15)+5*((t>>4)&15)+25*((t>>8)&15);
}
// t^b = t + (A_b-I)t. Tail coordinates 15..18 are central.
E act(E t,int b) {
    auto& d=correction[b];
    E x=plus5(t,d[0][triple(t)]);
    E y=plus5(d[1][triple(t>>12)],d[2][triple(t>>24)]);
    return plus5(x,y);
}
E mul(E g,E h) {
    auto w=lowprod[g&mask][h&mask];
    auto t=plus5(w>>12,h>>12);
    return (w&mask)|(plus5(t,act(g>>12,h&mask))<<12);
}
E inverse(E a) {
    E b=mul(a,a);
    return mul(b,b);
}
void fast_tables() {
    for (int b=0;b<B;b++) {
        auto u=pc::low(b);
        pc::X col[9];
        for (int j=0;j<9;j++) {
            auto w=pc::product(pc::gen[6+j],u);
            for (int i=1;i<=5;i++) assert(w[i]==u[i]);
            w[6+j]=(w[6+j]+4)%5;
            col[j]=w;
        }
        for (int i=0;i<3;i++) for (int t=1;t<125;t++) {
            pc::X x{};
            for (int j=0,k=t;j<3;j++,k/=5)
                for (int l=6;l<=18;l++) x[l]=(x[l]+(k%5)*col[3*i+j][l])%5;
            correction[b][i][t]=pc::pack(x)>>12;
        }
    }
    for (int a=0;a<B;a++) {
        lowprod[a][0]=a;
        for (int j=0;j<5;j++) lowprod[a][base[j]]=pc::pack(pc::product(pc::low(a),pc::gen[j+1]));
    }
    for (int a=0;a<B;a++) for (int b=1,j=0;b<B;b++) {
        if (j<4 && b>=base[j+1]) ++j;
        if (b!=base[j]) lowprod[a][b]=mul(lowprod[a][b-base[j]],base[j]);
    }
}
