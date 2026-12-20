// codex-8e3d, #173. Checked integral Magnus arithmetic shared by lift and replay.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

#ifndef CAP
#define CAP 13
#endif
static_assert(CAP >= 13 && CAP <= 15);
constexpr int D = CAP, M = 2 << D;
using Z = __int128_t;
void need(bool b) { if (!b) throw runtime_error("invalid input or incomplete span"); }
Z add(Z a,Z b) {
    Z c;
    if (__builtin_add_overflow(a,b,&c)) throw overflow_error("add");
    return c;
}
Z mul(Z a,Z b) {
    Z c;
    if (__builtin_mul_overflow(a,b,&c)) throw overflow_error("multiply");
    return c;
}
Z neg(Z a) { return mul(a,-1); }
string decimal(Z a) {
    if (a<0) return "-" + decimal(neg(a));
    string r;
    do { r += char('0' + a%10); a/=10; } while (a);
    reverse(r.begin(),r.end());
    return r;
}

// The index is the binary monomial with a leading 1. a=0, u=1.
// Store only the augmentation part. The scalar term is always 1.
struct Unit {
    vector<Z> a;
    Unit() : a(M) {}
    int start() const {
        int i=2;
        while (i<M && !a[i]) ++i;
        return i;
    }
};
Unit letter(int i) { Unit r; r.a[i]=1; return r; }

Unit product(const Unit& x,const Unit& y) {
    Unit r;
    int ix=x.start(), iy=y.start();
    for (int i=min(ix,iy); i<M; i++) r.a[i]=add(x.a[i],y.a[i]);
    for (int s=2; s<=M/2; s*=2) {
        if (iy>=2*s) continue;
        for (int i=ix; i<M/s; ++i) if (x.a[i]) {
            int k=(i-1)*s;
            for (int j=max(s,iy); j<2*s; ++j) if (y.a[j])
                r.a[k+j]=add(r.a[k+j],mul(x.a[i],y.a[j]));
        }
    }
    return r;
}
Unit inverse(const Unit& x) {
    Unit r;
    // Solve r*x=1 in ascending degree.
    int h=x.start();
    for (int i=h; i<M; ++i) {
        r.a[i]=add(r.a[i],neg(x.a[i]));
        if (!r.a[i]) continue;
        for (int s=2; s<=M/i && i<M/s; s*=2) {
            int k=(i-1)*s;
            for (int j=max(s,h); j<2*s; ++j) if (x.a[j])
                r.a[k+j]=add(r.a[k+j],neg(mul(r.a[i],x.a[j])));
        }
    }
    return r;
}
Unit power(const Unit& x,Z n) {
    if (n<0) return power(inverse(x),neg(n));
    if (n==1) return x;
    if (!n) return Unit();
    auto r=power(x,n/2);
    r=product(r,r);
    return n%2 ? product(r,x) : r;
}
Unit bracket(const Unit& x,const Unit& y) {
    return product(inverse(product(y,x)),product(x,y));
}

using Term = pair<int,Z>;
struct Basis {
    Unit value;
    vector<Term> sparse;
    explicit Basis(Unit u) : value(std::move(u)) {
        for (int i=value.start(); i<M; i++) if (value.a[i])
            sparse.emplace_back(i,value.a[i]);
    }
    // Left multiply the residual by the inverse of this correction.
    void remove(Unit& u,Z n, bool linear) const {
        if (!n) return;
        if (linear) {
            need(sparse.front().first >= (1 << (D/2+1)));
            for (auto [i,c]:sparse) u.a[i]=add(u.a[i],mul(neg(n),c));
        } else u=product(power(value,neg(n)),u);
    }
};
vector<int> keys;
vector<int> weight(M), slot(M);
vector<string> lyndon(M);
vector<Basis> fifths, pivots;
vector<int> pivot_key;
int degree(int i) { return 31-__builtin_clz(unsigned(i)); }
bool lyn(const string& s) {
    for (size_t j=1; j<s.size(); ++j)
        if (s>=s.substr(j)) return false;
    return true;
}
int index_of(const string& s) {
    int i=1;
    for (char c:s) i=i*2+(c=='u');
    return i;
}
void hall() {
    vector<Unit> words;
    for (int i=2; i<M; ++i) {
        string w;
        for (int j=i;j>1;j/=2) w+=(j&1?'u':'a');
        reverse(w.begin(),w.end());
        if (!lyn(w)) continue;
        lyndon[i]=w;
        weight[i]=degree(i);
        slot[i]=int(keys.size());
        keys.push_back(i);
        if (i<4) words.push_back(letter(i));
        else {
            size_t j=1;
            while (!lyn(w.substr(j))) ++j;
            int x=index_of(w.substr(0,j)),y=index_of(w.substr(j));
            need(!lyndon[x].empty() && !lyndon[y].empty());
            words.push_back(bracket(words[slot[x]],words[slot[y]]));
        }
        need(words.back().start()==i && words.back().a[i]==1);
        fifths.emplace_back(power(words.back(),5));
    }
}
