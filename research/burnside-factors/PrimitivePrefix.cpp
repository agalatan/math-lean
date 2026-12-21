// codex-8e3d, #393. Build with assertions. See PrimitivePrefix.md.
constexpr int n = 14;
#include "../burnside-star/code/Magnus.hpp"

const string J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
const string J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";
constexpr int L = 1 << (n - 5);
constexpr int tags = 7;

struct Marks {
    E a, b;
    E eval(const string &w) const {
        E u, ai = inv(a), bi = inv(b);
        for (char c : w) {
            assert(c == 'a' || c == 'A' || c == 'b' || c == 'B');
            u = u * (c == 'a' ? a : c == 'b' ? b : c == 'A' ? ai : bi);
        }
        return u;
    }
};

// A breadth-first traversal with the two positive shears and the swap.
// Keep one positive basis of determinant +1 per possible second column.
// The subsequent closure tests check completeness in the quotient.
using Pair = pair<string,string>;
vector<Pair> lifts() {
    vector<Pair> todo = {{"a","b"}}, out;
    bool seen[625] = {}, used[25] = {};
    for (size_t j = 0; j < todo.size(); ++j) {
        auto [p,q] = todo[j];
        int i = count(p.begin(),p.end(),'a') % 5, k = (p.size()-i) % 5;
        int h = count(q.begin(),q.end(),'a') % 5, l = (q.size()-h) % 5;
        int d = (i*l + 25 - k*h) % 5;
        assert(d == 1 || d == 4);
        int m = i*125 + k*25 + h*5 + l;
        if (seen[m]) continue;
        seen[m] = true;
        if (d == 1 && !used[5*h+l]) {
            used[5*h+l] = true;
            out.emplace_back(p,q);
        }
        for (const auto &s : vector<Pair>{{"ab","b"},{"a","ba"},{"b","a"}}) {
            auto sub = [&](const string &w) {
                string z;
                for (char c : w) z += (c == 'a' ? s.first : s.second);
                return z;
            };
            todo.emplace_back(sub(p),sub(q));
        }
    }
    assert(count(seen,seen+625,true) == 240 && out.size() == 24);
    return out;
}

Row row(const E &w) {
    assert(w.wt() >= 5);
    auto r = logrow(w);
    assert(r.back() == 0);
    r.resize(nc);
    return r;
}

void impose(Basis &b, vector<E> q) {
    for (size_t i = 0; i < q.size(); ++i) {
        E v = q[i];
        if (b.independent(row(v),true) && v.wt() < n) {
            q.push_back(ad(inv(A),v));
            q.push_back(ad(inv(B),v));
        }
    }
}

int logOrder(const Basis &b) { return 8 + int(coords.size()) - b.depth(); }

// Test the graph of the map on conjugates of the literal word.
void characters(Basis &b, E x, int dim) {
    assert(x.wt() == 6);
    vector<E> u(L);
    u[1] = x;
    for (int j = 2; j < L; ++j) u[j] = comm(u[j/2], j%2 ? B : A);
    for (int j = 1; j < L; ++j) {
        assert(u[j].wt() >= 6+len[j]);
        for (int k = 1; k < j && 12+len[k]+len[j] <= n; ++k)
            assert(!b.independent(row(comm(u[k],u[j]))));
    }
    int start = b.depth();
    // Tags: binomial coefficients of the a-exponent, then signed
    // b-prefix moments of orders zero, one and two at negative height.
    for (int j = 1; j < L; ++j) {
        auto r = row(u[j]);
        for (int i = 0; i < 4; ++i) if (j == (1 << i)) r[nc-tags+i] = 1;
        if (j == 3) r[nc-3] = 1;
        if (j == 5) { r[nc-2] = 4; r[nc-1] = 1; }
        if (j == 9) r[nc-1] = 2;
        b.add(r);
    }
    for (int i = 0; i < tags; ++i)
        assert(b.b[nc-tags+i].empty() == (i < dim));
    int actual = b.depth() - start - (tags-dim);
    cout << "orbit rank " << actual << ", prefix dimension " << dim << endl;
    assert(actual == (dim == 7 ? 17 : 14));
    b.pop(start);
}

void nielsen(Basis &b, const vector<Pair> &bases, bool controls) {
    // All images under a generating set. The zero-vector powers are
    // stable under every substitution and need no extra check.
    for (const Marks &s : vector<Marks>{{A*B,B},{B,A},{inv(A),B}}) {
        assert(!b.independent(row(pw(s.a,5))));
        for (const auto &[p,q] : bases) {
            E u = s.eval(q);
            assert(!b.independent(row(pw(u,5))));
            if (controls) {
                Marks pair0{s.eval(p),u};
                assert(!b.independent(row(pair0.eval(J1))));
            }
        }
    }
}

#include "NielsenCost.hpp"

int main(int argc, char **argv) {
    assert(argc == 1 || (argc == 2 && string(argv[1]) == "--cost"));
    setup();
    assert(coords.size() == 2533 && gen[0].s == "ab");
    nc = int(coords.size()) + tags;
    auto bases = lifts();
    Marks id{A,B};
    // Compare the two literal substitutions of J1 with J1 and J1^-1
    // by rotations in C5*C5. The shear acts on the primitive quotient.
    auto reduce = [](string s) {
        string w;
        for (char c : s) {
            assert(c == 'a' || c == 'A' || c == 'b' || c == 'B');
            char inverse = c=='a' ? 'A' : c=='A' ? 'a' : c=='b' ? 'B' : 'b';
            if (!w.empty() && w.back() == inverse) w.pop_back();
            else if (w.size() >= 2 && w.back() == c && w[w.size()-2] == c) {
                w.resize(w.size()-2);
                w += string(2,inverse);
            } else w += c;
        }
        return w;
    };
    for (bool flip : {false,true}) {
        string s, goal;
        for (char c : J1) {
            if (flip) s += (c=='b' ? 'B' : c=='B' ? 'b' : c);
            else s += (c=='a' ? "aB" : c=='A' ? "bA" : string(1,c));
            if (flip) goal = (c=='a' ? 'A' : c=='A' ? 'a' : c=='b' ? 'B' : 'b') + goal;
            else goal += c;
        }
        s = reduce(s);
        bool match = false;
        for (size_t j = 0; j < s.size(); ++j) {
            string v = reduce(s.substr(j)+s.substr(0,j));
            if (v.size() == goal.size() && (goal+goal).find(v) != string::npos) match = true;
        }
        assert(match);
    }
    Basis b;
    vector<E> primitive{pw(A,5)};
    for (const auto &s : bases) primitive.push_back(pw(id.eval(s.second),5));
    impose(b,std::move(primitive));
    assert(logOrder(b) == 206);
    Mat zero;
    grid(gen[0].e,1,2,0,zero);
    for (auto &v : zero) { v.resize(nc); b.add(v); }
    assert(logOrder(b) == 180);
    nielsen(b,bases,false);
    cout << "Primitive closure and zero-vector powers checked" << endl;

    if (argc == 2) {
        cost::verifyCost(b,bases);
        return 0;
    }
    E x = id.eval(J2);
    impose(b,{id.eval(J1)});
    assert(logOrder(b) == 133);
    characters(b,x,7);
    int base = b.depth();
    impose(b,{pw(id.eval("aabb"),5),pw(id.eval("aaBB"),5)});
    assert(logOrder(b) == 114);
    characters(b,x,6);
    b.pop(base);

    vector<E> controls;
    for (const auto &[p,q] : bases) {
        Marks s{id.eval(p),id.eval(q)};
        controls.push_back(s.eval(J1));
    }
    impose(b,std::move(controls));
    assert(logOrder(b) == 39);
    nielsen(b,bases,true);
    for (int i = 0; i < int(coords.size()); ++i)
        if (len[coords[i]] == 14) assert(!b.b[i].empty());
    cout << "Nielsen closure of J1, order 5^39, D14 trivial" << endl;

    vector<E> powers;
    for (auto w : {"aabb", "aaabb", "aaababb", "aababbb", "aaabaabb"}) {
        E z = pw(id.eval(w),5);
        assert(!b.independent(row(comm(z,A))));
        assert(!b.independent(row(comm(z,B))));
        powers.push_back(z);
    }
    assert(b.independent(row(x)));
    assert(!b.independent(row(x*pw(id.eval("abAb"),5))));
    assert(!b.independent(row(inv(x)*pw(powers[0],2)*pw(powers[1],2))));
    // ReflectionStep. ad(g,u) = g u g^-1.
    E T=ad(inv(A),B), Y=ad(inv(T),B), p=comm(B,inv(Y)), q=Y*B;
    E P=ad(inv(q),p), Q=ad(q,inv(p)), d=comm(P,Q);
    E z=ad(inv(id.eval("baBBabb")*pw(T,3)),x);
    assert(b.independent(row(d)));
    assert(!b.independent(row(d*x)));
    assert(!b.independent(row(ad(inv(P),z)*d)));
    assert(!b.independent(row(inv(x)*comm(p,ad(inv(Y),p)))));
    cout << "Reflected comparison and repeated-input bridge checked" << endl;
    // Twice.md. Evaluate the four class-two tests before imposing
    // the missing fifth powers. ad(g,u) = g u g^-1.
    E w1=ad(inv(A),T), w0=inv(w1)*B*pw(T,2);
    auto diff=[](const E &g,const E &t) { return ad(g,t)*inv(t); };
    E r=diff(T,inv(w1)), m=diff(T,r), t2=diff(T,m), t3=diff(T,t2);
    E X0=comm(comm(r,m),r), Y0=t3*inv(comm(r,t2));
    auto powerOfX=[&](const E &c,int i) {
        assert(!b.independent(row(c*pw(x,-i))));
    };
    powerOfX(X0,4);
    powerOfX(Y0,3);
    powerOfX(comm(r,diff(w0,t2)),3);
    powerOfX(comm(r,diff(w0,diff(w0,m))),2);
    powerOfX(comm(m,diff(w0,m)),4);
    powerOfX(comm(diff(w0,r),diff(w0,m)),3);
    powerOfX(pw(m*w0,5)*inv(pw(w0,5)),1);
    int before=b.depth();
    impose(b,{pw(w0,5)});
    assert(b.depth()==before+1 && b.independent(row(x)));
    b.pop(before);
    cout << "Twice adjacent pair, four commutators and two fifth powers checked" << endl;
    for (const auto &v : powers) assert(b.independent(row(v),true));
    assert(logOrder(b) == 34);
    cout << "Central kernel, four-letter root and two-root formulas checked" << endl;
}
