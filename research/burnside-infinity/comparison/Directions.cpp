// codex-2f29. Read name and literal signed word. Output mask, name, first degree.
// See Directions.md for the interpolation bound and the kernel calculation.
#include <map>
constexpr int n = 12;
#include "Magnus.hpp"

// Echelon pivots are in increasing degree. Zero means no residual through n.
int depth(const Space &s, Row r) {
    for (int j = 0; j < int(coords.size()); ++j) if (r[j]) {
        const auto &b = s.basis[j];
        if (b.empty()) return len[coords[j]];
        int t = 5 - r[j];
        for (int k = j; k < int(coords.size()); ++k)
            r[k] = (r[k] + t * b[k]) % 5;
    }
    return 0;
}

// Verify a cyclic basis for the degree >= 6 part of the kernel over R.
void kernel(const Space &s, E u, E v) {
    E x = pw(u,5), y = pw(v,5), z = comm(x,v);
    assert(depth(s,logrow(z)) == 6);
    Space t = s;
    vector<E> basis{z};
    t.add(logrow(z));
    for (size_t j = 0; j < basis.size(); ++j) {
        for (const E *g : {&A,&B}) {
            E h = comm(basis[j],*g);
            if (h.wt() > n) continue;
            int before = t.rank;
            t.add(logrow(h));
            if (t.rank > before) basis.push_back(h);
        }
    }
    assert(basis.size() == 18 && t.rank == s.rank + 18);
    t.add(logrow(x));
    t.add(logrow(y));
    assert(t.rank == 716);
    assert(!depth(s,logrow(comm(x,y))));
    for (const E &h : basis) {
        assert(!depth(s,logrow(comm(x,h))));
        assert(!depth(s,logrow(comm(y,h))));
    }
}

// On the paired generators, the leading map kills the line p-q.
void paired(const Space &s) {
    E v = A*B, w = B*A;
    E c = comm(w,v), t = comm(comm(c,w),comm(c,v));
    E p = comm(t,v), q = comm(t,w), diff = p*inv(q);
    assert(depth(s,logrow(p)) == 10);
    assert(depth(s,logrow(diff)) == 11);
    assert(depth(s,logrow(comm(diff,v*w))) == 12);
    for (const E *a : {&p,&q}) for (const E *b : {&v,&w})
        assert(depth(s,logrow(comm(*a,*b))) == 12);
}

// Dimension in the elementary abelian kernel over R. Close under commutation
// with each ambient generator. New pivots alone need to be enqueued.
int normalRank(const Space &s, const vector<E> &initial) {
    Space t = s;
    vector<E> basis;
    auto add = [&](const E &x) {
        if (x.wt() > n) return;
        int before = t.rank;
        t.add(logrow(x));
        if (t.rank > before) basis.push_back(x);
    };
    for (const E &x : initial) add(x);
    for (size_t j = 0; j < basis.size(); ++j) {
        add(comm(basis[j],A));
        add(comm(basis[j],B));
    }
    return t.rank - s.rank;
}

void compareWords(const Space &s, int mask, const map<string,E> &values) {
    E j = values.at("J1"), k = values.at("J2"), d = values.at("delta");
    int star = mask & 32 ? 15 : 18;
    for (const E *x : {&j,&k,&d}) assert(normalRank(s,{*x}) == star);
    assert(normalRank(s,{j,k,d}) == star);

    vector<E> rows;
    for (const auto &entry : values)
        if (entry.first.find_first_not_of("0123456789") == string::npos)
            rows.push_back(entry.second);
    assert(rows.size() == 89);
    E x = values.at("27"), y = values.at("1906");
    int all = mask & 2 ? 5 : 18;
    assert(normalRank(s,rows) == all);
    assert(normalRank(s,{x,y}) == all);
    assert(normalRank(s,{x}) == (mask & 2 ? 4 : 18));
    assert(normalRank(s,{y}) == (mask & 2 ? 4 : 18));
    assert(normalRank(s,{x,y,j}) == max(all,star));
}

int main() {
    setup();
    assert(coords.size() == 742);
    const map<char,E> letters{{'a',A},{'b',B},{'A',inv(A)},{'B',inv(B)}};
    map<string,Row> words;
    map<string,E> values;
    string name, word;
    while (cin >> name >> word) {
        E value;
        for (char c : word) value = value * letters.at(c);
        assert(value.wt() >= 6 && !words.count(name));
        words[name] = logrow(value);
        values[name] = value;
    }
    assert(!words.empty());
    vector<E> roots{A,A*B,A*pw(B,2),A*pw(B,3),A*pw(B,4),B};
    Space spaces[7];
    for (int j = 0; j < 7; ++j) {
        Mat samples;
        if (j == 6) grid(gen[0].e,1,2,0,samples);  // zero vector
        else grid(roots[j],0,1,0,samples);
        for (auto &row : samples) spaces[j].add(std::move(row));
    }
    for (int mask = 0; mask < 64; ++mask) {
        int count = __builtin_popcount(mask);
        if (count < 4) continue;
        Space s = spaces[6];
        vector<int> omitted;
        for (int i = 0; i < 6; ++i) {
            if (!(mask & (1 << i))) { omitted.push_back(i); continue; }
            for (const auto &row : spaces[i].basis) if (!row.empty()) s.add(row);
        }
        assert(s.rank == (count == 4 ? 696 : count == 5 ? 715 : 716));
        if (count == 4) {
            kernel(s,roots[omitted[0]],roots[omitted[1]]);
            if (mask & 2) paired(s);
            compareWords(s,mask,values);
        }
        for (const auto &entry : words)
            cout << mask << ' ' << entry.first << ' ' << depth(s,entry.second) << '\n';
    }
}
