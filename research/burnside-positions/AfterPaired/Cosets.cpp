// codex-2f29. Two S65 equations in a group of exponent dividing five.
// c++ -O3 -std=c++17 -Wall -Wextra -Werror Cosets.cpp -o Cosets
// ./Cosets           uses (m,n) and (n^-1,m^-1)
// ./Cosets --same    uses (m,n) and (m^-1,n^-1)
//
// For q = n^-2 m, put D = <q^(n^i) : 0 <= i < 5>. We enumerate
// right cosets H d in D, H = <q, [m,(m^n)^2]>. The first equation
// makes H abelian, so |H| <= 25. Also [<m,n>:D] <= 5.
//
// A row represents an actual coset. A fresh row is just a new name
// for the coset at the end of a path. Distinct names need not denote
// distinct cosets. Every identification is forced by a relator, a
// subgroup loop or consistency of a letter or its inverse. Thus the
// number of rows left at closure is an upper bound on the index.
// The separate final table checks test consistency of the result.

#ifdef NDEBUG
#error "Run this enumeration with assertions enabled."
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace {

// Bytes 0..4 denote q^(n^i), bytes 5..9 denote their inverses.
using Word = std::string;

int inverse(int c) {
    return c < 5 ? c + 5 : c - 5;
}

Word reverse_word(const Word& w) {
    Word result;
    for (auto it = w.rbegin(); it != w.rend(); ++it) {
        result.push_back(static_cast<char>(inverse(*it)));
    }
    return result;
}

Word shift(Word w, int offset) {
    assert(offset >= -5 && offset <= 5);
    for (char& c : w) {
        c = static_cast<char>((c % 5 + offset + 5) % 5 + (c / 5) * 5);
    }
    return w;
}

Word reduce(const Word& w) {
    Word result;
    for (char c : w) {
        if (!result.empty() && result.back() == inverse(c)) result.pop_back();
        else result.push_back(c);
    }
    return result;
}

Word cyclic_reduce(Word w) {
    while (w.size() >= 2 && w.front() == inverse(w.back())) {
        w = w.substr(1, w.size() - 2);
    }
    return w;
}

std::string display(const Word& w) {
    std::string result;
    for (int c : w) result.push_back("abcdeABCDE"[c]);
    return result;
}

// A pair (i,w) represents n^i w. Multiplication uses
// n^i w n^j v = n^(i+j) w^(n^j) v.
struct Element {
    int exponent;
    Word row;

    Element operator*(const Element& rhs) const {
        return {(exponent + rhs.exponent) % 5,
                reduce(shift(row, rhs.exponent) + rhs.row)};
    }

    Element inv() const {
        return {(5 - exponent) % 5, shift(reverse_word(row), -exponent)};
    }

    Element pow(int k) const {
        if (k < 0) return inv().pow(-k);
        Element z{0, ""};
        for (int i = 0; i < k; ++i) z = z * *this;
        return z;
    }
};

Element comm(const Element& u, const Element& v) {
    return u.inv() * v.inv() * u * v;
}

Element inner(const Element& u, const Element& v) {
    return comm(u, (v.inv() * u * v).pow(2));
}

Element defect(const Element& u, const Element& v) {
    return comm(inner(u, v), v.pow(-2) * u);
}

// Every relator can be conjugated by n^j, inverted, and cyclically
// rotated. We keep all distinct orientations in lexicographic order
// so a new edge can trigger scans starting with its letter.
struct Relations {
    std::set<Word> words;
    std::array<std::vector<Word>, 10> by_first;

    void add(const Element& z) {
        assert(z.exponent == 0);
        const Word w = cyclic_reduce(z.row);
        for (int j = 0; j < 5; ++j) {
            const Word v = shift(w, j);
            for (std::size_t k = 0; k < v.size(); ++k) {
                const Word r = v.substr(k) + v.substr(0, k);
                words.insert(r);
                words.insert(reverse_word(r));
            }
        }
    }

    // Add (n^i w)^5 = 1 for freely reduced row words of lengths 1..3.
    // The five shifts in add() let us start with q or q^-1.
    void powers(const Word& w) {
        for (int i = 0; i < 5; ++i) add(Element{i, w}.pow(5));
        if (w.size() == 3) return;
        for (char c = 0; c < 10; ++c) {
            if (w.back() != inverse(c)) powers(w + c);
        }
    }

    void index() {
        for (const Word& r : words) {
            assert(!r.empty());
            by_first[static_cast<int>(r.front())].push_back(r);
        }
    }
};

struct Row {
    int edge[10] = {};
    int parent = 0;  // zero means the row is still a representative
};

class Enumerator {
    const Relations& rel;
    const int cap;
    std::vector<Row> table;  // index zero is reserved for undefined edges
    int live = 1;
    std::vector<std::array<int, 3>> pending;
    std::vector<std::pair<int, int>> triggers;

    int root(int i) {
        while (int p = table[i].parent) {
            assert(0 < p && p < i);
            if (table[p].parent) table[i].parent = table[p].parent;
            i = p;
        }
        return i;
    }

    int next(int i, int letter) {
        int j = table[root(i)].edge[letter];
        return j ? root(j) : 0;
    }

    // Once two rows are known to agree, the smaller name survives.
    // Its row must satisfy every edge constraint from the discarded row.
    void identify(int i, int j) {
        i = root(i);
        j = root(j);
        if (i == j) return;
        if (i > j) std::swap(i, j);
        table[j].parent = i;
        --live;
        for (int c = 0; c < 10; ++c) {
            if (int d = table[j].edge[c]) {
                // Remove the reverse pointer to the dead row before reattaching it.
                table[j].edge[c] = 0;
                if (table[d].edge[inverse(c)] == j) table[d].edge[inverse(c)] = 0;
                pending.push_back({i, c, d});
            }
        }
    }

    void propagate() {
        while (!pending.empty()) {
            auto [i, c, j] = pending.back();
            pending.pop_back();
            i = root(i);
            j = root(j);
            if (int a = next(i, c)) {
                identify(a, j);
            } else if (int b = next(j, inverse(c))) {
                identify(b, i);
            } else {
                table[i].edge[c] = j;
                table[j].edge[inverse(c)] = i;
                triggers.emplace_back(i, c);
                triggers.emplace_back(j, inverse(c));
            }
        }
    }

    void connect(int i, int c, int j) {
        pending.push_back({i, c, j});
        propagate();
    }

    int fresh(int i, int c) {
        if (defined() >= cap) {
            std::fprintf(stderr, "OPEN at cap %d, live=%d\n", cap, live);
            std::exit(EXIT_FAILURE);
        }
        int j = static_cast<int>(table.size());
        table.emplace_back();
        ++live;
        connect(i, c, j);
        return j;
    }

    // H contains each supplied subgroup word. Impose these loops only
    // at the base coset. All intermediate steps may receive fresh names.
    void subgroup_loop(const Word& w) {
        assert(!w.empty());
        int a = 1;
        for (std::size_t k = 0; k + 1 < w.size(); ++k) {
            int b = next(a, w[k]);
            a = b ? b : fresh(a, w[k]);
        }
        connect(a, w.back(), 1);
    }

    // Follow a relator from both ends of a loop at p. A completed
    // forward path must end at p. With just one gap the missing edge
    // is forced. No deductions are made from a larger gap.
    void scan(const Word& w, int p) {
        std::size_t i = 0, j = w.size();
        int a = p, b = p;
        while (i < j) {
            int v = next(a, w[i]);
            if (!v) break;
            a = v;
            ++i;
        }
        if (i == j) {
            identify(a, p);
            propagate();
            return;
        }
        while (j > i + 1) {
            int v = next(b, inverse(w[j - 1]));
            if (!v) return;
            b = v;
            --j;
        }
        connect(a, w[i], b);
    }

    void drain() {
        while (!triggers.empty()) {
            auto [p, c] = triggers.back();
            triggers.pop_back();
            for (const Word& w : rel.by_first[c]) {
                if (root(p) != p) break;
                scan(w, p);
            }
        }
    }

    void verify_loop(const Word& w, int i) {
        int a = i;
        for (int c : w) {
            a = next(a, c);
            assert(a != 0);
        }
        assert(a == i);
    }

    int defined() const { return static_cast<int>(table.size()) - 1; }

public:
    Enumerator(const Relations& r, int limit) : rel(r), cap(limit) {
        table.reserve(cap + 1);
        table.resize(2);  // row 1 is H
    }

    void run(const Word& q, const Word& b, int expected) {
        subgroup_loop(q);
        subgroup_loop(b);
        drain();
        for (int i = 1; i <= defined(); ++i) {
            for (int c = 0; c < 10 && i == root(i); ++c) {
                if (!next(i, c)) {
                    fresh(i, c);
                    drain();
                }
            }
        }
        assert(pending.empty() && triggers.empty());
        verify_loop(q, 1);
        verify_loop(b, 1);
        int count = 0;
        for (int i = 1; i <= defined(); ++i) {
            if (root(i) != i) continue;
            for (int c = 0; c < 10; ++c) {
                int j = next(i, c);
                assert(j && next(j, inverse(c)) == i);
            }
            for (const Word& r : rel.words) verify_loop(r, i);
            ++count;
        }
        assert(count == live && live == expected);
        std::printf("CLOSED defined=%d coincidences=%d live=%d\n",
                    defined(), defined() - live, live);
    }
};

}  // namespace

int main(int argc, char** argv) {
    const bool same = argc == 2 && std::string(argv[1]) == "--same";
    if (argc != 1 && !same) {
        std::fprintf(stderr, "usage: %s [--same]\n", argv[0]);
        return EXIT_FAILURE;
    }
    const Element n{1, ""};
    const Element m{2, Word(1, 0)};  // m = n^2 q
    const Element q = n.pow(-2) * m;
    const Element b = inner(m, n);
    assert(q.exponent == 0 && b.exponent == 0);
    const Element first = defect(m, n);
    const Element second = same ? defect(m.inv(), n.inv()) : defect(n.inv(), m.inv());

    Relations rel;
    rel.add(first);
    rel.add(second);
    rel.powers(Word(1, 0));
    rel.powers(Word(1, 5));
    rel.index();
    std::printf("inputs=(m,n),%s subgroup=%s,%s\n", same ? "(M,N)" : "(N,M)",
                display(q.row).c_str(), display(b.row).c_str());
    std::printf("cyclic defects=%s,%s oriented relators=%zu\n",
                display(cyclic_reduce(first.row)).c_str(),
                display(cyclic_reduce(second.row)).c_str(), rel.words.size());
    std::fflush(stdout);

    Enumerator enumeration(rel, same ? 16000000 : 9500000);
    enumeration.run(q.row, b.row, same ? 625 : 125);
}
