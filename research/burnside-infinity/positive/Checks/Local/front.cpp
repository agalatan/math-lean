// Positive words in the truncated free monoid. C++17, no external dependencies.
// Usage: c++ -std=c++17 -O3 front.cpp -o front && ./front 0 25
// The first argument must be zero. The second sets the last radius.
// The four forward operations are append a,b and prepend a,b. The inverse
// operations are partial, defined exactly when the corresponding letter occurs.
// Starting from the fifth powers, each collision of two transitions with the
// same label and equivalent sources forces their targets to agree. This is
// necessary for every closed equivalence relation. The final quotient has
// well-defined transitions, so no additional identifications are needed.
// This does *not* claim completeness in the unrestricted Burnside group.

#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Id = std::uint32_t;
using Edge = std::pair<Id, Id>;

static void check(bool valid) {
    if (!valid) throw std::logic_error("closure verification failed");
}

// Encode a word by writing a leading 1 followed by its letters (a=0, b=1).
// 1 denotes the empty word. 0 denotes an undefined transition.
static std::string decode(Id w) {
    std::string s;
    while (w > 1) {
        s.insert(s.begin(), (w & 1) ? 'b' : 'a');
        w >>= 1;
    }
    return s;
}

template <class Callback>
static void edges(unsigned n, Callback f) {
    for (Id base = 1; base < (1u << n); base <<= 1) {
        for (Id v = base; v < 2 * base; ++v) {
            f(v, 0, v * 2);
            f(v, 1, v * 2 + 1);
            f(v, 2, v + base);
            f(v, 3, v + 2 * base);
        }
    }
}

template <class Callback>
static void fifths(unsigned n, Callback f) {
    for (unsigned len = 1; 5 * len <= n; ++len) {
        for (Id u = 0; u < (1u << len); ++u) {
            Id w = 1;
            for (int j = 0; j < 5; ++j) w = (w << len) | u;
            f(w);
        }
    }
}

class Folding {
    struct Node {
        Id parent = 0;
        Id size = 1;
        std::array<Id, 8> next{};
    };

    const unsigned n;
    const Id limit;
    std::vector<Node> nodes;
    std::vector<Edge> pending;
    Id classes;

    Id find(Id v) {
        while (v != nodes[v].parent) {
            v = nodes[v].parent = nodes[nodes[v].parent].parent;
        }
        return v;
    }

    void identify(Id u, Id v) {
        pending.emplace_back(u, v);
        while (!pending.empty()) {
            auto [x, y] = pending.back();
            pending.pop_back();
            x = find(x);
            y = find(y);
            if (x == y) continue;
            if (nodes[x].size < nodes[y].size) std::swap(x, y);
            nodes[y].parent = x;
            nodes[x].size += nodes[y].size;
            --classes;
            for (unsigned j = 0; j < 8; ++j) {
                Id &a = nodes[x].next[j];
                const Id b = nodes[y].next[j];
                if (!a) a = b;
                else if (b && find(a) != find(b)) pending.emplace_back(a, b);
            }
        }
    }

    // Replay all original edges and seed equations against the folded table.
    // Forward uniqueness verifies congruence, backward uniqueness cancellation.
    void verify() {
        fifths(n, [&](Id w) { check(find(w) == find(1)); });
        edges(n, [&](Id v, unsigned j, Id w) {
            Id x = find(v), y = find(w);
            check(find(nodes[x].next[j]) == y);
            check(find(nodes[y].next[j + 4]) == x);
        });
    }

public:
    explicit Folding(unsigned radius)
        : n(radius), limit(2u << n), nodes(limit), classes(limit - 1) {
        for (Id v = 1; v < limit; ++v) nodes[v].parent = v;
        edges(n, [&](Id v, unsigned j, Id w) {
            nodes[v].next[j] = w;
            nodes[w].next[j + 4] = v;
        });
        fifths(n, [&](Id w) { identify(w, 1); });
        verify();
    }

    void report(std::vector<bool>& prev) {
        std::vector<bool> seen(limit);
        Id total = 0, fresh = 0, words = 0, first = 0;
        for (Id v = 1; v < limit / 2; ++v) {
            Id r = find(v);
            if (!seen[r]) ++total;
            seen[r] = true;
        }
        // Only roots seen at a smaller depth have flag 1. A separate bit
        // tracks which new classes have already been counted at the frontier.
        std::vector<bool> counted(limit), good(limit/2);
        Id minimal=0, dead=0, firstbad=0, firstdead=0;
        for (Id v = limit / 2; v < limit; ++v) {
            Id r = find(v);
            Id u=v-limit/2;
            if (seen[r]) {
                if(n && prev[u / 2] && prev[u % (limit/4)]) {
                    ++minimal; std::clog << decode(v) << "\n";
                    if(!firstbad) firstbad=v;
                }
                continue;
            }
            good[u]=true;
            if(n) check(prev[u/2] && prev[u%(limit/4)]);
            ++words;
            if (!first) first = v;
            if (!counted[r]) ++fresh;
            counted[r] = true;
        }
        check(total + fresh == classes);
        if(n) for(Id i=0;i<limit/4;i++) if(prev[i] && !good[2*i] && !good[2*i+1]) {
          dead++; if(!firstdead) firstdead=i+limit/4;
        }
        prev.swap(good);
        std::cout << n << ',' << classes << ',' << fresh << ',' << words << ','
                  << minimal << ',' << dead << ',' << (firstbad?decode(firstbad):"-") << ',' << (firstdead?decode(firstdead):"-") << ',' << (first ? (first == 1 ? "epsilon" : decode(first)) : "-")
                  << std::endl;
    }
};

int main(int argc, char **argv) {
    const int low = argc > 1 ? std::stoi(argv[1]) : 0;
    const int high = argc > 2 ? std::stoi(argv[2]) : (argc == 1 ? 21 : low);
    if (argc > 3 || low != 0 || high < low || high > 25) {
        std::cerr << "usage: positive [n [n_max]], 0 = n <= n_max <= 25\n";
        return EXIT_FAILURE;
    }
    std::cout << "radius,classes,frontier_classes,frontier_words,minimal,dead,first_minimal,first_dead,first_word\n";
    std::vector<bool> prev; for (int n = low; n <= high; ++n) Folding(n).report(prev);
}
