// codex-8e3d, #171. See notes/FOLDS.md. No assertions disabled by NDEBUG.
// Only the two permutations and a point pass from the constructor to audit().
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Word = std::string;
using Id = int32_t;
using Edge = std::array<Id, 2>;
using Action = std::vector<Edge>;
constexpr char alphabet[] = "aAuU";
void check(bool b, const char* message) {
    if (!b) throw std::runtime_error(message);
}
Word inv(Word w) {
    std::reverse(w.begin(), w.end());
    for (char& ch : w) ch ^= 32;
    return w;
}
Word comm(const Word& a, const Word& b) { return inv(a) + inv(b) + a + b; }
Word wk(int k) { return "Uau" + Word(std::abs(k), k > 0 ? 'a' : 'A') + "UUAuu"; }

// All geodesics in C5 * C5 up to the given length, including the empty word.
template<class Callback>
void visit(Word& v, size_t limit, const Callback& f) {
    f(v);
    size_t n = v.size();
    if (n == limit) return;
    for (int i = 0; i < 4; ++i) {
        if (n && v.back() == alphabet[i ^ 1]) continue;
        if (n >= 2 && v.back() == alphabet[i] && v[n - 2] == alphabet[i]) continue;
        v.push_back(alphabet[i]);
        visit(v, limit, f);
        v.pop_back();
    }
}

struct Fold {
    struct Node { Id parent = -1; Edge next{}; };
    std::vector<Node> nodes;
    std::vector<std::pair<Id, Id>> todo;
    Id fresh() {
        check(nodes.size() < 2100000000, "point limit");
        nodes.emplace_back();
        return static_cast<Id>(nodes.size()) - 1;
    }
    Id find(Id i) {
        Id j = i;
        while (nodes[j].parent >= 0) j = nodes[j].parent;
        while (i != j) {
            Id p = nodes[i].parent;
            nodes[i].parent = j;
            i = p;
        }
        return j;
    }
    void join(Id x, Id y) {
        todo.emplace_back(x, y);
        while (!todo.empty()) {
            auto [i, j] = todo.back();
            todo.pop_back();
            Id a = find(i), b = find(j);
            if (a == b) continue;
            if (nodes[a].parent > nodes[b].parent) std::swap(a, b);
            nodes[a].parent += nodes[b].parent;
            nodes[b].parent = a;
            for (int t = 0; t < 2; ++t) {
                Id r = nodes[b].next[t];
                if (!r) continue;
                Id& l = nodes[a].next[t];
                if (!l) l = r;
                else todo.emplace_back(l, r);
            }
        }
    }
    Id step(Id i, int t) {
        if (!nodes[i].next[t]) {
            Id v = i;
            for (int j = 0; j < 4; ++j) {
                Id w = fresh();
                nodes[v].next[t] = w;
                v = w;
            }
            nodes[v].next[t] = i;
        }
        return find(nodes[i].next[t]);
    }
    Id act(const Word& word, Id i) {
        for (auto it = word.rbegin(); it != word.rend(); ++it) {
            int t = (*it == 'u' || *it == 'U');
            for (int j = 0; j < (*it < 'a' ? 4 : 1); ++j) i = step(i, t);
        }
        return i;
    }
    void fifth(const Word& w, Id p) {
        Id q = p;
        for (int i = 0; i < 5; ++i) q = act(w, q);
        join(p, q);
    }
    std::pair<Action, Id> build(int k, int radius, int budget) {
        nodes.reserve(radius >= 16 ? 2100000000U : (1u << (radius + radius / 2 + 7)));
        fresh(); // slot 0 is unused
        Id root = fresh();
        join(root, act("a", root));
        join(root, act(k ? wk(k) : "Uau", find(root)));
        if (!k) {
            // Trace the 681 observed paths. Ensure every syllable can use
            // any representative of its nonzero exponent modulo five.
            Word p = comm("u", "a"), q = comm(p, "a"), b = comm(p, "u");
            Word c = "AA" + q + "aa", d = "AAA" + q + "aaa";
            auto trace = [&](auto& self, Id i, int last, int count) -> void {
                if (!count) return;
                for (int g = 0; g < 2; ++g) if (g != last) {
                    const Word& letter = g ? c : d;
                    fifth(letter, find(i));
                    Id current = i;
                    for (int j = 1; j <= 4; ++j) {
                        current = act(letter, find(current));
                        self(self, current, g, count-1);
                    }
                }
            };
            trace(trace, act(inv(b), find(root)), -1, 4);
        }
        Word twist = comm("a", wk(k));
        Word v;
        for (int n = 1; n <= radius; ++n) {
            visit(v, n, [&](const Word& w) {
                if (int(w.size()) != n) return;
                if (k && w.back() != 'a' && w.back() != 'A') {
                    Id q = act(w, find(root));
                    join(q, act(twist, q));
                }
                if (w < inv(w)) fifth(w, find(root));
            });
        }
        // Force z^5 at each h(p) with 2|h| + 5|z| <= budget.
        // Previously forced cases can be skipped. The audit repeats them.
        if (budget >= 10) {
            std::vector<Id> layer{find(root)}, next;
            std::vector<bool> seen;
            for (int d = 0; 2*d + 10 <= budget; ++d) {
                std::vector<Word> tests;
                visit(v, (budget - 2*d)/5, [&](const Word& z) {
                    if (z.size() >= 2 && int(z.size()) + 2*d > radius && z < inv(z))
                        tests.push_back(z);
                });
                next.clear();
                for (Id i : layer) {
                    i = find(i);
                    if (size_t(i) >= seen.size()) seen.resize(2*size_t(i)+1);
                    if (seen[i]) continue;
                    seen[i] = true;
                    for (const auto& z : tests) fifth(z, find(i));
                    if (2*d + 12 <= budget)
                        for (int g = 0; g < 4; ++g)
                            next.push_back(act(Word(1, alphabet[g]), find(i)));
                }
                std::cout << "depth=" << d << " allocated=" << nodes.size()-1 << std::endl;
                layer.swap(next);
            }
        }
        Id live = 0;
        for (size_t i = 1; i < nodes.size(); ++i)
            if (nodes[i].parent < 0) nodes[i].parent = -(++live);
        auto index = [&](Id i) { return -nodes[find(i)].parent; };
        Action table(live + 1);
        for (size_t i = 1; i < nodes.size(); ++i) if (nodes[i].parent < 0) {
            Id j = -nodes[i].parent;
            for (int t = 0; t < 2; ++t) {
                Id edge = nodes[i].next[t];
                table[j][t] = edge ? index(edge) : j;
            }
        }
        std::cout << "allocated=" << nodes.size()-1 << " points=" << live << std::endl;
        return {std::move(table), index(root)};
    }
};

void audit(const Action& s, Id base, int k, int radius, int budget) {
    auto valid = [&](Id i) { return i > 0 && size_t(i) < s.size(); };
    check(valid(base), "base");
    for (size_t i = 1; i < s.size(); ++i)
        for (auto j : s[i]) check(valid(j), "target");
    for (size_t i = 1; i < s.size(); ++i)
        for (int t = 0; t < 2; ++t) {
            Id j = i;
            for (int n = 0; n < 5; ++n) j = s[j][t];
            check(size_t(j) == i, "generator fifth");
        }
    auto apply = [&](const Word& w, Id p) {
        for (size_t n = w.size(); n; --n) {
            switch (w[n-1]) {
                case 'a': p = s[p][0]; break;
                case 'u': p = s[p][1]; break;
                case 'A': p = s[s[s[s[p][0]][0]][0]][0]; break;
                case 'U': p = s[s[s[s[p][1]][1]][1]][1]; break;
                default: throw std::runtime_error("unknown letter");
            }
        }
        return p;
    };
    auto verify_fifth = [&](const Word& w, Id p) {
        Id q = p;
        for (int j = 0; j < 5; ++j) q = apply(w, q);
        check(q == p, "fifth loop");
    };
    Word w = wk(k), twist = "A" + inv(w) + "a" + w;
    check(apply("a", base) == base, "a");
    check(apply(k ? w : "Uau", base) == base, "second stabilizer");
    // Independent enumeration by alternating nonzero syllables.
    auto words = [](int limit, auto f) {
        Word v;
        uint64_t count = 0, expected = 1, singles = 4, doubles = 0;
        auto rec = [&](auto& self, int gen) -> void {
            ++count;
            f(v);
            for (int t = 0; t < 2; ++t) if (t != gen) {
                for (int n : {1, 2}) if (int(v.size()) + n <= limit) {
                    for (char c : (t ? Word("uU") : Word("aA"))) {
                        v.append(n, c);
                        self(self, t);
                        v.resize(v.size() - n);
                    }
                }
            }
        };
        rec(rec, -1);
        for (int i = 0; i < limit; ++i) {
            expected += singles + doubles;
            uint64_t next = 2*(singles + doubles);
            doubles = singles;
            singles = next;
        }
        check(count == expected, "word count");
        return count;
    };
    auto roots = words(radius, [&](const Word& v) {
        verify_fifth(v, base);
        if (k) {
            Id y = apply(v, base);
            check(apply(twist, y) == y, "twist conjugate");
        }
    });
    uint64_t placements = 0;
    if (budget >= 10) {
        std::vector<bool> visited(s.size());
        std::vector<Id> queue{base};
        visited[base] = true;
        size_t start = 0;
        for (int d = 0; 2*d + 10 <= budget; ++d) {
            size_t end = queue.size();
            words((budget - 2*d)/5, [&](const Word& z) {
                if (z.size() < 2) return;
                for (size_t j = start; j < end; ++j) verify_fifth(z, queue[j]);
                placements += end - start;
            });
            if (2*d + 12 <= budget) {
                for (size_t j = start; j < end; ++j)
                    for (char c : Word("uaUA")) {
                        Id t = apply(Word(1, c), queue[j]);
                        if (visited[t]) continue;
                        visited[t] = true;
                        queue.push_back(t);
                    }
            }
            start = end;
        }
    }
    std::cout << "roots=" << roots << " placements=" << placements << " p=" << base;
    if (k) {
        Id e = apply("AUAuaUau", base);
        std::cout << " E(p)=" << e << std::endl;
        check(e != base, "E fixes base");
    } else {
        // Ordinary mixed membership M1 in a=x, u=y.
        Word p = comm("u", "a"), q = comm(p, "a"), b = comm(p, "u");
        Word c = "AA" + q + "aa", d = "AAA" + q + "aaa";
        Word target = b + inv(d) + c + d + inv(c) + inv(b);
        Id t = apply(target, base);
        std::cout << " T(p)=" << t << std::endl;
        check(t != base, "T fixes base");
        std::vector<Id> images;
        auto probes = [&](auto& self, Id i, int last, int count) -> void {
            images.push_back(i);
            if (!count) return;
            for (int g = 0; g < 2; ++g) if (g != last) {
                const Word& letter = g ? c : d;
                verify_fifth(letter, i);
                for (const Word& syllable : {letter, inv(letter), letter+letter, inv(letter+letter)})
                    self(self, apply(syllable, i), g, count-1);
            }
        };
        probes(probes, apply(inv(b), base), -1, 4);
        std::sort(images.begin(), images.end());
        check(images.size() == 681, "probe count");
        check(std::adjacent_find(images.begin(), images.end()) == images.end(), "collision");
        std::cout << "distinct probes=" << images.size() << std::endl;
    }
}
int main(int argc, char** argv) {
    check(argc == 4, "usage: fold OFFSET RADIUS FIFTH_BUDGET (offset 0 means ordinary M1)");
    int k = std::stoi(argv[1]), r = std::stoi(argv[2]), b = std::stoi(argv[3]);
    check(k >= -2 && k <= 2 && r >= 0 && r <= 18 && b >= 0 && b <= 48, "parameters");
    std::cout << "offset=" << k << " radius=" << r << " budget=" << b << std::endl;
    auto [s, p] = Fold().build(k, r, b);
    audit(s, p, k, r, b);
}
