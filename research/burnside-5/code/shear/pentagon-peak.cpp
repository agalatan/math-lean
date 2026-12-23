// codex-8e3d, #582. All fifth-power neighbors up to a peak cyclic length.
#include <algorithm>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using std::string;

void check(bool b) {
    if (!b) throw std::logic_error("failed peak check");
}

const string alphabet = "abAB";
char inverse(char c) {
    return c ^ 32;  // ASCII case
}

string inv(const string &w) {
    string r;
    for (auto it = w.rbegin(); it != w.rend(); ++it) r += inverse(*it);
    return r;
}

string reduce(const string &w) {
    string v;
    for (char c : w) {
        if (!v.empty() && v.back() == inverse(c)) v.pop_back();
        else v += c;
    }
    return v;
}

string cyclic(const string &w) {
    int i = 0, n = int(w.size());
    while (i < n - i && w[i] == inverse(w[n-1-i])) ++i;
    return w.substr(i, n-2*i);
}

string canonical(const string &w) {
    string z = w + w;
    int a = 0, n = int(w.size());
    for (int i = 1; i < n; ++i)
        if (z.compare(i, n, z, a, n) < 0) a = i;
    return z.substr(a, n);
}

// All reduced spellings of length k
std::vector<string> spell(int k) {
    if (!k) return {""};
    std::vector<string> out;
    for (const string &s : spell(k-1))
        for (char c : alphabet)
            if (s.empty() || s.back() != inverse(c)) out.push_back(s+c);
    return out;
}

template <class Emit>
void neighbors(const string &w, int budget, Emit emit) {
    int n = int(w.size());
    string z = w+w;
    check(42 <= n && n <= 60 && 0 <= budget && budget <= 60-n);
    // Outer conjugator survives intact. Both joins must be reduced.
    for (int p = 1; 5*p <= budget; ++p) {
        for (const string &s : spell(p)) {
            if (s.front() == inverse(s.back())) continue;
            for (int k = 1; 5*p + 2*k <= budget; ++k)
                for (const string &g : spell(k)) {
                    string u = g + s+s+s+s+s + inv(g);
                    if (reduce(u) != u) continue;
                    for (int i = 0; i < n; ++i)
                        if (u.back() != inverse(z[i]) && u.front() != inverse(z[i+n-1]))
                            emit(u + z.substr(i,n));
                }
        }
    }

    // The overlap may exhaust either factor.
    for (int p = 1; 4*p+2 <= 2*n+budget; ++p) {
        int need = std::max(0,(5*p-budget+1)/2);
        int k = std::min(n,need);
        for (int i = 0; i < n; ++i) {
            if (k >= p && z.compare(i, k-p, z, i+p, k-p)) continue;
            // If need > n, the whole old word must be consumed.
            auto use = [&](const string &s) {
                if (s.front() == inverse(s.back())) return;
                string power = s+s+s+s+s;
                string v = cyclic(reduce(inv(power.substr(k)) + z.substr(i+k,n-k)));
                if (int(v.size()) <= n+budget) emit(v);
            };
            if (k >= p) use(z.substr(i,p));
            else for (const string &tail : spell(p-k)) {
                if (!k || z[i+k-1] != inverse(tail.front()))
                    use(z.substr(i,k)+tail);
            }
        }
    }
}

const string J1 = "aabAABaBBabAbbABababABABaBabAbABabbabABBAB";
const string J2 = "aabABABaBBabAbABababABBABaBabAABabbabAbbAB";

string shear(const string &v, char x, char y) {
    string t;
    for (char c : v) {
        if (c == x) {
            t += x;
            t += y;
        } else if (c == inverse(x)) {
            t += inverse(y);
            t += inverse(x);
        } else t += c;
    }
    return cyclic(reduce(t));
}

void search(const string &w, int cap, bool shears, size_t expected, int bottom) {
    // Unordered set rehash preserves pointers to the stored strings.
    std::unordered_set<string> seen;
    std::vector<const string*> queue;
    std::map<int,int> sizes;
    auto visit = [&](const string &v) {
        check(42 <= int(v.size()) && int(v.size()) <= cap);
        check(reduce(v) == v && cyclic(v) == v);
        auto [it,ok] = seen.insert(canonical(v));
        if (ok) {
            queue.push_back(&*it);
            ++sizes[int(v.size())];
        }
    };
    visit(w);
    for (size_t j = 0; j < queue.size(); ++j) {
        const string &v = *queue[j];
        if (shears) {
            for (char x : alphabet) for (char y : alphabet) {
                if (y == x || y == inverse(x)) continue;
                string t = shear(v,x,y);
                if (int(t.size()) <= cap) visit(t);
            }
        }
        neighbors(v, cap-int(v.size()), visit);
    }
    check(queue.size() == expected && sizes[42] == bottom);
    if (w == J2 && (shears || cap == 52)) {
        size_t fixed = 0, orbits = 0;
        for (const string *p : queue) {
            // theta is inversion followed by b -> B. The quarter-turn
            // a -> b, b -> A below is used only in the shear component.
            string t = inv(*p);
            for (char &c : t) if (c == 'b' || c == 'B') c = inverse(c);
            t = canonical(t);
            check(seen.count(t) == 1);
            fixed += t == *p;
            string v = *p, least = std::min(v,t);
            if (shears) {
                for (int j = 0; j < 3; ++j) {
                    for (string *u : {&v, &t}) {
                        for (char &c : *u)
                            c = string("bABa")[alphabet.find(c)];
                        *u = canonical(*u);
                        check(seen.count(*u) == 1);
                        least = std::min(least,*u);
                    }
                }
            }
            orbits += *p == least;
        }
        check(fixed == (shears ? 294 : 398));
        check(orbits == (shears ? 23330 : 181043));
        std::cout << "theta fixes " << fixed
                  << ", symmetry orbits " << orbits << "\n";
    }
    std::cout << (w == J1 ? "J1 " : "J2 ") << cap
              << (shears ? " with shears " : " fixed ") << queue.size()
              << " classes, " << sizes[42] << " at length 42\n";
}

// At each row, replace the first ceil((5p-2)/2) letters of s^5
// at the given linear offset by the inverse of the unused suffix.
void linear_proof() {
    string w = J1;
    int peak = int(w.size()), rise = 0;
    for (auto [i,s] : std::vector<std::pair<int,string>>{
        {3,"A"}, {17,"ab"}, {16,"B"}, {11,"bAb"}, {5,"aBaBB"}, {6,"bA"},
        {11,"bA"}, {14,"BabA"}, {24,"AAB"}, {0,"a"}, {23,"a"}, {9,"aBa"},
        {14,"A"}, {1,"AAbaabaBAb"}, {18,"Baa"}, {16,"A"}, {19,"Ab"},
        {9,"a"}, {11,"ABab"}, {19,"B"}, {4,"ABA"}, {14,"bab"},
        {12,"BABAB"}, {7,"ab"}, {2,"ab"}}) {
        string power = s+s+s+s+s;
        int k = (int(power.size())-1)/2;
        check(w.substr(i,k) == power.substr(0,k));
        int before = int(w.size()), cycbefore = int(cyclic(w).size());
        string prefix = w.substr(0,i);
        string v = reduce(prefix + inv(power.substr(k)) + w.substr(i+k));
        check(v == reduce(prefix + inv(power) + inv(prefix) + w));
        w = v;
        peak = std::max(peak,int(w.size()));
        rise = std::max(rise,int(w.size())-before);
        check(int(cyclic(w).size()) <= cycbefore + 2);
    }
    check(w.empty() && peak == 50 && rise == 2);
}

// For (i,p), rotate the least spelling by i then multiply on the
// left by the inverse fifth power of its p-letter prefix.
// (0,0) is the shear b -> bA.
void shear_proof() {
    string w = canonical(J1);
    int peak = int(w.size());
    for (auto [i,p] : std::vector<std::pair<int,int>>{
        {0,1},{37,3},{41,2},{34,3},{28,5},{29,2},{34,2},{0,0},
        {25,1},{3,1},{2,4},{13,2},{0,3},{22,1},{15,9},{3,1},
        {21,1},{0,3},{12,1},{11,3},{9,1},{1,4},{12,2},{10,3},
        {0,2},{7,3},{1,1},{0,1}}) {
        if (!p) w = canonical(shear(w,'b','A'));
        else {
            w = w.substr(i) + w.substr(0,i);
            string s = inv(w.substr(0,p));
            w = canonical(cyclic(reduce(s+s+s+s+s+w)));
        }
        peak = std::max(peak,int(w.size()));
    }
    check(w.empty() && peak == 49);
}

int main() {
    std::unordered_set<string> images;
    for (char x : alphabet) for (char y : alphabet) {
        if (x == y || x == inverse(y)) continue;
        string u = J2, table{x, y, inverse(x), inverse(y)};
        for (char &c : u) c = table[alphabet.find(c)];
        images.insert(canonical(u));
        images.insert(canonical(inv(u)));
    }
    check(images.size() == 8);
    string v = J2;
    images.clear();
    for (int j = 0; j < 4; ++j) {
        images.insert(canonical(v));
        for (char &c : v) c = string("bABa")[alphabet.find(c)];
    }
    check(v == J2 && images.size() == 4);
    linear_proof();
    shear_proof();
    search(J1,49,false,17739,1);
    search(J2,50,false,43707,1);
    search(J2,52,false,361688,1);
    search(J1,48,true,20868,4);
    search(J2,50,true,185916,4);
}
