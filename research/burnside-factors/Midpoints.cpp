// research/burnside-factors/Midpoints.cpp
// codex-2127, #489. Input from Midpoints.py, right cosets of <u,w>.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;

const string alphabet = "uUvVwWtTrRsS";
string power(char x, int n) {
    return n >= 0 ? string(n,x) : string(-n,x-32);
}

// A completed table bounds the index from above. If the bound is
// exactly 125, the hypothesized action must have that very table.
struct Table {
    static constexpr int limit = 250000;
    int edge[limit][12], parent[limit], len, live;
    vector<pair<int,int>> pending;

    int root(int i) {
        while (i != parent[i]) i = parent[i] = parent[parent[i]];
        return i;
    }
    int fresh() {
        assert(len < limit);
        parent[len] = len;
        fill(edge[len],edge[len]+12,0);
        ++live;
        return len++;
    }
    void loop(int start, const string& word) {
        int i = root(start), h = i, end = word.size();
        // Follow the known suffix backwards from the required endpoint.
        while (end && edge[h][word[end-1]^1])
            h = root(edge[h][word[--end]^1]);
        for (int r = 0; r < end; r++) {
            int c = word[r], j = root(edge[i][c]);
            if (!j) {
                j = (r == end-1 && !edge[h][c^1]) ? h : fresh();
                assert(!edge[j][c^1]);
                edge[i][c] = j;
                edge[j][c^1] = i;
            }
            i = j;
        }
        if (i == h) return;
        pending.emplace_back(i,h);
        while (!pending.empty()) {
            auto [a,b] = pending.back();
            pending.pop_back();
            a = root(a);
            b = root(b);
            if (a == b) continue;
            if (a > b) swap(a,b);
            parent[b] = a;
            --live;
            for (int c = 0; c < 12; c++) if (int x = edge[b][c]) {
                if (int y = edge[a][c]) pending.emplace_back(x,y);
                else edge[a][c] = x;
            }
        }
    }
    int step(int i, int d) {
        int j = root(edge[i][d]);
        assert(j && root(edge[j][d^1]) == i);
        return j;
    }
    set<int> plane(int x, int y) {
        set<int> points;
        for (int i = 0, a = 1; i < 5; i++, a = step(a,x))
            for (int j = 0, b = a; j < 5; j++, b = step(b,y))
                points.insert(b);
        return points;
    }
    bool exclude(vector<string> rels, int cap) {
        len = 1;
        live = 0;
        fresh();
        loop(1,string(1,0));
        loop(1,string(1,4));
        for (auto& w : rels) for (char& c : w) {
            assert(alphabet.find(c) != string::npos);
            c = alphabet.find(c);
        }
        for (int i = 1; i < len; i++) if (root(i) == i)
            for (auto& w : rels) {
                if (len > cap) return false;
                loop(i,w);
            }
        if (live > 125) return false;
        int count = 0;
        for (int i = 1; i < len; i++) if (root(i) == i) {
            ++count;
            for (int c = 0; c < 12; c++) step(i,c);
            for (auto& w : rels) {
                int j = i;
                for (int c : w) j = step(j,c);
                assert(i == j);
            }
        }
        assert(count == live && step(1,0) == 1 && step(1,4) == 1);
        if (live < 125) return true;
        auto m = plane(2,6), r = plane(8,10);
        int n = 0;
        for (int q : r) n += m.count(q);
        return r.size() != 25 || m.size() != 25 || n != 11;
    }
} table;

int main() {
    int count = 0, size;
    while (cin >> size) {
        assert(1 <= size && size <= 12);
        vector<vector<string>> choices;
        for (int h = 0; h < size; h++) {
            int j,i,a,k,d,e,f,b,c;
            if (!(cin >> j >> i >> a >> k >> d >> e >> f >> b >> c)) return 1;
            string S = power('u',i)+power('v',k)+power('t',d);
            string P = power('u',e)+power('w',f)+power('v',a);
            vector<string> rels = {"uvR","wt"+power('r',-j),S+"S",
                P+power('s',-c)+power('r',-b),"uwUW","vtVT","rsRS"};
            for (char x : string("uvwtrs")) rels.push_back(power(x,5));
            choices.push_back(rels);
        }
        bool done = false;
        for (int cap : {2000,20000,160000,249900}) {
            if (done) break;
            for (auto rels : choices) {
                if (cap == 249900)
                    for (string w : {"uV","wV","ut","wT","uuv","uuV","wwt","wwT"})
                        rels.push_back(w+w+w+w+w);
                if (table.exclude(rels,cap)) {
                    done = true;
                    break;
                }
            }
        }
        if (!done) {
            for (auto& w : choices[0]) cerr << w << " ";
            cerr << endl;
            return 1;
        }
        ++count;
    }
    cout << count << endl;
}
