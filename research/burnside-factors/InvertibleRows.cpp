// research/burnside-factors/InvertibleRows.cpp
// codex-2127, #559. Signed lengths in HWW through degree seven.
#include "../burnside-infinity/positive/Checks/HWW.hpp"
#include <unordered_map>

enum Mode { Direct, Actor, Shared };
struct Item { U bits; int next; int layer; int cost; };
const char *letters = "abAB";
string decode(U u, int n) {
    string w;
    while (n--) { w += letters[u % 4]; u >>= 2; }
    reverse(w.begin(), w.end());
    return w;
}
string inverse(string w) {
    reverse(w.begin(), w.end());
    for (char& x : w) x ^= 32;
    return w;
}
Q evaluate(const string& w) {
    Q v{};
    for (char x : w) {
        int g = (x | 32) - 'a' + 1;
        for (int j = 0; j < (isupper(x) ? 4 : 1); ++j) v = step(v,g);
    }
    return v;
}
string canonical(const string& w, Mode mode) {
    string best = w;
    for (int perm = 0; perm < (mode == Actor ? 4 : 8); ++perm) {
        string t = w;
        for (char& x : t) {
            if (perm & 4) x ^= 3;
            if ((perm >> ((x | 32) - 'a')) & 1) x ^= 32;
        }
        for (int r = 0; r < 2; r++) {
            for (size_t j = 0; j < (mode == Actor ? 1 : t.size()); j++)
                best = min(best,t.substr(j)+t.substr(0,j));
            t = inverse(t);
        }
    }
    return best;
}
int digit(int t, int p) { return t/p % 5; }
bool wanted(Mode mode, int u, int v) {
    int a = digit(u,125)-digit(v,125), b = digit(u,25)-digit(v,25);
    int c = digit(u,5)-digit(v,5), d = digit(u,1)-digit(v,1);
    if (mode != Shared) return ((2*a+b)*d-b*c)%5 != 0;
    // C = ((4b,a),(3d,2c)). T = 3I + 3 tr(C) C^{-1}.
    // tr(T) = 4 iff tr(C)^2 = det(C), when C is invertible.
    int tr = 4*b+2*c, det = 8*b*c-3*a*d;
    return det%5 != 0 && (tr*tr-det)%5 == 0;
}
struct Search {
    Mode mode;
    int limit;
    unordered_map<U,int> heads;
    vector<Item> items;
    set<string> hits;
    Search(Mode m, int n) : mode(m), limit(n) {}
    void visit(bool right, int len, U bits, Q v, int prev, int run) {
        Q q = v;
        if (mode == Actor) {
            string w = decode(bits,len);
            q = evaluate(inverse(w)+"a"+w);
        }
        U key = mode == Shared ? U(pack(q,1,10)) :
            U(pack(q,1,7))*78125+pack(q,8,14);
        int layer = mode == Shared ? pack(q,11,14) : pack(q,15,18);
        if (!right) {
            int& h = heads[key];
            items.push_back({bits,h,layer,len});
            h = int(items.size());
        } else {
            auto it = heads.find(key);
            for (int k = it == heads.end() ? 0 : it->second; k; ) {
                const auto& left = items[k-1];
                k = left.next;
                if (left.cost+len > limit || !wanted(mode,left.layer,layer)) continue;
                string w = decode(left.bits,left.cost)+inverse(decode(bits,len));
                assert(int(w.size()) == limit);
                hits.insert(canonical(w,mode));
            }
        }
        if (len == (limit+1)/2) return;
        for (int g = 0; g < 2; g++) {
            if (g == prev%2 && run == 2) continue;
            Q w = v;
            for (int i = 1; i <= 4; i++) {
                w = step(w,1+g);
                if (i != 1 && i != 4) continue;
                int l = g+2*(i==4);
                if (l == (prev^2)) continue;
                if (!right && len == run && g != prev%2 && i == 4) continue;
                visit(right,len+1,4*bits+l,w,l,prev==l ? run+1 : 1);
            }
        }
    }
    void check(size_t expected) {
        int g = mode == Actor ? 1 : 0;
        visit(false,1,g,step(Q{},1+g),g,1);
        Q v{};
        for (int i=1; i<=4; i++) {
            v=step(v,2);
            if (i==1 || i==4) visit(true,1,i==1 ? 1 : 3,v,i==1 ? 1 : 3,1);
        }
        assert(hits.size() == expected);
        for (const string& w : hits) {
            string target = mode == Actor ? inverse(w)+"A"+w+"a" : w;
            Q q = evaluate(target);
            int k = mode == Shared ? 11 : 15;
            for (int j=1; j<k; j++) assert(q.d[j] == 0);
            assert(wanted(mode,pack(q,k,k+3),0));
            cout << limit << " " << w << " ";
            for (int j=k; j<k+4; j++) cout << int(q.d[j]);
            cout << endl;
        }
    }
};
int main() {
    readTable();
    setup();
    Search(Actor,20).check(1);
    Search(Shared,27).check(2);
    Search(Direct,31).check(8);
}
