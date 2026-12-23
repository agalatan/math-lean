// codex-8e3d, #795. Layer representatives in the marked HWW quotient.
// Compile with -Iresearch/burnside-infinity/positive/Checks. See SINGLETRANSPORT.md.
#include "HWW.hpp"
#include <unordered_map>

namespace {
constexpr int infinityCost = 5000;
constexpr int last[] = {0, 2, 3, 5, 8, 10, 14, 18, 22, 28, 31, 33, 34};
constexpr int bound[] = {0, 2, 4, 8, 16, 14, 34, 42, 62, 90, 54, 58, 74};
vector<int> cost[13];
vector<V> coord[13];

void initLayers() {
    readTable();
    setup();
    int weight[35] = {};
    for (int k = 1; k <= 12; ++k) {
        int n = 1;
        for (int i = last[k-1]+1; i <= last[k]; ++i) {
            n *= 5;
            weight[i] = k;
        }
        cost[k].assign(n, infinityCost);
        cost[k][0] = 0;
        for (int x = 0; x < n; ++x) {
            V v = {};
            int a = x;
            for (int i = last[k]; i > last[k-1]; --i) {
                v[i] = a % 5;
                a /= 5;
            }
            coord[k].push_back(v);
        }
    }
    for (int j = 2; j <= 34; ++j)
        for (int i = 1; i < j; ++i)
            for (int t : rel[j][i]) assert(weight[t] >= weight[i] + weight[j]);
}

// Two words with equal coordinates below layer k give both differences at k.
// Only layers 1..6 use these samples, so at most 10 digits form a key.
struct Sample { Q q; int len; };
using Buckets = unordered_map<int, vector<Sample>>;
void grow(Buckets& buckets, Q v, int c, int left, int len, int k) {
    if (left > 0) {
        for (int i = 1; i <= 4; ++i) {
            v = step(v, c);
            grow(buckets, v, 3-c, left-1, len, k);
        }
        return;
    }
    assert(last[k-1] <= 10);
    auto& list = buckets[pack(v, 1, last[k-1])];
    for (const auto& r : list) for (int s : {1, 4}) {
        int code = 0;
        for (int j = last[k-1]+1; j <= last[k]; ++j)
            code = 5*code + s*(v.d[j]+5-r.q.d[j]) % 5;
        int n = len + r.len;
        if (k >= 2) n -= n % 2;  // cyclic reduction
        cost[k][code] = min(cost[k][code], n);
    }
    list.push_back({v, len});
}
void seed(int k, int radius) {
    Buckets buckets;
    grow(buckets, {}, 1, 0, 0, k);
    for (int n = 1; n <= radius; ++n)
        for (int c : {1, 2}) grow(buckets, {}, c, n, n, k);
}

// The bracket [y,x] for weights k <= l. Include both terms at equal weights.
void brackets(int k, int l) {
    int m = k+l;
    assert(l >= k && l >= 2);
    for (size_t i = 1; i < cost[k].size(); ++i)
        for (size_t j = 1; j < cost[l].size(); ++j) {
            V v = {};
            const V& x = coord[k][i];
            const V& y = coord[l][j];
            for (int a = last[k-1]+1; a <= last[k]; ++a)
                for (int b = last[l-1]+1; b <= last[l]; ++b) if (b > a)
                    for (int c : rel[b][a])
                        v[c] = (v[c] + y[b]*x[a] + 25 - x[b]*y[a]) % 5;
            int code = 0;
            for (int a = last[m-1]+1; a <= last[m]; ++a) code = 5*code + v[a];
            cost[m][code] = min(cost[m][code], 2*(cost[k][i]+cost[l][j])-2);
        }
}

// One round only. Cyclic alignment saves two syllables in each sum.
void addPairs(int k) {
    const auto d = cost[k];
    for (size_t i = 1; i < d.size(); ++i) if (d[i] != infinityCost)
        for (size_t j = i; j < d.size(); ++j) if (d[j] != infinityCost) {
            int code = 0;
            for (int a = last[k-1]+1; a <= last[k]; ++a)
                code = 5*code + (coord[k][i][a]+coord[k][j][a]) % 5;
            cost[k][code] = min(cost[k][code], d[i]+d[j]-2);
        }
}
} // namespace

int main() {
    initLayers();
    int total = 0;
    for (int k = 1; k <= 12; ++k) {
        constexpr int radius[] = {0, 1, 2, 4, 8, 7, 10};
        if (k <= 6) seed(k, radius[k]);
        if (k >= 3) for (int i = 1; i <= k/2; ++i) brackets(i, k-i);
        if (k >= 2) addPairs(k);
        int d = *max_element(cost[k].begin(), cost[k].end());
        assert(d == bound[k]);
        total += d;
        cout << "weight " << k << " size " << cost[k].size() << " bound " << d << '\n';
    }
    assert(total == 458);
    cout << "syllable diameter <= " << total-11 << '\n';
}
