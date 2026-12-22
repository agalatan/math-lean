// Rank of the relation matrix of abel_dump.py modulo given primes (dense elimination, stops at full rank).
// Full rank modulo p means that Y^ab has no quotient of order p.   usage: abel_mod <file> p1 p2 ...
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
int main(int argc, char** argv) {
  ifstream f(argv[1]); string line; getline(f, line); int n = atoi(line.c_str());
  vector<vector<pair<int, int>>> rows;
  while (getline(f, line)) { stringstream ss(line); string t; vector<pair<int, int>> r;
    while (ss >> t) { size_t c = t.find(':'); r.push_back({atoi(t.substr(0, c).c_str()), atoi(t.substr(c + 1).c_str())}); }
    rows.push_back(r); }
  for (int a = 2; a < argc; a++) {
    long p = atol(argv[a]);
    vector<vector<int>> piv(n); int rank = 0; size_t used = 0;
    vector<long> v(n);
    for (auto& r : rows) {
      if (rank == n) break;
      used++;
      for (int i = 0; i < n; i++) v[i] = 0;
      for (auto& [i, x] : r) v[i] = ((x % p) + p) % p;
      for (int c = 0; c < n; c++) {
        if (!v[c]) continue;
        if (piv[c].empty()) {
          long inv = 1, e = p - 2, b = v[c]; while (e) { if (e & 1) inv = inv * b % p; b = b * b % p; e >>= 1; }
          piv[c].resize(n); for (int i = c; i < n; i++) piv[c][i] = v[i] * inv % p;
          rank++; break;
        }
        long k = v[c]; const vector<int>& q = piv[c];
        for (int i = c; i < n; i++) v[i] = (v[i] + (p - k) * q[i]) % p;
      }
    }
    printf("p = %ld: rank %d of %d after %zu of %zu rows%s\n", p, rank, n, used, rows.size(), rank == n ? "" : "   <-- DEFECT");
    fflush(stdout);
  }
}
