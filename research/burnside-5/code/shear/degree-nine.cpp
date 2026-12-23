// codex-8e3d · #762. Compute residues of the selected minors for
// degree-nine.py.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
struct L {
  int src[25], phase[25];
};
using Action = array<L, 5>;
struct Term {
  int col, exp;
};
using Row = vector<Term>;
using Mat = vector<Row>;
// Translation unknowns indexed by (generator, coordinate).
// Read output rows backwards. Codes 1..5 mean z^0 through z^4,
// codes 6..10 their negatives. For inverse steps emit after moving.
Mat makeRows(Action b) {
  Mat m;
  // (A^u B^s)^5
  for (int u : {1, 2})
    for (int s : {1, 2, -1, -2})
      for (int j = 0; j < 25; j++) {
        int q = j, e = 0;
        Row r;
        for (int h = 4; h >= 0; h--) {
          int i = h * u % 5;
          for (int f = 0; f < abs(s); f++) {
            if (s > 0)
              r.push_back({25 * i + q, e % 5 + 1});
            for (int k = 0; k < (s > 0 ? 1 : 4); k++) {
              e += b[i].phase[q];
              q = b[i].src[q];
            }
            if (s < 0)
              r.push_back({25 * i + q, e % 5 + 6});
          }
        }
        assert(q == j && e % 5 == 0);
        m.push_back(r);
      }
  // B_i^5
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 25; j++) {
      int q = j, e = 0;
      Row r;
      for (int h = 0; h < 5; h++) {
        r.push_back({25 * i + q, e % 5 + 1});
        e += b[i].phase[q];
        q = b[i].src[q];
      }
      assert(q == j && e % 5 == 0);
      m.push_back(r);
    }
  // (B_i B_l^t)^5
  for (int i = 0; i < 5; i++)
    for (int l = i + 1; l < 5; l++)
      for (int t : {1, -1})
        for (int j = 0; j < 25; j++) {
          int q = j, e = 0;
          Row r;
          for (int h = 0; h < 5; h++) {
            r.push_back({25 * i + q, e % 5 + 1});
            e += b[i].phase[q];
            q = b[i].src[q];
            if (t > 0)
              r.push_back({25 * l + q, e % 5 + 1});
            for (int k = 0; k < (t > 0 ? 1 : 4); k++) {
              e += b[l].phase[q];
              q = b[l].src[q];
            }
            if (t < 0)
              r.push_back({25 * l + q, e % 5 + 6});
          }
          assert(q == j && e % 5 == 0);
          m.push_back(r);
        }
  return m;
}
int power(int x, int n, int p) {
  int y = 1;
  for (; n; n /= 2, x = 1LL * x * x % p)
    if (n % 2)
      y = 1LL * y * x % p;
  return y;
}
using Sel = vector<int>;
// Find one 100 by 100 minor. Only the exact norm test in Python
// certifies the rank, so the search need not be exhaustive.
pair<Sel, Sel> selectRows(const Mat &m, Sel perm) {
  const int p = 5000011, z = 4655502;
  int val[11] = {};
  for (int i = 0; i < 5; i++) {
    val[1 + i] = power(z, i, p);
    val[6 + i] = -val[1 + i];
  }
  int a[125][125] = {};
  Sel rows, cols;
  for (int id : perm) {
    int w[125] = {};
    for (auto t : m[id])
      w[t.col] = (w[t.col] + val[t.exp]) % p;
    for (int i = 0; i < 125; i++)
      if (w[i]) {
        if (!a[i][i]) {
          int inv = power((w[i] + p) % p, p - 2, p);
          for (int j = i; j < 125; j++)
            a[i][j] = 1LL * inv * w[j] % p;
          rows.push_back(id);
          cols.push_back(i);
          break;
        }
        for (int j = i + 1; j < 125; j++)
          w[j] = (w[j] - 1LL * w[i] * a[i][j]) % p;
      }
    if (rows.size() == 100)
      break;
  }
  return {rows, cols};
}

long long determinant(const Mat &m, const Sel &rows, const Sel &cols, int p,
                      int root) {
  int val[11] = {};
  for (int i = 0; i < 5; i++) {
    val[1 + i] = power(root, i, p);
    val[6 + i] = -val[1 + i];
  }
  int idx[125];
  fill_n(idx, 125, -1);
  for (int i = 0; i < 100; i++)
    idx[cols[i]] = i;
  long long a[100][100] = {};
  for (int i = 0; i < 100; i++)
    for (auto t : m[rows[i]])
      if (idx[t.col] >= 0)
        a[i][idx[t.col]] += val[t.exp];
  // Row entries start below 5p in absolute value and accumulate
  // fewer than 100 products of two integers of abs value <p.
  long long d = 1;
  for (int i = 0; i < 100; i++) {
    int l = i;
    while (l < 100 && !(a[l][i] % p))
      l++;
    if (l == 100)
      return 0;
    if (l != i) {
      swap(a[l], a[i]);
      d = -d;
    }
    int piv = a[i][i] % p;
    d = d * piv % p;
    int inv = power((piv + p) % p, p - 2, p);
    int pos[100], n = 0;
    for (int j = i + 1; j < 100; j++) {
      a[i][j] = (a[i][j] % p) * inv % p;
      if (a[i][j])
        pos[n++] = j;
    }
    for (int k = i + 1; k < 100; k++)
      if (a[k][i]) {
        long long f = a[k][i] % p;
        for (int t = 0; t < n; t++) {
          int j = pos[t];
          a[k][j] -= f * a[i][j];
        }
      }
  }
  return (d + p) % p;
}
int main() {
  ios::sync_with_stdio(false);
  int p[11], z[11];
  for (int j = 0; j < 11; j++) {
    cin >> p[j] >> z[j];
    assert(p[j] > 5 && p[j] < 210000000);
  }
  int state = 762;
  for (int n = 0; n < 6250; n++) {
    Action b{};
    for (int i = 0; i < 5; i++) {
      bool seen[25] = {};
      for (int j = 0; j < 25; j++) {
        int q, e;
        cin >> q >> e;
        assert(cin && q >= 0 && q < 25 && !seen[q] && e >= 0 && e < 5);
        seen[q] = true;
        b[i].src[q] = j;
        b[i].phase[q] = e;
      }
    }
    Mat m = makeRows(b);
    Sel ord(m.size());
    iota(ord.begin(), ord.end(), 0);
    int again = 1;
    while (again) {
      for (int j = int(m.size()) - 1; j > 0; j--) {
        state = state * 48271LL % 2147483647;
        swap(ord[j], ord[state % (j + 1)]);
      }
      int index[125];
      iota(index, index + 125, 0);
      for (int j = 124; j > 0; j--) {
        state = state * 48271LL % 2147483647;
        swap(index[j], index[state % (j + 1)]);
      }
      for (auto &r : m)
        for (auto &t : r)
          t.col = index[t.col];
      auto [rows, cols] = selectRows(m, ord);
      assert(rows.size() == 100);
      for (int j = 0; j < 11; j++)
        for (int k = 1; k <= 4; k++)
          cout << determinant(m, rows, cols, p[j], power(z[j], k, p[j])) << ' ';
      cout << endl;
      cin >> again;
      assert(cin);
    }
  }
}
