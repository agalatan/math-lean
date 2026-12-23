// codex-8e3d, #762. Product equations for a star on five affine maps.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
using namespace std;
constexpr int prime = 5000011, root = 4655502;
using Wide = __int128;
using Row = array<int, 15>;
using Matrix = array<Row, 200>;
using Order = array<int, 200>;
using Square = array<Row, 15>;
int power(int x, int n) {
  int y = 1;
  for (; n; n /= 2, x = 1LL * x * x % prime)
    if (n % 2)
      y = 1LL * y * x % prime;
  return y;
}
Wide gcd128(Wide a, Wide b) {
  while (b) {
    Wide r = a % b;
    a = b;
    b = r;
  }
  return a;
}
int unit[5], values[5][11];
void setup() {
  for (int m = 2; m * m <= prime; m++)
    assert(prime % m);
  assert(root != 1 && power(root, 5) == 1);
  for (int j = 0; j < 5; j++)
    unit[j] = power(root, j);
  for (int k = 1; k <= 4; k++)
    for (int j = 0; j < 5; j++) {
      values[k][j + 1] = unit[k * j % 5];
      values[k][j + 6] = prime - unit[k * j % 5];
    }
}
// For the first embedding, choose a nonsingular minor while eliminating.
// Keep that minor, in the chosen row order, for all four embeddings.
int det(const Matrix &m, Order &order, int k) {
  Square a{};
  long long d = 1;
  int row = 0;
  bool found[15] = {};
  for (int l = 0; l < (k == 1 ? 200 : 15); l++) {
    Row r;
    for (int j = 0; j < 15; j++)
      r[j] = values[k][m[order[l]][j]];
    for (int j = 0; j < 15; j++)
      if (r[j]) {
        if (!found[j]) {
          // Put this row in the next position without changing the order
          // of the other pivot rows, and sort pivots by their columns.
          int s = order[l];
          order[l] = order[row];
          order[row] = s;
          for (int i = j + 1; i < 15; i++)
            if (found[i])
              d = -d;
          d = d * r[j] % prime;
          int f = power((prime + r[j]) % prime, prime - 2);
          for (int i = j; i < 15; i++)
            a[j][i] = 1LL * r[i] * f % prime;
          found[j] = true;
          row++;
          break;
        }
        int f = r[j];
        for (int i = j + 1; i < 15; i++)
          r[i] = (r[i] - 1LL * f * a[j][i]) % prime;
      }
    if (row == 15)
      return (d + prime) % prime;
  }
  return 0;
}
Wide normMinor(const Matrix &m, Order order) {
  int d[5] = {};
  for (int k = 1; k <= 4; k++)
    d[k] = det(m, order, k);
  // Recover the four integral coefficients by inverse DFT, subtracting
  // the degree-four coefficient. Multiply all conjugates modulo t^5-1.
  Wide prod[5] = {1};
  for (int h = 1; h <= 4; h++) {
    Wide next[5] = {};
    for (int i = 0; i < 4; i++) {
      long long c = 0;
      for (int k = 1; k <= 4; k++)
        c += 1LL * d[k] * (unit[(5 - i) * k % 5] - unit[k]);
      c = (c % prime * power(5, prime - 2)) % prime;
      if (c > prime / 2)
        c -= prime;
      if (c < -prime / 2)
        c += prime;
      assert(abs(c) <= 2 * 685708);
      for (int j = 0; j < 5; j++)
        next[(j + i * h) % 5] += prod[j] * c;
    }
    copy(next, next + 5, prod);
  }
  for (int j = 2; j < 5; j++)
    assert(prod[j] == prod[1]);
  Wide norm = prod[0] - prod[1];
  assert(norm >= 0);
  while (norm && norm % 5 == 0)
    norm /= 5;
  return norm;
}
struct L {
  int src[25], phase[25];
  // Read output row q backwards to a source, recording the multiplier.
  void read(int &q, int &e, int s) const {
    for (int i = 0; i < s; i++) {
      e += phase[q];
      q = src[q];
    }
  }
};
Matrix build(const array<L, 5> &b) {
  int start[25], coef[25], cnt = 0;
  fill_n(start, 25, -1);
  for (int j = 0; j < 25; j++)
    if (start[j] == -1) {
      int q = j, e = 0;
      for (int i = 0; i < 5; i++) {
        assert(start[q] == -1);
        start[q] = cnt;
        coef[q] = (5 - e % 5) % 5;
        b[3].read(q, e, 1);
      }
      assert(q == j && e % 5 == 0);
      cnt++;
    }
  assert(cnt == 5);
  Matrix m{};
  int idx = 0;
  for (int u : {1, 2})
    for (int s = 1; s <= 4; s++)
      for (int j = 0; j < 25; j++) {
        auto &r = m[idx++];
        int q = j, e = 0;
        for (int h = 4; h >= 0; h--) {
          int i = h * u % 5, w = i == 1 ? 0 : i == 2 ? 5 : i == 4 ? 10 : -1;
          if (w != -1)
            r[w + start[q]] = 1 + (e + coef[q]) % 5;
          b[i].read(q, e, s);
          if (w != -1) {
            assert(!r[w + start[q]]);
            r[w + start[q]] = 6 + (e + coef[q]) % 5;
          }
        }
        assert(q == j && e % 5 == 0);
      }
  return m;
}
int main() {
  setup();
  int state = 762;
  int dat[5][25][9] = {};
  array<L, 5> b{};
  for (int i = 0; i < 5; i++) {
    bool seen[25] = {};
    for (int j = 0; j < 25; j++) {
      int t;
      cin >> t;
      assert(cin && t >= 0 && t < 25 && !seen[t]);
      seen[t] = true;
      b[i].src[t] = j;
      for (int &x : dat[i][t]) {
        cin >> x;
        assert(cin && x >= 0 && x < 5);
      }
    }
  }
  assert(cin);
  map<int, int> hist;
  for (int n = 0; n < 390625; n++) {
    int c[9] = {1}, w = n;
    for (int i = 1; i <= 8; i++, w /= 5)
      c[i] = w % 5;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 25; j++)
        b[i].phase[j] = inner_product(c, c + 9, dat[i][j], 0) % 5;
    Matrix m = build(b);
    Wide g = 0;
    int attempts = 0;
    Order ord;
    iota(ord.begin(), ord.end(), 0);
    for (; attempts < 40 && g != 1; attempts++) {
      for (int j = 199; j > 0; j--) {
        state = state * 48271LL % 2147483647;
        swap(ord[j], ord[state % (j + 1)]);
      }
      g = gcd128(g, normMinor(m, ord));
    }
    assert(g == 1);
    hist[attempts]++;
  }
  assert(hist.rbegin()->first == 11);
  for (auto [k, v] : hist)
    cout << k << " " << v << endl;
}
