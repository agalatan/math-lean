// codex-8e3d, #752. Evaluate 75-row minors at split primes for class-six.py.
#include <array>
#include <cassert>
#include <iostream>

using Row = std::array<int, 75>;
using Square = std::array<Row, 75>;
long long power(long long x, int n, int p) {
    long long y = 1;
    for (; n; n >>= 1, x = x*x%p)
        if (n&1) y = y*x%p;
    return y;
}

int determinant(const Square &exponents, int p, int root) {
    // Code 0 is zero, 1..5 are 1,z,...,z^4, 6..10 their negatives.
    int z[11] = {};
    for (int i = 0; i < 5; ++i) {
        z[i+1] = power(root, i, p);
        z[i+6] = p - z[i+1];
    }
    Square a;
    for (int i = 0; i < 75; ++i)
        for (int j = 0; j < 75; ++j)
            a[i][j] = z[exponents[i][j]];
    long long det = 1;
    for (int j = 0; j < 75; ++j) {
        int i = j;
        while (i < 75 && !a[i][j]) ++i;
        if (i == 75) return 0;
        if (i != j) {
            a[i].swap(a[j]);
            det = -det;
        }
        det = det * a[j][j] % p;
        long long inv = power(a[j][j] + p, p-2, p);
        for (i = j+1; i < 75; ++i) {
            if (!a[i][j]) continue;
            long long f = a[i][j]*inv%p;
            for (int k = j+1; k < 75; ++k)
                a[i][k] = (a[i][k] - f*a[j][k]) % p;
        }
    }
    return (det + p) % p;
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::array<int, 4> prime{}, root{};
    for (int i = 0; i < 4; ++i) {
        std::cin >> prime[i] >> root[i];
        assert(prime[i] > 5 && prime[i] < 100000000);
    }
    char data[75*75];
    std::cin.get();
    while (std::cin.read(data, sizeof data)) {
        Square exponents;
        int n = 0;
        for (auto &row : exponents)
            for (int &v : row) {
                v = data[n++];
                assert(0 <= v && v <= 10);
            }
        for (int i = 0; i < 4; ++i)
            for (int j = 1; j <= 4; ++j)
                std::cout << determinant(exponents, prime[i], power(root[i], j, prime[i])) << ' ';
        std::cout << std::endl;
    }
}
