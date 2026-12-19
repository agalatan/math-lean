// codex-2f29. See FiveLines.md for proof and instructions.
// Append to FourteenFactorsW52.cpp lines 1-321 prior to compiling.
// If five lines occur with 14 roots, the two-pair exclusion forces one
// pair plus four triples. The five degree-6 columns are independent, so
// the weighted first moment of every quadratic label a vanishes.
// The paired labels therefore coincide, every triple has labels m±d,m.
// Modulo all changes in cubic labels at degree 7, each triple contributes
// k*d^2 times the second forward difference F(2)-2F(1)+F(0), as F has
// degree at most two in a. The four second differences are independent,
// forcing d=0 throughout. Conjugate to send the first two means to 0
// (through degree 10). Fix the third mean and allow all means on the
// last two lines. All terms including order brackets lie in this span.
int main() {
    DegreeContext C(10, true);
    for (int absent = 0; absent < 6; ++absent) {
        LinearSpan S6, S7;
        for (int i = 0; i < 6; ++i) if (i != absent) {
            assert(S6.push(C.linear_cols(C.roots[i][0], 1, 6)[0]));
            for (int a = 0; a < 5; ++a)
                for (const auto& v : C.fixed_diff[i][a])
                    S7.push(C.cut(v, 7));
        }
        assert(S7.size() == 10);
        for (int pair = 0; pair < 6; ++pair) if (pair != absent) {
            LinearSpan T = S7;
            for (int i = 0; i < 6; ++i) if (i != absent && i != pair) {
                auto d = C.logs[i][2];
                C.add_scaled(d, C.logs[i][1], -2);
                C.add_scaled(d, C.logs[i][0]);
                assert(T.push(C.cut(d, 7)));
            }
            assert(T.size() == 14);
        }
        for (int m = 0; m < 5; ++m) {
            LinearSpan S;
            for (const auto& v : C.zero_rows) S.push(v);
            int t = 0;
            for (int i = 0; i < 6; ++i) if (i != absent) {
                for (int a = 0; a < 5; ++a)
                    if ((t < 2 && a == 0) || (t == 2 && a == m) || t > 2)
                        for (const auto& v : C.fixed_diff[i][a]) S.push(v);
                ++t;
            }
            assert(S.size() == (m ? 171 : 165));
            assert(S.push(C.target));
        }
    }
    std::cout << "14 factors on five lines excluded.\n";
}
