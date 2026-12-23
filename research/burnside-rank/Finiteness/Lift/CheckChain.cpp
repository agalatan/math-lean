// Verify the finite projections. The HWW presentation is a mathematical input.
#include "HWW.hpp"

string inverse_word(const string &word) {
    string result;
    for (auto i = word.rbegin(); i != word.rend(); ++i)
        result += char(*i ^ 32);
    return result;
}

string commutator(const string &x, const string &y) {
    string result;
    for (char c : inverse_word(x) + inverse_word(y) + x + y) {
        if (!result.empty() && result.back() == (c ^ 32))
            result.pop_back();
        else
            result += c;
    }
    return result;
}

V collect(const string &word) {
    V v{};
    for (char c : word) {
        int ix = (tolower(c) == 'a' ? 1 : 2);
        for (int i = 0; i < (isupper(c) ? 4 : 1); ++i)
            append(v, ix);
    }
    return v;
}

V basis(int i, int p = 1) {
    V v{};
    v[i] = p;
    return v;
}

int main() {
    readTable();
    string s = "b";
    int stage = 0;
    for (auto [letter, expected] : vector<pair<char, V>>{
        {'a', basis(3)}, {'b', basis(5)}, {'b', basis(8)}, {'a', basis(10)},
        {'a', basis(13)}, {'a', basis(16)}, {'a', basis(34, 2)}, {'a', V{}}
    }) {
        s = commutator(s, string(1, letter));
        V value = collect(s);
        assert(value == expected);
        cout << ++stage << " " << s.size() << " letters, nonzero coordinates";
        for (int i = 1; i <= 34; ++i)
            if (value[i]) cout << " " << i << "^" << int(value[i]);
        cout << "\n";
        if (stage == 7) assert(collect(s + s + s) == basis(34));
    }
    cout << "HWW chain checked\n";
}
