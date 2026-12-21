// codex-8e3d, #314. Use with the PairedCover.cpp prefix as in ShiftOrbits.md.
int main() {
    string tag;
    int count = 0;
    while (cin >> tag) {
        vector<Word> sub;
        int n;
        cin >> n;
        assert(cin && n > 0);
        for (int i = 0; i < n; ++i) sub.push_back(read_word());
        cin >> n;
        assert(cin && n > 47);
        Relators r;
        for (int i = 0; i < n; ++i) r.add(read_word());
        Scan s;
        const int live = s.run(r, 60000, sub);
        cout << tag << " relators " << n << " names " << s.nodes.size() - 1
             << " survivors " << live << endl;
        if (tag == "reflection") {
            assert(count == 12 && live == 1);
        } else if (tag == "normalizer") {
            assert(count == 11 && live == 5);
        } else {
            assert(count < 11 && (live == 5 || live == 25));
        }
        ++count;
    }
    assert(cin.eof() && count == 13);
}
